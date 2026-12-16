/*
=====================================================================================
  CodeTrace  -  Code Similarity Finder for Programming Assignments
  CS214 Data Structures & Algorithms (Dr Ahmad Jalal), Air University Islamabad
=====================================================================================

  WHAT IT DOES
  ------------
  You give it a folder of C++ submissions (one .cpp file per student).
  It measures how similar every student's code is to everyone else's code,
  even if the student:
      - renamed variables and functions          (sum -> total)
      - reformatted the code or changed comments
      - changed numbers or strings               (100 -> 99, "Enter" -> "Input")
      - moved functions around
      - sprinkled junk lines like   cout << " " << endl;   everywhere

  It prints the similarity between the files first. Type y at SHOW MORE to also see:
      - the most similar pairs, ranked
      - the longest matching part of each top pair, side by side
      - a per-function similarity matrix for each pair
      - every cluster (group of similar students)

  IMPORTANT: CodeTrace reports SIMILARITY. It never says "plagiarism".
  Deciding whether similar code was copied is the teacher's job.

  HOW TO COMPILE
  --------------
      g++ -std=c++17 -O2 CodeTrace.cpp -o CodeTrace
      (Visual Studio:  cl /std:c++17 /EHsc /O2 CodeTrace.cpp)

  HOW TO RUN
  ----------
      CodeTrace <submissions-folder> [options]

      --starter <file.cpp>   teacher's starter code; matches inside it are ignored
      --k <n>                tokens per chunk that gets hashed             (default 8)
      --w <n>                winnowing window size                          (default 4)
      --top <n>              how many top pairs to list                     (default 10)
      --cluster <percent>    minimum similarity to join a cluster           (default 50)
      --common <percent>     ignore code shared by more than this share
                             of the class (code everyone writes)            (default 30)
      --details <n>          how many of them to show in detail             (default 3)

      Example:  CodeTrace submissions --starter starter.cpp

  THE PIPELINE  (each step has its own section further down)
  ------------
     STEP 1  Lexer      source text  ->  tokens
                        names become V, numbers become N, strings become S
     STEP 2  Clean      delete statements that do nothing          [Doubly linked list]
     STEP 3  Split      check brackets, find every function        [Stack]
     STEP 4  Hash       hash every run of k tokens                 [Rolling hash + Circular queue]
     STEP 5  Winnow     keep only the smallest hash of each window [Deque]
     STEP 6  Index      fingerprint -> students who have it        [Hash table, separate chaining]
     STEP 7  Score      shared fingerprints for every pair         [Hash table, double hashing]
     STEP 8  Rank       keep the top K pairs                       [Min-heap]
                        group pairs into score bands               [AVL tree]
     STEP 9  Cluster    group similar students together            [Union-find]
                        strongest chain inside each group          [Kruskal + Merge sort]
                        levels inside each cluster                 [Graph + BFS]
     STEP 10 Report     per-function similarity matrix             [2D array]
                        matching line ranges                       [Merge sort]

  Every data structure in the list above is written by hand in this file.
  std::string and std::vector are only used as plain text and plain resizable arrays.
=====================================================================================
*/

#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include <filesystem>
#include <chrono>
#include <iomanip>
#include <algorithm>   // only for std::min / std::max / std::swap (no STL sorting is used)
#include <cctype>

using namespace std;
namespace fs = std::filesystem;
typedef unsigned long long ull;


// =====================================================================================
//  SETTINGS  (filled from the command line)
// =====================================================================================
struct Settings {
    string folder;                    // folder with the student .cpp files
    string starterFile;               // optional teacher starter code
    int    k = 8;                     // how many tokens go into one hashed chunk
    int    w = 4;                     // winnowing window (how many hashes we pick the minimum from)
    int    topK = 10;                 // how many top pairs to list
    double clusterThreshold = 50.0;   // pairs at or above this % are joined into clusters
    double commonPercent = 30.0;      // fingerprints shared by more than this % of files are ignored
    int    details = 3;               // how many of those pairs to show in full detail
};


// =====================================================================================
//  SMALL HELPERS
// =====================================================================================

// Checks whether n is a prime number (used to size the hash tables).
bool isPrime(ull n) {
    if (n < 2) return false;
    for (ull d = 2; d * d <= n; d++)
        if (n % d == 0) return false;
    return true;
}

// Smallest prime that is >= n. Hash tables work best with a prime number of slots.
ull nextPrime(ull n) {
    while (!isPrime(n)) n++;
    return n;
}

// 87.333 -> "87%"
string percentText(double p) {
    ostringstream out;
    out << fixed << setprecision(0) << p << "%";
    return out.str();
}


// =====================================================================================
//  DATA STRUCTURE 1: DOUBLY LINKED LIST  (week 3)
//  ---------------------------------------------------------------------------------
//  Holds the tokens of one file while we clean it.
//  WHY: cleaning deletes junk statements from the MIDDLE of the token stream.
//       In an array every deletion shifts all later tokens: O(n) each time.
//       In a doubly linked list we just re-link the neighbours: O(1).
//       The 'prev' pointer lets us look backwards (e.g. "what came before this ';'?").
// =====================================================================================
struct Token {
    string text;   // exactly as the student wrote it, e.g.  total   or   " "
    string norm;   // normalised form used for comparing, e.g.  V   N   S   for   +=
    int line;      // line number in the original file (used in the report)
    int func;      // index of the function this token belongs to (filled in STEP 3)
};

struct TokenNode {
    Token tok;
    TokenNode* prev;
    TokenNode* next;
};

class TokenList {
public:
    TokenNode* head = nullptr;
    TokenNode* tail = nullptr;
    int count = 0;

    TokenList() {}
    TokenList(const TokenList&) = delete;             // the list owns its nodes, so no copying
    TokenList& operator=(const TokenList&) = delete;

    ~TokenList() {
        TokenNode* node = head;
        while (node != nullptr) {
            TokenNode* next = node->next;
            delete node;
            node = next;
        }
    }

    // Add a token at the end of the list: O(1) because we keep a tail pointer.
    void pushBack(const Token& t) {
        TokenNode* node = new TokenNode{t, tail, nullptr};
        if (tail == nullptr) head = node;      // list was empty
        else                 tail->next = node;
        tail = node;
        count++;
    }

    // Remove 'node' from the list in O(1) and return the node that came after it.
    TokenNode* remove(TokenNode* node) {
        TokenNode* after = node->next;
        if (node->prev != nullptr) node->prev->next = node->next;
        else                       head = node->next;          // removing the first node
        if (node->next != nullptr) node->next->prev = node->prev;
        else                       tail = node->prev;          // removing the last node
        delete node;
        count--;
        return after;
    }
};


// =====================================================================================
//  DATA STRUCTURE 2: STACK  (week 4)
//  ---------------------------------------------------------------------------------
//  Linked-list stack. Used in STEP 3 to match brackets ( [ { and find functions.
//  WHY: brackets close in the reverse order they open ("last opened, first closed"),
//       which is exactly Last-In-First-Out.
// =====================================================================================
template <typename T>
class Stack {
    struct Node {
        T value;
        Node* below;
    };
    Node* topNode = nullptr;
    int count = 0;

public:
    Stack() {}
    Stack(const Stack&) = delete;
    Stack& operator=(const Stack&) = delete;
    ~Stack() { while (!isEmpty()) pop(); }

    void push(const T& value) {
        topNode = new Node{value, topNode};
        count++;
    }

    T pop() {
        Node* old = topNode;
        T value = old->value;
        topNode = old->below;
        delete old;
        count--;
        return value;
    }

    T peek() const { return topNode->value; }
    bool isEmpty() const { return topNode == nullptr; }
    int size() const { return count; }
};


// =====================================================================================
//  DATA STRUCTURE 3: CIRCULAR QUEUE  (week 5)
//  ---------------------------------------------------------------------------------
//  Fixed-size array where 'front' wraps around to the start.
//  Used in STEP 4 (keeps the last k tokens for the rolling hash) and in BFS (STEP 9).
//  WHY: the rolling-hash window always has exactly k tokens; each slide adds one at the
//       back and removes one from the front. A circular queue does both in O(1),
//       with no shifting and no new memory.
// =====================================================================================
template <typename T>
class CircularQueue {
    T* data;
    int capacity;
    int frontIndex = 0;   // where the oldest item is
    int count = 0;        // how many items are stored

public:
    explicit CircularQueue(int cap) : capacity(cap) { data = new T[cap]; }
    CircularQueue(const CircularQueue&) = delete;
    CircularQueue& operator=(const CircularQueue&) = delete;
    ~CircularQueue() { delete[] data; }

    bool isEmpty() const { return count == 0; }
    bool isFull()  const { return count == capacity; }
    int  size()    const { return count; }

    // Add at the back. The back position is (front + count), wrapped around with %.
    void enqueue(const T& value) {
        data[(frontIndex + count) % capacity] = value;
        count++;
    }

    // Remove from the front and move 'front' one step forward (wrapping around).
    T dequeue() {
        T value = data[frontIndex];
        frontIndex = (frontIndex + 1) % capacity;
        count--;
        return value;
    }
};


// =====================================================================================
//  DATA STRUCTURE 4: DEQUE (double-ended queue)  (week 5)
//  ---------------------------------------------------------------------------------
//  Circular array that can add/remove at BOTH ends.
//  Used in STEP 5 (winnowing) to find the minimum of a sliding window.
//  WHY: the trick for "sliding window minimum" keeps candidate positions in the deque:
//       new values remove bigger values from the BACK, and positions that slide out of
//       the window are removed from the FRONT. Each position goes in and out once,
//       so the whole scan is O(n) instead of O(n * w).
// =====================================================================================
template <typename T>
class Deque {
    T* data;
    int capacity;
    int frontIndex = 0;
    int count = 0;

public:
    explicit Deque(int cap) : capacity(cap) { data = new T[cap]; }
    Deque(const Deque&) = delete;
    Deque& operator=(const Deque&) = delete;
    ~Deque() { delete[] data; }

    bool isEmpty() const { return count == 0; }

    void pushBack(const T& value) {
        data[(frontIndex + count) % capacity] = value;
        count++;
    }
    void popBack()  { count--; }
    void popFront() { frontIndex = (frontIndex + 1) % capacity; count--; }

    T front() const { return data[frontIndex]; }
    T back()  const { return data[(frontIndex + count - 1) % capacity]; }
};


// =====================================================================================
//  DATA STRUCTURE 5: ROLLING HASH  (string hashing, week 13)
//  ---------------------------------------------------------------------------------
//  Turns every run of k tokens into one number.
//  WHY: hashing each run from scratch costs O(k). A rolling hash updates the previous
//       hash when the window slides one token:
//            remove the oldest token, multiply by the base, add the new token
//       which is O(1) per step.
//  We use TWO different moduli and combine them, so two different chunks almost never
//  get the same number by accident (a "collision").
// =====================================================================================
const ull MOD1 = 1000000007ULL;
const ull MOD2 = 998244353ULL;
const ull BASE = 131;

// Turns one normalised token ("V", "for", "+=", ...) into a small number.
ull tokenCode(const string& s) {
    ull h = 0;
    for (char c : s) h = (h * 31 + (unsigned char)c) % 1000003ULL;
    return h + 1;   // +1 so no token has code 0
}

class RollingHash {
    int k;
    ull h1 = 0, h2 = 0;          // current hash under MOD1 and MOD2
    ull pow1 = 1, pow2 = 1;      // BASE^(k-1), the weight of the oldest token
    CircularQueue<ull> window;   // the last k token codes (so we know which one leaves)

public:
    explicit RollingHash(int k) : k(k), window(k) {
        for (int i = 0; i < k - 1; i++) {
            pow1 = (pow1 * BASE) % MOD1;
            pow2 = (pow2 * BASE) % MOD2;
        }
    }

    // Slide the window forward by one token.
    void push(ull code) {
        if (window.isFull()) {
            // 1) take the oldest token's contribution out of the hash
            ull oldest = window.dequeue();
            h1 = (h1 + MOD1 - (oldest * pow1) % MOD1) % MOD1;
            h2 = (h2 + MOD2 - (oldest * pow2) % MOD2) % MOD2;
        }
        // 2) shift everything one place left and add the new token on the right
        h1 = (h1 * BASE + code) % MOD1;
        h2 = (h2 * BASE + code) % MOD2;
        window.enqueue(code);
    }

    bool ready() const { return window.isFull(); }      // true once k tokens are inside
    ull value() const { return h1 * MOD2 + h2; }        // both hashes packed into one number
};


// =====================================================================================
//  DATA STRUCTURE 6: HASH TABLE WITH SEPARATE CHAINING  (weeks 3 + 13)
//  ---------------------------------------------------------------------------------
//  The INVERTED INDEX:   fingerprint  ->  list of (student, which fingerprint)
//  Each bucket is a linked list (chain) of entries, and each entry has its own linked
//  list of postings.
//  WHY: without an index we would compare every file with every other file.
//       With it, we only look at students who share at least one fingerprint.
// =====================================================================================
struct Posting {
    int student;     // which student has this fingerprint
    int fpIndex;     // position in that student's fingerprint list (gives line + function)
    Posting* next;
};

struct IndexEntry {
    ull fingerprint;
    Posting* first = nullptr;   // postings are added in student order
    Posting* last = nullptr;
    int studentCount = 0;       // how many DIFFERENT students have this fingerprint
    int lastStudent = -1;       // helper for counting different students
    bool common = false;        // true = shared by too much of the class (ignored)
    IndexEntry* nextInChain = nullptr;
};

class InvertedIndex {
    IndexEntry** buckets;
    ull bucketCount;

public:
    explicit InvertedIndex(ull expectedEntries) {
        bucketCount = nextPrime(expectedEntries * 2 + 11);     // keeps chains short
        buckets = new IndexEntry*[bucketCount];
        for (ull i = 0; i < bucketCount; i++) buckets[i] = nullptr;
    }
    InvertedIndex(const InvertedIndex&) = delete;
    InvertedIndex& operator=(const InvertedIndex&) = delete;

    ~InvertedIndex() {
        for (ull i = 0; i < bucketCount; i++) {
            IndexEntry* entry = buckets[i];
            while (entry != nullptr) {
                Posting* p = entry->first;
                while (p != nullptr) { Posting* nextP = p->next; delete p; p = nextP; }
                IndexEntry* nextE = entry->nextInChain;
                delete entry;
                entry = nextE;
            }
        }
        delete[] buckets;
    }

    // Find the entry for a fingerprint (or nullptr). Walks one chain: O(1) on average.
    IndexEntry* find(ull fingerprint) const {
        IndexEntry* entry = buckets[fingerprint % bucketCount];
        while (entry != nullptr && entry->fingerprint != fingerprint)
            entry = entry->nextInChain;
        return entry;
    }

    // Record that 'student' has 'fingerprint'.
    void add(ull fingerprint, int student, int fpIndex) {
        IndexEntry* entry = find(fingerprint);
        if (entry == nullptr) {                       // first time we see it: new entry at chain head
            ull b = fingerprint % bucketCount;
            entry = new IndexEntry();
            entry->fingerprint = fingerprint;
            entry->nextInChain = buckets[b];
            buckets[b] = entry;
        }
        Posting* p = new Posting{student, fpIndex, nullptr};
        if (entry->last == nullptr) entry->first = p;
        else                        entry->last->next = p;
        entry->last = p;

        if (entry->lastStudent != student) {          // students are added in order,
            entry->studentCount++;                    // so a new student is always "different"
            entry->lastStudent = student;
        }
    }

    // Lets the main program walk over every entry.
    ull size() const { return bucketCount; }
    IndexEntry* bucket(ull i) const { return buckets[i]; }
};


// =====================================================================================
//  DATA STRUCTURE 7: HASH TABLE WITH DOUBLE HASHING  (open addressing, week 13)
//  ---------------------------------------------------------------------------------
//  key (number) -> value (int counter).  Used twice:
//     - PAIR COUNTER:  key = (student A, student B)  ->  number of shared fingerprints
//     - STOP-LIST:     key = fingerprint of the teacher's starter code
//  On a collision we jump by a SECOND hash:  slot = (h1 + i * h2) % capacity
//  WHY double hashing (and not linear probing): different keys follow different jump
//  sizes, so they don't pile up into long runs ("clustering").
//  The table size is prime, so every jump size eventually visits every slot.
//  We also count probes, to compare its speed in the report.
// =====================================================================================
class DoubleHashTable {
    ull* keys = nullptr;
    int* values = nullptr;
    bool* used = nullptr;
    ull capacity = 0;
    ull count = 0;
    mutable ull probes = 0;    // total slots looked at
    mutable ull lookups = 0;   // total searches

    void allocate(ull cap) {
        capacity = cap;
        keys = new ull[cap];
        values = new int[cap];
        used = new bool[cap];
        for (ull i = 0; i < cap; i++) used[i] = false;
        count = 0;
    }

    // Returns the slot that holds 'key', or the empty slot where it should go.
    ull findSlot(ull key) const {
        ull slot = key % capacity;                 // first hash: where to start
        ull step = 1 + key % (capacity - 1);       // second hash: how far to jump (never 0)
        lookups++;
        while (true) {
            probes++;
            if (!used[slot] || keys[slot] == key) return slot;
            slot = (slot + step) % capacity;
        }
    }

    // When the table gets half full, move everything into a table twice as big.
    void grow() {
        ull oldCap = capacity;
        ull* oldKeys = keys; int* oldValues = values; bool* oldUsed = used;
        allocate(nextPrime(oldCap * 2 + 1));
        for (ull i = 0; i < oldCap; i++) {
            if (oldUsed[i]) {
                ull slot = findSlot(oldKeys[i]);
                used[slot] = true;
                keys[slot] = oldKeys[i];
                values[slot] = oldValues[i];
                count++;
            }
        }
        delete[] oldKeys; delete[] oldValues; delete[] oldUsed;
    }

public:
    explicit DoubleHashTable(ull expected = 16) { allocate(nextPrime(expected * 2 + 11)); }
    DoubleHashTable(const DoubleHashTable&) = delete;
    DoubleHashTable& operator=(const DoubleHashTable&) = delete;
    ~DoubleHashTable() { delete[] keys; delete[] values; delete[] used; }

    // Adds 'amount' to the counter of 'key' (creates it with 0 if it is new).
    void add(ull key, int amount) {
        if ((count + 1) * 2 > capacity) grow();     // keep load factor at or below 0.5
        ull slot = findSlot(key);
        if (!used[slot]) {
            used[slot] = true;
            keys[slot] = key;
            values[slot] = 0;
            count++;
        }
        values[slot] += amount;
    }

    bool contains(ull key) const { return used[findSlot(key)]; }

    // Walking over every stored item (used to list all pairs).
    ull slotCount() const { return capacity; }
    bool slotUsed(ull i) const { return used[i]; }
    ull slotKey(ull i) const { return keys[i]; }
    int slotValue(ull i) const { return values[i]; }

    ull size() const { return count; }
    double loadFactor() const { return (double)count / capacity; }
    double averageProbes() const { return lookups == 0 ? 0 : (double)probes / lookups; }
};


// =====================================================================================
//  DATA STRUCTURE 8: MIN-HEAP  (priority queue, week 12)
//  ---------------------------------------------------------------------------------
//  Keeps the K MOST similar pairs while we stream through ALL pairs.
//  The ROOT is the WEAKEST pair currently in the top K. A new pair only needs to beat
//  the root to get in (then the root is thrown out).
//  WHY: sorting all P pairs costs O(P log P). The heap costs O(P log K), and K is small.
// =====================================================================================
struct PairResult {
    int a, b;        // the two students (a < b)
    int shared;      // how many fingerprints they share
    double score;    // similarity in percent
};

// true if x is "weaker" (less similar) than y
bool weaker(const PairResult& x, const PairResult& y) {
    if (x.score != y.score) return x.score < y.score;
    return x.shared < y.shared;
}

class MinHeap {
    vector<PairResult> heap;   // array form: children of i are 2i+1 and 2i+2

    void siftUp(int i) {
        while (i > 0) {
            int parent = (i - 1) / 2;
            if (weaker(heap[i], heap[parent])) { swap(heap[i], heap[parent]); i = parent; }
            else break;
        }
    }

    void siftDown(int i) {
        int n = (int)heap.size();
        while (true) {
            int smallest = i, left = 2 * i + 1, right = 2 * i + 2;
            if (left  < n && weaker(heap[left],  heap[smallest])) smallest = left;
            if (right < n && weaker(heap[right], heap[smallest])) smallest = right;
            if (smallest == i) break;
            swap(heap[i], heap[smallest]);
            i = smallest;
        }
    }

public:
    void push(const PairResult& p) { heap.push_back(p); siftUp((int)heap.size() - 1); }

    PairResult popMin() {
        PairResult top = heap[0];
        heap[0] = heap.back();
        heap.pop_back();
        if (!heap.empty()) siftDown(0);
        return top;
    }

    const PairResult& top() const { return heap[0]; }
    int size() const { return (int)heap.size(); }
    bool isEmpty() const { return heap.empty(); }
};


// =====================================================================================
//  DATA STRUCTURE 9: MERGE SORT  (week 6)
//  ---------------------------------------------------------------------------------
//  Used to sort matching line positions (STEP 10), Kruskal's edges (STEP 9) and the
//  list of files.  'before(x, y)' returns true if x must come before y.
//  WHY: always O(n log n) (quick sort can be O(n^2)), and it is STABLE: equal items keep
//       their order, which keeps the report tidy.
// =====================================================================================
template <typename T, typename Before>
void mergeSortRange(vector<T>& items, vector<T>& temp, int lo, int hi, Before before) {
    if (hi - lo < 2) return;                       // 0 or 1 item: already sorted
    int mid = (lo + hi) / 2;
    mergeSortRange(items, temp, lo, mid, before);  // sort left half
    mergeSortRange(items, temp, mid, hi, before);  // sort right half

    // merge the two sorted halves into temp
    int i = lo, j = mid, out = lo;
    while (i < mid && j < hi) {
        if (before(items[j], items[i])) temp[out++] = items[j++];
        else                            temp[out++] = items[i++];   // ties take left: stable
    }
    while (i < mid) temp[out++] = items[i++];
    while (j < hi)  temp[out++] = items[j++];
    for (int x = lo; x < hi; x++) items[x] = temp[x];
}

template <typename T, typename Before>
void mergeSort(vector<T>& items, Before before) {
    vector<T> temp(items.size());
    mergeSortRange(items, temp, 0, (int)items.size(), before);
}


// =====================================================================================
//  DATA STRUCTURE 10: AVL TREE  (balanced BST, week 10)
//  ---------------------------------------------------------------------------------
//  Stores every pair by its similarity score, so we can ask range questions like
//  "which pairs are between 50% and 70%?"
//  WHY AVL and not a plain BST: scores often arrive nearly sorted, and a plain BST
//       would then become a long chain (O(n) per search). AVL rotations keep the
//       height O(log n). Range query = O(log n + number of answers).
// =====================================================================================
struct AVLNode {
    double key;      // similarity score
    int value;       // index of the pair in the list of all pairs
    int height;
    AVLNode* left;
    AVLNode* right;
};

class AVLTree {
    AVLNode* root = nullptr;

    static int height(AVLNode* n) { return n ? n->height : 0; }
    static int balance(AVLNode* n) { return n ? height(n->left) - height(n->right) : 0; }
    static void update(AVLNode* n) { n->height = 1 + max(height(n->left), height(n->right)); }

    // Right rotation (x is y's left child):
    //        y                x
    //       / \              / \     .
    //      x   C    -->     A   y
    //     / \                  / \   .
    //    A   B                B   C
    static AVLNode* rotateRight(AVLNode* y) {
        AVLNode* x = y->left;
        y->left = x->right;
        x->right = y;
        update(y);
        update(x);
        return x;
    }

    // mirror image of rotateRight
    static AVLNode* rotateLeft(AVLNode* x) {
        AVLNode* y = x->right;
        x->right = y->left;
        y->left = x;
        update(x);
        update(y);
        return y;
    }

    static AVLNode* insert(AVLNode* node, double key, int value) {
        if (node == nullptr) return new AVLNode{key, value, 1, nullptr, nullptr};

        if (key < node->key) node->left = insert(node->left, key, value);
        else                 node->right = insert(node->right, key, value);   // equal keys go right

        update(node);
        int bal = balance(node);

        if (bal > 1) {                                   // left side too tall
            if (balance(node->left) < 0)                 // left-right case: first rotate child
                node->left = rotateLeft(node->left);
            return rotateRight(node);
        }
        if (bal < -1) {                                  // right side too tall
            if (balance(node->right) > 0)                // right-left case
                node->right = rotateRight(node->right);
            return rotateLeft(node);
        }
        return node;
    }

    // In-order walk that skips whole subtrees that cannot be in [lo, hi].
    static void rangeQuery(AVLNode* node, double lo, double hi, vector<int>& out) {
        if (node == nullptr) return;
        if (lo <= node->key) rangeQuery(node->left, lo, hi, out);      // smaller keys are left (rotations can move equal keys here too)
        if (node->key >= lo && node->key <= hi) out.push_back(node->value);
        if (hi >= node->key) rangeQuery(node->right, lo, hi, out);     // bigger/equal keys are right
    }

    static void destroy(AVLNode* node) {
        if (!node) return;
        destroy(node->left);
        destroy(node->right);
        delete node;
    }

public:
    AVLTree() {}
    AVLTree(const AVLTree&) = delete;
    AVLTree& operator=(const AVLTree&) = delete;
    ~AVLTree() { destroy(root); }

    void insert(double key, int value) { root = insert(root, key, value); }
    vector<int> range(double lo, double hi) const { vector<int> out; rangeQuery(root, lo, hi, out); return out; }
    int treeHeight() const { return height(root); }
};


// =====================================================================================
//  DATA STRUCTURE 11: UNION-FIND / DISJOINT SETS  (week 11)
//  ---------------------------------------------------------------------------------
//  Groups students into clusters: if A~B and B~C, then A, B, C are one cluster.
//  Also used inside Kruskal's algorithm.
//  WHY: pairs arrive one by one. Union-find merges groups as they arrive in almost
//       O(1) each (path compression + union by rank), instead of re-running BFS.
// =====================================================================================
class UnionFind {
    vector<int> parent;
    vector<int> rankOf;   // rough height of each tree

public:
    explicit UnionFind(int n) : parent(n), rankOf(n, 0) {
        for (int i = 0; i < n; i++) parent[i] = i;     // everyone starts alone
    }

    // Find the leader of x's group. Path compression: point everyone on the way
    // straight at the leader, so the next search is faster.
    int find(int x) {
        if (parent[x] != x) parent[x] = find(parent[x]);
        return parent[x];
    }

    // Join the groups of a and b. Returns false if they were already together.
    bool unite(int a, int b) {
        int ra = find(a), rb = find(b);
        if (ra == rb) return false;
        if (rankOf[ra] < rankOf[rb]) swap(ra, rb);     // union by rank: short tree under tall
        parent[rb] = ra;
        if (rankOf[ra] == rankOf[rb]) rankOf[ra]++;
        return true;
    }
};


// =====================================================================================
//  DATA STRUCTURE 12: GRAPH (adjacency list) + KRUSKAL + BFS  (weeks 14-15)
//  ---------------------------------------------------------------------------------
//  Inside each cluster:
//    KRUSKAL builds a MAXIMUM spanning tree: the strongest links that still connect
//            everyone. This shows the most likely "chain" of similarity (A-B-C).
//    BFS     from the most connected student gives each student a level
//            (0, 1, 2, ...), which is their row in the report.
// =====================================================================================
struct Edge {
    int u, v;        // two students (positions inside the cluster)
    double w;        // similarity score
};

class Graph {
    struct AdjNode {
        int to;
        double w;
        AdjNode* next;
    };
    int n;
    AdjNode** adj;   // adj[u] = linked list of u's neighbours

public:
    explicit Graph(int n) : n(n) {
        adj = new AdjNode*[n];
        for (int i = 0; i < n; i++) adj[i] = nullptr;
    }
    Graph(const Graph&) = delete;
    Graph& operator=(const Graph&) = delete;
    ~Graph() {
        for (int i = 0; i < n; i++) {
            AdjNode* e = adj[i];
            while (e) { AdjNode* next = e->next; delete e; e = next; }
        }
        delete[] adj;
    }

    void addEdge(int u, int v, double w) {   // undirected: store both directions
        adj[u] = new AdjNode{v, w, adj[u]};
        adj[v] = new AdjNode{u, w, adj[v]};
    }

    // Breadth-first search. level[x] = number of edges between start and x.
    // Uses our CIRCULAR QUEUE: every student is queued at most once, so size n is enough.
    vector<int> bfsLevels(int start) const {
        vector<int> level(n, -1);
        CircularQueue<int> queue(n);
        level[start] = 0;
        queue.enqueue(start);
        while (!queue.isEmpty()) {
            int u = queue.dequeue();
            for (AdjNode* e = adj[u]; e != nullptr; e = e->next) {
                if (level[e->to] == -1) {
                    level[e->to] = level[u] + 1;
                    queue.enqueue(e->to);
                }
            }
        }
        return level;
    }
};

// Kruskal's algorithm for a MAXIMUM spanning tree:
//   1) sort edges from strongest to weakest (merge sort)
//   2) take an edge if its two ends are not connected yet (union-find check)
vector<Edge> kruskalMaxTree(vector<Edge> edges, int n) {
    mergeSort(edges, [](const Edge& x, const Edge& y) { return x.w > y.w; });
    UnionFind uf(n);
    vector<Edge> tree;
    for (const Edge& e : edges)
        if (uf.unite(e.u, e.v)) tree.push_back(e);   // joins two separate parts: keep it
    return tree;
}


// =====================================================================================
//  DATA STRUCTURE 13: 2D ARRAY  (week 1-2)
//  ---------------------------------------------------------------------------------
//  The per-function similarity matrix: rows = functions of student A,
//  columns = functions of student B, cell = shared fingerprints.
//  WHY: the size (number of functions) is known before we fill it, and we look cells
//       up directly by [row][column], which an array does in O(1).
// =====================================================================================
class Matrix2D {
    int rows, cols;
    int** cell;

public:
    Matrix2D(int r, int c) : rows(r), cols(c) {
        cell = new int*[rows];
        for (int i = 0; i < rows; i++) {
            cell[i] = new int[cols];
            for (int j = 0; j < cols; j++) cell[i][j] = 0;
        }
    }
    Matrix2D(const Matrix2D&) = delete;
    Matrix2D& operator=(const Matrix2D&) = delete;
    ~Matrix2D() {
        for (int i = 0; i < rows; i++) delete[] cell[i];
        delete[] cell;
    }
    int& at(int r, int c) { return cell[r][c]; }
};


// =====================================================================================
//  ONE STUDENT'S SUBMISSION
// =====================================================================================
struct Fingerprint {
    ull hash;        // the chosen hash
    int lineStart;   // first line of the chunk it covers
    int lineEnd;     // last line of the chunk it covers
    int func;        // function the chunk starts in
    bool kept;       // false if it is starter code or code everyone writes
};

struct Submission {
    string name;                  // student name = file name without ".cpp"
    vector<string> lines;         // original source lines (for showing code in the report)
    vector<string> funcNames;     // index 0 is "(global)": code outside any function
    vector<Fingerprint> fps;      // the file's fingerprints
    vector<int> keptPerFunc;      // how many different kept fingerprints each function has
    int tokenCount = 0;           // tokens left after cleaning
    int removedStatements = 0;    // junk statements deleted in STEP 2
    int distinctKept = 0;         // number of different kept fingerprints (score denominator)
    bool bracketsOk = true;
    string bracketProblem;
};


// =====================================================================================
//  STEP 1: LEXER  -  turn source text into tokens
//  ---------------------------------------------------------------------------------
//  * comments, whitespace and #include lines are thrown away
//  * keywords and operators stay as they are:      for  while  int  +=  <<
//  * every other name becomes  V                   total -> V,  arr -> V
//  * every number becomes  N,  every string or char becomes  S
//  This is why renaming variables or changing numbers does not hide similarity.
// =====================================================================================

// Words that are kept as they are (C++ keywords + common library names).
// Everything else that looks like a name is replaced by V.
const char* KEEP_WORDS[] = {
    "auto", "bool", "break", "case", "catch", "char", "class", "const", "continue",
    "default", "delete", "do", "double", "else", "enum", "false", "float", "for",
    "if", "inline", "int", "long", "namespace", "new", "nullptr", "private",
    "protected", "public", "return", "short", "signed", "sizeof", "static",
    "struct", "switch", "template", "this", "throw", "true", "try", "typedef",
    "typename", "unsigned", "using", "void", "while", "NULL",
    "std", "cout", "cin", "cerr", "endl", "string", "vector", "getline",
    "printf", "scanf", "swap", "max", "min", "sqrt", "pow", "abs"
};

bool isKeepWord(const string& word) {
    for (const char* k : KEEP_WORDS)
        if (word == k) return true;
    return false;
}

// Multi-character operators. LONGEST FIRST, so "<<=" is found before "<<" and "<".
const char* OPERATORS[] = {
    "<<=", ">>=", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "++", "--",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "->", "::"
};

void tokenize(const string& src, TokenList& out) {
    size_t i = 0, n = src.size();
    int line = 1;
    bool lineStart = true;   // true until we see something other than spaces on this line

    while (i < n) {
        char c = src[i];

        // new line
        if (c == '\n') { line++; i++; lineStart = true; continue; }

        // spaces and tabs
        if (isspace((unsigned char)c)) { i++; continue; }

        // preprocessor line (#include, #define ...): skip the whole line
        if (c == '#' && lineStart) {
            while (i < n && src[i] != '\n') {
                if (src[i] == '\\' && i + 1 < n && src[i + 1] == '\n') { line++; i++; }  // line continues
                i++;
            }
            continue;
        }
        lineStart = false;

        // // comment: skip to end of line
        if (c == '/' && i + 1 < n && src[i + 1] == '/') {
            while (i < n && src[i] != '\n') i++;
            continue;
        }

        // /* comment */: skip to the closing */
        if (c == '/' && i + 1 < n && src[i + 1] == '*') {
            i += 2;
            while (i + 1 < n && !(src[i] == '*' && src[i + 1] == '/')) {
                if (src[i] == '\n') line++;
                i++;
            }
            i += 2;
            continue;
        }

        // string "..." or character '.' literal  ->  S
        if (c == '"' || c == '\'') {
            char quote = c;
            size_t start = i;
            int startLine = line;
            i++;
            while (i < n && src[i] != quote) {
                if (src[i] == '\\') i++;          // skip escaped character like \" or \n
                else if (src[i] == '\n') line++;
                i++;
            }
            i++;                                  // closing quote
            out.pushBack(Token{src.substr(start, i - start), "S", startLine, 0});
            continue;
        }

        // number  ->  N
        if (isdigit((unsigned char)c) || (c == '.' && i + 1 < n && isdigit((unsigned char)src[i + 1]))) {
            size_t start = i;
            while (i < n && (isalnum((unsigned char)src[i]) || src[i] == '.')) i++;
            out.pushBack(Token{src.substr(start, i - start), "N", line, 0});
            continue;
        }

        // word: keyword stays, any other name becomes V
        if (isalpha((unsigned char)c) || c == '_') {
            size_t start = i;
            while (i < n && (isalnum((unsigned char)src[i]) || src[i] == '_')) i++;
            string word = src.substr(start, i - start);
            out.pushBack(Token{word, isKeepWord(word) ? word : "V", line, 0});
            continue;
        }

        // operator: try the multi-character ones first
        bool matched = false;
        for (const char* op : OPERATORS) {
            size_t len = string(op).size();
            if (src.compare(i, len, op) == 0) {
                out.pushBack(Token{op, op, line, 0});
                i += len;
                matched = true;
                break;
            }
        }
        if (matched) continue;

        // any other single character: ; , ( ) { } + - * / < > = ...
        out.pushBack(Token{string(1, c), string(1, c), line, 0});
        i++;
    }
}


// =====================================================================================
//  STEP 2: CLEAN  -  delete statements that do nothing      [DOUBLY LINKED LIST]
//  ---------------------------------------------------------------------------------
//  A copier can hide copied code by putting junk between the real lines.
//  The junk breaks the chunks of k tokens, so fewer fingerprints match. We delete:
//     1)  cout << " " << endl;     (prints only spaces / new lines)
//     2)  ;                         (empty statement)
//     3)  x = x;   x += 0;   x -= 0;   x *= 1;   x /= 1;
//  The number of deleted statements is shown in the report: lots of junk is suspicious.
//  (A plain  cout << endl;  is also deleted so it cannot break chunks, but it is NOT
//   counted as junk, because students often use it honestly to print an empty line.)
// =====================================================================================

// True for string/char literals that contain only spaces, tabs or \n, e.g. " "  "\n"  ""  ' '
bool isBlankLiteral(const Token& t) {
    if (t.norm != "S" || t.text.size() < 2) return false;
    string inside = t.text.substr(1, t.text.size() - 2);       // drop the quotes
    for (size_t i = 0; i < inside.size(); i++) {
        char c = inside[i];
        if (c == ' ' || c == '\t') continue;
        if (c == '\\' && i + 1 < inside.size() && (inside[i + 1] == 'n' || inside[i + 1] == 't')) { i++; continue; }
        return false;
    }
    return true;
}

bool textIs(TokenNode* node, const char* s) { return node != nullptr && node->tok.text == s; }

// A statement starts at the beginning of the file or right after ; { or }
bool startsStatement(TokenNode* node) {
    TokenNode* p = node->prev;
    return p == nullptr || textIs(p, ";") || textIs(p, "{") || textIs(p, "}");
}

// True for literals that only print new lines, e.g.  "\n"   '\n'
bool isNewlineLiteral(const Token& t) {
    if (t.norm != "S" || t.text.size() < 4) return false;
    string inside = t.text.substr(1, t.text.size() - 2);
    for (size_t i = 0; i + 1 < inside.size(); i += 2)
        if (inside[i] != '\\' || inside[i + 1] != 'n') return false;
    return inside.size() % 2 == 0;
}

// Pattern 1:   [std::] cout << (" " | "\n" | endl) ... ;
// Returns the ';' node if the statement matches, otherwise nullptr.
// 'onlyNewLines' is set to true if the statement just prints empty lines (not counted as junk).
TokenNode* matchBlankCout(TokenNode* start, bool& onlyNewLines) {
    onlyNewLines = true;
    TokenNode* p = start;
    if (textIs(p, "std") && textIs(p->next, "::")) p = p->next->next;
    if (!textIs(p, "cout")) return nullptr;
    p = p->next;

    bool printedSomething = false;
    while (textIs(p, "<<")) {
        p = p->next;
        if (p == nullptr) return nullptr;
        if (textIs(p, "std") && textIs(p->next, "::")) p = p->next->next;   // std::endl
        if (p != nullptr && (p->tok.text == "endl" || isBlankLiteral(p->tok))) {
            printedSomething = true;
            if (p->tok.text != "endl" && !isNewlineLiteral(p->tok)) onlyNewLines = false;   // prints spaces
            p = p->next;
        } else {
            return nullptr;      // prints something real: not junk
        }
    }
    return (printedSomething && textIs(p, ";")) ? p : nullptr;
}

// Pattern 3:   x = x ;    x += 0 ;   x -= 0 ;   x *= 1 ;   x /= 1 ;
TokenNode* matchUselessAssign(TokenNode* start) {
    if (start->tok.norm != "V") return nullptr;
    TokenNode* op = start->next;
    if (op == nullptr || op->next == nullptr || !textIs(op->next->next, ";")) return nullptr;
    TokenNode* value = op->next;

    if (op->tok.text == "=" && value->tok.text == start->tok.text) return value->next;   // x = x;
    if ((op->tok.text == "+=" || op->tok.text == "-=") && value->tok.text == "0") return value->next;
    if ((op->tok.text == "*=" || op->tok.text == "/=") && value->tok.text == "1") return value->next;
    return nullptr;
}

// Walks the list once and unlinks the junk. Returns how many junk statements were removed.
int removeUselessStatements(TokenList& list) {
    int removed = 0;
    int parenDepth = 0;   // we are inside ( ... ) when > 0, e.g. inside  for( ; ; )
    TokenNode* node = list.head;

    while (node != nullptr) {
        // Pattern 2: an empty ';' right after ; or {   (not the ';' inside for( ; ; ),
        // and not after '}' because  struct X { ... };  needs that ';')
        if (parenDepth == 0 && textIs(node, ";") && node->prev != nullptr &&
            (textIs(node->prev, ";") || textIs(node->prev, "{"))) {
            node = list.remove(node);                 // O(1) thanks to the doubly linked list
            removed++;
            continue;
        }

        // Patterns 1 and 3 must start at the beginning of a statement
        if (parenDepth == 0 && startsStatement(node)) {
            bool onlyNewLines = false;
            TokenNode* end = matchBlankCout(node, onlyNewLines);
            if (end == nullptr) { end = matchUselessAssign(node); onlyNewLines = false; }
            if (end != nullptr) {
                TokenNode* after = end->next;
                while (node != after) node = list.remove(node);   // unlink the whole statement
                if (!onlyNewLines) removed++;                      // empty-line prints are not junk
                continue;
            }
        }

        if (textIs(node, "(")) parenDepth++;
        if (textIs(node, ")") && parenDepth > 0) parenDepth--;
        node = node->next;
    }
    return removed;
}


// =====================================================================================
//  STEP 3: SPLIT INTO FUNCTIONS + CHECK BRACKETS      [STACK]
//  ---------------------------------------------------------------------------------
//  Push every ( [ {  and pop it at the matching  ) ] }.
//  - A wrong closing bracket, or brackets left open at the end, means the file is
//    malformed; the report says so instead of silently giving wrong results.
//  - A '{' at the top level (nothing open) right after "name(...)" starts a function.
//    Every token is labelled with its function, for the per-function matrix.
//  (Methods written inside a class body are counted as part of "(global)".)
// =====================================================================================
void splitFunctions(TokenList& list, Submission& sub) {
    sub.funcNames.push_back("(global)");
    Stack<char> open;                  // brackets that are still open
    int braceDepth = 0;                // how many { are open
    int current = 0;                   // function we are inside right now
    string pendingName;                // last "name(" seen at the top level
    TokenNode* headerStart = list.head;   // first token of the current top-level statement
    TokenNode* pendingStart = nullptr;

    for (TokenNode* node = list.head; node != nullptr; node = node->next) {
        const string& t = node->tok.text;
        node->tok.func = current;

        // remember "name (" at the top level: it may be a function header
        if (braceDepth == 0 && node->tok.norm == "V" && textIs(node->next, "(")) {
            pendingName = t;
            pendingStart = headerStart;
        }

        if (t == "(" || t == "[" || t == "{") {
            if (t == "{" && braceDepth == 0 && !pendingName.empty()) {
                // a function body starts here
                sub.funcNames.push_back(pendingName);
                current = (int)sub.funcNames.size() - 1;
                // re-label the header tokens ("int sum(int a, int b)") as part of this function
                for (TokenNode* p = pendingStart; p != nullptr && p != node->next; p = p->next)
                    p->tok.func = current;
                pendingName.clear();
            }
            open.push(t[0]);
            if (t == "{") braceDepth++;
        }
        else if (t == ")" || t == "]" || t == "}") {
            char expected = (t == ")") ? '(' : (t == "]") ? '[' : '{';
            if (open.isEmpty() || open.peek() != expected) {
                if (sub.bracketsOk) {
                    sub.bracketsOk = false;
                    sub.bracketProblem = "unexpected '" + t + "' on line " + to_string(node->tok.line);
                }
            } else {
                open.pop();
            }
            if (t == "}") {
                braceDepth = max(0, braceDepth - 1);
                if (braceDepth == 0) {          // back at the top level: function ended
                    current = 0;
                    pendingName.clear();
                    headerStart = node->next;
                }
            }
        }
        else if (t == ";" && braceDepth == 0) {  // a top-level statement ended (e.g. a prototype)
            pendingName.clear();
            headerStart = node->next;
        }
    }

    if (!open.isEmpty() && sub.bracketsOk) {
        sub.bracketsOk = false;
        sub.bracketProblem = to_string(open.size()) + " bracket(s) never closed";
    }
}


// =====================================================================================
//  STEPS 4 + 5: HASH EVERY CHUNK, THEN WINNOW      [ROLLING HASH + CIRCULAR QUEUE + DEQUE]
//  ---------------------------------------------------------------------------------
//  STEP 4: hashes[i] = hash of tokens i .. i+k-1  (a chunk of k tokens)
//  STEP 5: keeping every hash would make the index huge. Winnowing keeps only the
//          SMALLEST hash in every window of w consecutive hashes.
//          Guarantee: any copied piece of at least (w + k - 1) tokens shares at least one
//          fingerprint with the original, because both files pick the same minimum
//          from the same window.
// =====================================================================================
void makeFingerprints(TokenList& list, Submission& sub, const Settings& s) {
    // copy the cleaned tokens into simple arrays
    vector<ull> codes;
    vector<int> lines, funcs;
    for (TokenNode* node = list.head; node != nullptr; node = node->next) {
        codes.push_back(tokenCode(node->tok.norm));
        lines.push_back(node->tok.line);
        funcs.push_back(node->tok.func);
    }
    sub.tokenCount = (int)codes.size();
    if ((int)codes.size() < s.k) return;           // file too short to fingerprint

    // STEP 4: rolling hash over every chunk of k tokens
    vector<ull> hashes;
    RollingHash roller(s.k);
    for (ull code : codes) {
        roller.push(code);
        if (roller.ready()) hashes.push_back(roller.value());
    }

    // STEP 5: winnowing with a deque (sliding window minimum)
    int m = (int)hashes.size();
    int w = min(s.w, m);
    Deque<int> window(w + 1);      // holds POSITIONS of candidate minimums, smallest at the front
    int lastPicked = -1;

    for (int i = 0; i < m; i++) {
        // a new hash makes any bigger (or equal) hash behind it useless: drop them from the back
        while (!window.isEmpty() && hashes[window.back()] >= hashes[i]) window.popBack();
        window.pushBack(i);

        // drop the front if it has slid out of the window
        if (window.front() <= i - w) window.popFront();

        // once the first full window is seen, the front is the window's minimum
        if (i >= w - 1) {
            int best = window.front();
            if (best != lastPicked) {               // don't record the same position twice
                sub.fps.push_back(Fingerprint{hashes[best], lines[best], lines[best + s.k - 1], funcs[best], true});
                lastPicked = best;
            }
        }
    }
}


// =====================================================================================
//  STEPS 1-5 FOR ONE FILE
// =====================================================================================
bool loadFile(const string& path, string& text) {
    ifstream in(path, ios::binary);
    if (!in) return false;
    stringstream buffer;
    buffer << in.rdbuf();
    text = buffer.str();
    return true;
}

Submission processFile(const string& path, const string& name, const Settings& s) {
    Submission sub;
    sub.name = name;

    string text;
    if (!loadFile(path, text)) {
        cerr << "  could not read " << path << "\n";
        return sub;
    }

    // keep the original lines for showing code in the report
    string line;
    stringstream lineReader(text);
    while (getline(lineReader, line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        sub.lines.push_back(line);
    }

    TokenList tokens;
    tokenize(text, tokens);                                 // STEP 1
    sub.removedStatements = removeUselessStatements(tokens); // STEP 2
    splitFunctions(tokens, sub);                            // STEP 3
    makeFingerprints(tokens, sub, s);                       // STEPS 4 + 5
    return sub;
}


// =====================================================================================
//  REPORT HELPERS (STEP 10)
// =====================================================================================

// Cuts or pads text to exactly 'width' characters, so table columns line up.
string fit(string text, int width) {
    for (char& c : text) if (c == '\t') c = ' ';
    if ((int)text.size() > width) return text.substr(0, width - 1) + "~";   // ~ means "cut here"
    return text + string(width - text.size(), ' ');
}

// Prints a section heading with a line under it.
void heading(const string& title) {
    cout << "\n" << title << "\n" << string(title.size(), '-') << "\n";
}

// One matching chunk: lines in file A and the matching lines in file B.
struct LineMatch {
    int aStart, aEnd, bStart, bEnd;
};

// Everything the report shows about one pair.
struct PairDetail {
    vector<LineMatch> ranges;     // merged matching line ranges
    vector<int> rowFuncs;         // functions of A shown as rows
    vector<int> colFuncs;         // functions of B shown as columns
    vector<vector<double>> cellPercent;
};

// The same chunk can appear several times in one function. For the per-function matrix it
// must count once, so this returns true only for its FIRST appearance in that function.
bool firstInFunction(const IndexEntry* entry, int student, int fpIndex, const Submission& sub) {
    for (Posting* p = entry->first; p != nullptr; p = p->next) {
        if (p->student != student) continue;
        if (p->fpIndex == fpIndex) return true;                              // reached it: it is the first
        if (sub.fps[p->fpIndex].func == sub.fps[fpIndex].func) return false; // an earlier copy exists
    }
    return true;
}

// Builds the per-function matrix and the matching line ranges for students a and b.
PairDetail buildPairDetail(int a, int b, const vector<Submission>& subs, const InvertedIndex& index) {
    const Submission& A = subs[a];
    const Submission& B = subs[b];
    Matrix2D shared((int)A.funcNames.size(), (int)B.funcNames.size());   // 2D ARRAY
    vector<LineMatch> matches;

    // For each kept fingerprint of A, look it up in the index and find B's copies.
    for (int i = 0; i < (int)A.fps.size(); i++) {
        const Fingerprint& fpA = A.fps[i];
        if (!fpA.kept) continue;
        IndexEntry* entry = index.find(fpA.hash);
        if (entry == nullptr) continue;
        bool countInMatrix = firstInFunction(entry, a, i, A);
        bool lineMatchSaved = false;
        for (Posting* p = entry->first; p != nullptr; p = p->next) {
            if (p->student < b) continue;
            if (p->student > b) break;                 // postings are in student order
            const Fingerprint& fpB = B.fps[p->fpIndex];
            if (!lineMatchSaved) {                     // one line match in B is enough
                matches.push_back(LineMatch{fpA.lineStart, fpA.lineEnd, fpB.lineStart, fpB.lineEnd});
                lineMatchSaved = true;
            }
            // matrix: every function of B that contains this chunk gets credit, once
            if (countInMatrix && firstInFunction(entry, b, p->fpIndex, B))
                shared.at(fpA.func, fpB.func)++;
        }
    }

    PairDetail d;

    // ---- matrix: percent = shared / (kept fingerprints of the smaller function) ----
    for (int f = 0; f < (int)A.funcNames.size(); f++) if (A.keptPerFunc[f] > 0) d.rowFuncs.push_back(f);
    for (int g = 0; g < (int)B.funcNames.size(); g++) if (B.keptPerFunc[g] > 0) d.colFuncs.push_back(g);
    for (int f : d.rowFuncs) {
        vector<double> row;
        for (int g : d.colFuncs) {
            int smaller = min(A.keptPerFunc[f], B.keptPerFunc[g]);
            double pct = 100.0 * shared.at(f, g) / smaller;
            row.push_back(min(pct, 100.0));
        }
        d.cellPercent.push_back(row);
    }

    // ---- line ranges: sort the matches (MERGE SORT), then join neighbours ----
    mergeSort(matches, [](const LineMatch& x, const LineMatch& y) {
        if (x.aStart != y.aStart) return x.aStart < y.aStart;
        return x.bStart < y.bStart;
    });
    for (const LineMatch& m : matches) {
        if (!d.ranges.empty()) {
            LineMatch& last = d.ranges.back();
            bool touchesA = m.aStart <= last.aEnd + 1;
            bool touchesB = m.bStart >= last.bStart - 1 && m.bStart <= last.bEnd + 1;
            if (touchesA && touchesB) {               // continues the previous range: extend it
                last.aEnd = max(last.aEnd, m.aEnd);
                last.bEnd = max(last.bEnd, m.bEnd);
                continue;
            }
        }
        d.ranges.push_back(m);
    }
    return d;
}

// Prints the longest matching part of two files side by side.
void printSideBySide(const Submission& A, const Submission& B, const LineMatch& m, int maxLines) {
    const int width = 50;                              // characters of code per side
    int rowsNeeded = max(m.aEnd - m.aStart, m.bEnd - m.bStart) + 1;
    int rows = min(rowsNeeded, maxLines);

    // one cell = line number + code, or blanks if that side has no more lines
    auto cell = [&](const Submission& sub, int line, int end) {
        if (line > end || line > (int)sub.lines.size()) return string(width + 5, ' ');
        ostringstream out;
        out << setw(4) << line << " " << fit(sub.lines[line - 1], width);
        return out.str();
    };

    cout << "     " << fit(A.name, width) << " |      " << B.name << "\n";
    for (int r = 0; r < rows; r++)
        cout << cell(A, m.aStart + r, m.aEnd) << " | " << cell(B, m.bStart + r, m.bEnd) << "\n";
    if (rowsNeeded > rows) cout << "     ... " << rowsNeeded - rows << " more lines\n";
}

// Prints the per-function matrix. Wide matrices are split into blocks so they fit the window.
void printMatrix(const Submission& A, const Submission& B, const PairDetail& d) {
    const int columnsPerBlock = 7, nameWidth = 16, cellWidth = 13;
    for (size_t from = 0; from < d.colFuncs.size(); from += columnsPerBlock) {
        size_t to = min(from + columnsPerBlock, d.colFuncs.size());
        cout << "    " << fit("", nameWidth);
        for (size_t c = from; c < to; c++) cout << " " << fit(B.funcNames[d.colFuncs[c]], cellWidth - 1);
        cout << "\n";
        for (size_t r = 0; r < d.rowFuncs.size(); r++) {
            cout << "    " << fit(A.funcNames[d.rowFuncs[r]], nameWidth);
            for (size_t c = from; c < to; c++) cout << " " << fit(percentText(d.cellPercent[r][c]), cellWidth - 1);
            cout << "\n";
        }
        if (to < d.colFuncs.size()) cout << "\n";
    }
}


// =====================================================================================
//  COMMAND LINE
// =====================================================================================
bool parseArgs(int argc, char* argv[], Settings& s) {
    for (int i = 1; i < argc; i++) {
        string arg = argv[i];
        bool hasValue = i + 1 < argc;
        if      (arg == "--starter" && hasValue) s.starterFile = argv[++i];
        else if (arg == "--k"       && hasValue) s.k = atoi(argv[++i]);
        else if (arg == "--w"       && hasValue) s.w = atoi(argv[++i]);
        else if (arg == "--top"     && hasValue) s.topK = atoi(argv[++i]);
        else if (arg == "--cluster" && hasValue) s.clusterThreshold = atof(argv[++i]);
        else if (arg == "--common"  && hasValue) s.commonPercent = atof(argv[++i]);
        else if (arg == "--details" && hasValue) s.details = atoi(argv[++i]);
        else if (arg.rfind("--", 0) == 0) { cerr << "Unknown option " << arg << "\n"; return false; }
        else s.folder = arg;
    }
    if (s.folder.empty()) return false;
    if (s.k < 2) s.k = 2;
    if (s.w < 1) s.w = 1;
    if (s.topK < 1) s.topK = 1;
    if (s.details < 0) s.details = 0;
    return true;
}


// =====================================================================================
//  MAIN
// =====================================================================================
int main(int argc, char* argv[]) {
    Settings s;
    if (!parseArgs(argc, argv, s)) {
        cout << "Usage: CodeTrace <submissions-folder> [--starter file.cpp] [--k 8] [--w 4]\n"
                "                 [--top 10] [--cluster 50] [--common 30] [--details 3]\n";
        return 1;
    }
    auto startTime = chrono::steady_clock::now();

    // ---------------------------------------------------------------- find the files
    if (!fs::is_directory(s.folder)) {
        cerr << "Folder not found: " << s.folder << "\n";
        return 1;
    }
    vector<fs::path> files;
    for (const auto& item : fs::directory_iterator(s.folder)) {
        if (!item.is_regular_file() || item.path().extension() != ".cpp") continue;
        if (!s.starterFile.empty() && fs::exists(s.starterFile) &&
            fs::equivalent(item.path(), s.starterFile)) continue;      // the starter is not a student
        files.push_back(item.path());
    }
    mergeSort(files, [](const fs::path& x, const fs::path& y) {         // alphabetical order
        return x.filename().string() < y.filename().string();
    });
    int N = (int)files.size();
    if (N < 2) {
        cerr << "Need at least 2 .cpp files in " << s.folder << "\n";
        return 1;
    }
    cout << "CodeTrace: comparing " << N << " submissions in " << s.folder << "\n";

    // ---------------------------------------------------------------- STEPS 1-5 for every file
    vector<Submission> subs;
    for (const fs::path& p : files) subs.push_back(processFile(p.string(), p.stem().string(), s));

    // ---------------------------------------------------------------- starter code -> STOP-LIST
    // Fingerprints of the teacher's code are stored in a double-hashing table.
    // Matches inside starter code are not evidence of anything, so they are ignored.
    DoubleHashTable stopList(64);
    if (!s.starterFile.empty()) {
        Submission starter = processFile(s.starterFile, "starter", s);
        for (const Fingerprint& fp : starter.fps) stopList.add(fp.hash, 1);
        cout << "  starter code: " << starter.fps.size() << " fingerprints will be ignored\n";
    }
    for (Submission& sub : subs)
        for (Fingerprint& fp : sub.fps)
            if (stopList.contains(fp.hash)) fp.kept = false;

    // ---------------------------------------------------------------- STEP 6: build the INDEX
    ull totalFps = 0;
    for (const Submission& sub : subs) totalFps += sub.fps.size();
    InvertedIndex index(totalFps);
    for (int st = 0; st < N; st++)
        for (int i = 0; i < (int)subs[st].fps.size(); i++)
            if (subs[st].fps[i].kept) index.add(subs[st].fps[i].hash, st, i);

    // ---------------------------------------------------------------- remove "code everyone writes"
    // A fingerprint that more than commonPercent of the class has (e.g. the usual
    // for (int i = 0; i < n; i++) loop) tells us nothing about copying, so it is ignored.
    // In a small class we never go below 4 students, so a small group of copiers
    // cannot make their own shared code look "common".
    int commonLimit = max(4, (int)(s.commonPercent / 100.0 * N));
    int commonCount = 0;

    // ---------------------------------------------------------------- STEP 7: SCORE every pair
    // Walk every index entry. Every pair of students inside the same entry shares that
    // fingerprint, so their counter goes up by 1. Pairs that share nothing are never touched.
    DoubleHashTable pairCounter(1024);
    vector<int> studentsHere;
    for (ull bkt = 0; bkt < index.size(); bkt++) {
        for (IndexEntry* entry = index.bucket(bkt); entry != nullptr; entry = entry->nextInChain) {
            if (entry->studentCount > commonLimit) { entry->common = true; commonCount++; continue; }

            // the different students in this entry (postings are in student order)
            studentsHere.clear();
            for (Posting* p = entry->first; p != nullptr; p = p->next)
                if (studentsHere.empty() || studentsHere.back() != p->student)
                    studentsHere.push_back(p->student);

            for (int st : studentsHere) subs[st].distinctKept++;
            for (size_t i = 0; i < studentsHere.size(); i++)
                for (size_t j = i + 1; j < studentsHere.size(); j++) {
                    ull key = (ull)studentsHere[i] * N + studentsHere[j];   // pair (a, b) as one number
                    pairCounter.add(key, 1);
                }
        }
    }

    // mark which fingerprints survived, and count them per function (for the matrix)
    for (int st = 0; st < N; st++) {
        Submission& sub = subs[st];
        sub.keptPerFunc.assign(sub.funcNames.size(), 0);
        for (int i = 0; i < (int)sub.fps.size(); i++) {
            Fingerprint& fp = sub.fps[i];
            if (!fp.kept) continue;
            IndexEntry* entry = index.find(fp.hash);
            fp.kept = (entry != nullptr && !entry->common);
            if (fp.kept && firstInFunction(entry, st, i, sub)) sub.keptPerFunc[fp.func]++;
        }
    }

    // turn the counters into similarity scores:
    //    score = shared fingerprints / fingerprints of the SMALLER file
    // (using the smaller file means "half of B was copied into a big A" still scores high)
    vector<PairResult> allPairs;
    for (ull slot = 0; slot < pairCounter.slotCount(); slot++) {
        if (!pairCounter.slotUsed(slot)) continue;
        ull key = pairCounter.slotKey(slot);
        int a = (int)(key / N), b = (int)(key % N);
        int shared = pairCounter.slotValue(slot);
        int smaller = min(subs[a].distinctKept, subs[b].distinctKept);
        double score = smaller > 0 ? min(100.0, 100.0 * shared / smaller) : 0.0;
        allPairs.push_back(PairResult{a, b, shared, score});
    }

    // ---------------------------------------------------------------- STEP 8a: TOP K with a MIN-HEAP
    MinHeap heap;
    for (const PairResult& p : allPairs) {
        if (heap.size() < s.topK) heap.push(p);
        else if (weaker(heap.top(), p)) { heap.popMin(); heap.push(p); }   // beats the weakest
    }
    vector<PairResult> topPairs(heap.size());
    for (int i = heap.size() - 1; i >= 0; i--) topPairs[i] = heap.popMin();   // strongest first

    // ---------------------------------------------------------------- STEP 8b: score bands with an AVL TREE
    AVLTree byScore;
    for (int i = 0; i < (int)allPairs.size(); i++) byScore.insert(allPairs[i].score, i);
    struct Band { const char* label; double lo, hi; };
    Band bands[] = { {"70% - 100%", 70, 100}, {"50% - 69%", 50, 69.9999}, {"30% - 49%", 30, 49.9999} };

    // ---------------------------------------------------------------- STEP 9: CLUSTERS with UNION-FIND
    UnionFind groups(N);
    for (const PairResult& p : allPairs)
        if (p.score >= s.clusterThreshold) groups.unite(p.a, p.b);

    vector<vector<int>> membersOf(N);                       // leader -> members
    for (int st = 0; st < N; st++) membersOf[groups.find(st)].push_back(st);
    vector<vector<int>> clusters;
    vector<int> clusterOf(N, -1);
    for (int leader = 0; leader < N; leader++) {
        if (membersOf[leader].size() < 2) continue;         // a group of 1 is not a cluster
        for (int st : membersOf[leader]) clusterOf[st] = (int)clusters.size();
        clusters.push_back(membersOf[leader]);
    }

    double seconds = chrono::duration<double>(chrono::steady_clock::now() - startTime).count();

    // =================================================================================
    //  STEP 10: PRINT THE REPORT IN THE TERMINAL
    // =================================================================================

    // ---- short answer first: only the similarity between the files
    heading("SIMILARITY");
    for (size_t i = 0; i < topPairs.size(); i++) {
        const PairResult& p = topPairs[i];
        cout << "  " << fit(subs[p.a].name, 25) << " <-> " << fit(subs[p.b].name, 25)
             << " " << setw(4) << percentText(p.score) << "\n";
    }
    if (topPairs.empty()) cout << "  These files have nothing in common (0%).\n";

    // ---- the full report is printed only if the user types y
    cout << "\nSHOW MORE? (y/n): ";
    string answer;
    getline(cin, answer);                            // just pressing Enter counts as "no"
    stringstream(answer) >> answer;                  // drop any spaces around the answer
    if (answer != "y" && answer != "Y" && answer != "yes") return 0;

    cout << "\nAny copied piece of " << (s.k + s.w - 1) << "+ tokens is caught. Finished in "
         << fixed << setprecision(3) << seconds << " s.\n"
         << "Note: this shows SIMILARITY, not proof of copying.\n";

    // ---- every file
    heading("SUBMISSIONS");
    cout << "  " << fit("Student", 26) << fit("Tokens", 9) << fit("Fingerprints", 15)
         << fit("Cluster", 10) << fit("Brackets", 10) << "Junk removed\n";
    for (int st = 0; st < N; st++) {
        const Submission& sub = subs[st];
        cout << "  " << fit(sub.name, 25) << " " << fit(to_string(sub.tokenCount), 9)
             << fit(to_string(sub.distinctKept), 15)
             << fit(clusterOf[st] >= 0 ? "#" + to_string(clusterOf[st] + 1) : "-", 10)
             << fit(sub.bracketsOk ? "OK" : "PROBLEM", 10) << sub.removedStatements
             << (sub.removedStatements >= 5 ? "  <-- suspicious padding" : "") << "\n";
        if (!sub.bracketsOk) cout << "      bracket problem: " << sub.bracketProblem << "\n";
    }

    // ---- top pairs
    heading("MOST SIMILAR PAIRS");
    cout << "  " << allPairs.size() << " of " << (ull)N * (N - 1) / 2 << " pairs share something.\n";
    for (size_t i = 0; i < topPairs.size(); i++) {
        const PairResult& p = topPairs[i];
        cout << "  " << setw(2) << i + 1 << ". " << fit(subs[p.a].name, 25) << " <-> "
             << fit(subs[p.b].name, 25) << " " << setw(4) << percentText(p.score)
             << "   (" << p.shared << " shared fingerprints)\n";
    }
    if (topPairs.empty()) cout << "  No similar pairs found.\n";

    // ---- score bands (AVL range queries)
    heading("PAIRS BY SCORE BAND");
    for (const Band& band : bands) {
        vector<int> found = byScore.range(band.lo, band.hi);
        cout << "  " << band.label << " : " << found.size() << (found.size() == 1 ? " pair\n" : " pairs\n");
    }

    // ---- clusters (Kruskal + BFS)
    heading("CLUSTERS (pairs of at least " + percentText(s.clusterThreshold) + " joined together)");
    if (clusters.empty()) cout << "  No clusters.\n";

    for (size_t c = 0; c < clusters.size(); c++) {
        const vector<int>& members = clusters[c];
        int m = (int)members.size();

        // position of each student inside this cluster (0 .. m-1)
        vector<int> localIndex(N, -1);
        for (int i = 0; i < m; i++) localIndex[members[i]] = i;

        // edges = pairs inside the cluster that pass the threshold
        vector<Edge> edges;
        vector<double> total(m, 0.0);
        for (const PairResult& p : allPairs) {
            int u = localIndex[p.a], v = localIndex[p.b];
            if (u < 0 || v < 0 || p.score < s.clusterThreshold) continue;
            edges.push_back(Edge{u, v, p.score});
            total[u] += p.score;
            total[v] += p.score;
        }

        vector<Edge> tree = kruskalMaxTree(edges, m);    // KRUSKAL

        Graph g(m);                                      // GRAPH of the tree edges
        for (const Edge& e : tree) g.addEdge(e.u, e.v, e.w);
        int start = 0;                                   // start at the most connected student
        for (int i = 1; i < m; i++) if (total[i] > total[start]) start = i;
        vector<int> level = g.bfsLevels(start);          // BFS

        cout << "  Cluster #" << c + 1 << " (" << m << " students)\n";
        int levels = 0;
        for (int l : level) levels = max(levels, l + 1);
        for (int l = 0; l < levels; l++) {               // one row per BFS level
            cout << "    level " << l << ": ";
            bool firstName = true;
            for (int i = 0; i < m; i++) {
                if (level[i] != l) continue;
                cout << (firstName ? "" : ", ") << subs[members[i]].name;
                firstName = false;
            }
            cout << "\n";
        }
        cout << "    strongest links:\n";
        for (const Edge& e : tree)
            cout << "      " << subs[members[e.u]].name << " --- " << percentText(e.w) << " --- "
                 << subs[members[e.v]].name << "\n";
    }

    // ---- details of the top pairs: matching lines, code side by side, function matrix
    int detailCount = min(s.details, (int)topPairs.size());
    for (int i = 0; i < detailCount; i++) {
        const PairResult& p = topPairs[i];
        const Submission& A = subs[p.a];
        const Submission& B = subs[p.b];
        PairDetail d = buildPairDetail(p.a, p.b, subs, index);

        heading("PAIR " + to_string(i + 1) + ": " + A.name + " <-> " + B.name + " = " + percentText(p.score));

        if (!d.ranges.empty()) {
            int longest = 0;
            for (size_t r = 0; r < d.ranges.size(); r++)
                if (d.ranges[r].aEnd - d.ranges[r].aStart > d.ranges[longest].aEnd - d.ranges[longest].aStart)
                    longest = (int)r;
            const LineMatch& big = d.ranges[longest];
            cout << "  Longest matching part: lines " << big.aStart << "-" << big.aEnd << " <-> lines "
                 << big.bStart << "-" << big.bEnd << "\n\n";
            printSideBySide(A, B, big, 15);
        }
        if (!d.rowFuncs.empty() && !d.colFuncs.empty()) {
            cout << "\n  Per-function similarity (rows: " << A.name << ", columns: " << B.name << ")\n";
            printMatrix(A, B, d);
        }
    }

    // ---- statistics about the data structures themselves
    heading("BEHIND THE SCENES");
    cout << "  Fingerprints ignored as common (in more than " << commonLimit << " files): " << commonCount << "\n"
         << "  Starter-code fingerprints ignored: " << stopList.size() << "\n"
         << "  AVL tree height: " << byScore.treeHeight() << " for " << allPairs.size() << " pairs\n"
         << "  Double hashing: load factor " << setprecision(2) << pairCounter.loadFactor()
         << ", average probes " << pairCounter.averageProbes() << "\n";
    return 0;
}
