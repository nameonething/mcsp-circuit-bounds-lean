# An explicit obstruction to fixed training lists for nonlinear incidence encoders

Fix positive constants $`C,a,\eta`$, with $`0\lt \eta\lt 1`$, and an integer $`r\ge1`$. For each sufficiently large $`N`$, consider **any** list $`\mathcal T=(T_1,\ldots,T_K)`$ of at most $`N^C`$ subsets of an $`N`$-vertex graph, each of size at most $`m\le(\log N)^a`$. The list may depend on the entire graph and on the evaluator's answers on every input of Hamming weight at most $`r`$. The answers on this ball will be the distinct public indices of its subsets. The graph, low-weight labels and list can all be supplied explicitly.

For an address evaluator $`E`$, the one-sided predictor for training set $`T`$ sets $`h_T(v)=0`$ if $`v\in T`$. For other $`v`$ it gives one precisely when the following two sets are disjoint:
```math
\{E(X):X\subseteq T\},\qquad \{E(Y\cup\{v\}):Y\subseteq T\}.
```
If $`T`$ consists of genuinely ignored coordinates of a fitting decoder, a positive singleton always receives one.

**Theorem.** There is a deterministically constructible, polynomial-time evaluator using at most $`\sum_{i=0}^r\binom Ni+N+2`$ addresses with the following properties. Fix any nonempty vertex cover $`P`$ of the graph, and put $`J=V\setminus P`$. A decoder gives exactly $`F(X)=\mathbf 1\{X\cap P\ne\varnothing\}`$, so the essential support is $`P`$. For every $`i`$ and every $`T\subseteq T_i\cap J`$,
```math
|\{j\in J:h_T(j)=0\}|\le N^{\eta+o(1)} .
```
The $`o(1)`$ depends only on the fixed constants. The construction takes polynomial time in $`N`$ for those constants. In particular every polynomial static list can fail on almost every ignored coordinate at every honest training guess, even when it contains a polylogarithmic number of examples per list entry and the evaluator has $`O(N)`$ addresses ($`r=1`$).

### Containers for the training sets

Take $`q=N^{-\eta}`$, $`b=\lceil C/\eta\rceil`$, and $`L=\sum_{s=0}^b\binom ms`$. We can use rational $`\eta`$, or any slightly smaller rational in the construction when $`\eta`$ is given as a real upper exponent. A fixed rational power comparison is exact by taking integer powers. A vacant dictionary or only empty rows is settled by adding a single empty row.

For $`f`$ contained in at least one list entry, let $`\mathcal T(f)`$ be the multiset of all entries containing $`f`$. Let $`B_f`$ consist of vertices appearing in at least a $`q`$ fraction of these entries. Since each entry has size at most $`m`$, $`|B_f|\le m/q`$.

For an input $`X`$ contained in a list entry, start $`f=\varnothing`$. If $`X\subseteq B_f`$, stop. Otherwise add the least vertex of $`X\setminus B_f`$ to $`f`$ and repeat. Each addition reduces $`|\mathcal T(f)|`$ by a factor strictly less than $`q`$. At least one entry continues to contain $`f`$, so there are at most $`b`$ additions. The resulting fingerprint satisfies $`f\subseteq X\subseteq B_f`$. For a fixed row $`T_i`$ put
```math
W_i=T_i\ \cup \bigcup_{\substack{f\subseteq T_i\\ |f|\le b}}B_f.
```
It has size at most $`m+LmN^\eta`$. Every feasible fingerprint of $`X\subseteq T_i`$ belongs to a family of at most $`L`$ possibilities. For $`j\notin W_i`$ and $`Y\subseteq T_i`$, if $`Y\cup\{j\}`$ is contained in some list entry, its fingerprint must contain $`j`$. A fingerprint contained in $`T_i`$ would put $`j`$ inside its container, contrary to the definition of $`W_i`$.

### Hashes into $`N`$ colors

Choose a function of fingerprints with values in $`\{0,\ldots,N-1\}`$. We bound the vertices whose extended fingerprints could receive an old color. The old keys are all subsets of $`T_i`$ of size at most $`b`$. For any $`j\notin W_i`$, the possible extended keys lie among $`\{j\}\cup f`$ with $`f\subseteq T_i`$ and $`|f|\lt b`$, at most $`L`$ choices. These possible keys are disjoint across outside vertices and are disjoint from the old keys. Call $`j`$ spoiled if a possible extended key and an old key have equal hashes.

For an integer $`t\gt (C+1)/\eta`$, use a $`2t`$-wise independent polynomial hash over a prime field, followed by reduction modulo $`N`$. Encode all at-most-$`b`$ subsets injectively as integers less than $`(N+1)^b+1`$, for example by padding the increasing list of elements from $`[N]`$ by zeros and reading its $`b`$ base-$`(N+1)`$ digits. Pick a prime larger than this key universe and $`N`$, found by deterministic search up to twice the larger bound. Use a degree-less-than-$`2t`$ random polynomial over the field. Each residue modulo $`N`$ has probability at most $`2/N`$, and images of any $`2t`$ distinct keys are independent.

For $`t`$ specified outside vertices, union bound over at most $`L^{2t}`$ choices of matching old and extended keys. Condition on the values of the distinct old keys. The $`t`$ extended keys are different from each other and from all old keys. Thus the probability that all specified vertices are spoiled is at most $`L^{2t}(2/N)^t`$. If $`Z_i`$ is their total number, this gives
```math
\mathbb E\binom{Z_i}{t}\le\frac{(2L^2)^t}{t!}.
```
For $`u=\lceil N^\eta\rceil\ge2t`$, the probability $`Z_i\ge u`$ is at most $`(4L^2/u)^t`$. As $`L=(\log N)^{O(1)}`$, the union of these failures over $`K\le N^C`$ rows has probability less than one for all sufficiently large $`N`$. One can enumerate the polynomially many seeds, enumerate the old and extended key lists directly, and keep a seed passing every row. All exponents here may depend on $`C,a,\eta`$. The seed test enumerates fingerprints, so it works even when the full training subcubes would be too large to enumerate.

### The evaluator

Use disjoint ranges for four kinds of output:

1. On $`|X|\le r`$, return the unique public index of $`X`$.
2. On larger inputs meeting $`P`$, return a shared positive address.
3. On larger inputs disjoint from $`P`$ and contained in a list entry, return the chosen hash of the fingerprint of $`X`$.
4. Return a shared default address in the remaining case.

The decoder marks the positive address and precisely those public low-weight indices meeting $`P`$. This realizes the claimed $`F`$. Given $`T\subseteq T_i\cap J`$, every old address on a small input has its own index. Each larger old input is covered by $`T_i`$ and uses an old fingerprint. For $`j\notin W_i`$ and unspoiled, every new address on a small input differs from all old indices. On larger inputs it either uses the default address or a fingerprint with no old color. Therefore $`h_T(j)=1`$ for every such $`j\in J`$. The number of exceptions is at most $`m+LmN^\eta+u=N^{\eta+o(1)}`$.

### An actual failure of two public repair rules

Take an odd cycle with $`N\equiv3\pmod 6`$, let $`J`$ be a maximum independent set, and set $`P=V\setminus J`$. Then $`|P|=(N+1)/2`$. For every subset $`T`$ of every listed training set, including guesses containing essential coordinates, consider the predicted positives $`C_T=\{v:h_T(v)=1\}`$.

* If $`T\subseteq J`$, all of $`P`$ and all but $`N^{\eta+o(1)}`$ of $`J`$ are already marked.
* If $`|T|\le r`$, all vertices outside $`T`$ are marked since every old address has its unique public low-weight index.
* If $`T\cap P\ne\varnothing`$ and $`|T|\ge r+1`$, the old side contains the shared positive address. For each $`v\notin T`$ the new side also contains it, by taking $`v`$ together with $`r`$ vertices of $`T`$, including a positive vertex. Thus there are no marks.

In the first two cases any cover completion containing the marks has size $`N-N^{\eta+o(1)}`$ or greater. In the third case, adding both endpoints of every uncovered edge returns $`V`$. The degree-free repair based on alternating reachability from unmatched left vertices of the bipartite double also returns $`V`$: the directed cyclic shift gives a perfect matching, so it has no starting vertex. If a least-index greedy maximal independent set is included as an additional candidate, put the vertices whose cyclic positions are zero modulo three first in the order. The greedy set has exactly $`N/3`$ elements. Its complement therefore still exceeds the promised size by $`(N-3)/6`$.

The graph itself admits efficient exact optimization. The obstruction concerns the displayed predictor with a prescribed list and the named repairs. Sampling that adapts to higher-weight evaluator values, different prediction rules and graph algorithms are outside this lower bound.

### Finite replay

Run **python -B check_static_obstruction.py**. It builds actual overlapping dictionaries whose rows cover every vertex, constructs the containers and degree-seven polynomial hash, and evaluates the two face images directly. On a 99-cycle it checks all 1,424 training guesses for each of two public Hamming-ball radii. On a 1,539-cycle the 378 maximal honest trainings correctly identify at most 9 of 769 ignored vertices; by the monotonicity of the face test the same upper bound holds on every smaller honest training in those rows. The script also checks 5,120 adaptive transcript extensions for the separate oracle lemma. The finite hashes use consecutive integer indices for the realized fingerprints and a fixed reproducible seed. The asymptotic theorem supplies the deterministic successful-seed search for arbitrary $`N`$.
