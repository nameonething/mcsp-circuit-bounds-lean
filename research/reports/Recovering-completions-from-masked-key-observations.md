# Recovering completions from masked-key observations

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/masked-keys/README.md)

## Contents

- [1. What an observation determines](#section-1)
- [2. The conflict graph of a fiber](#section-2)
- [3. The optimal list after parity observations](#section-3)
- [4. Recovering a cover without an inverse](#section-4)
- [5. A sharp inversion test](#section-5)
- [6. A worst-case list can reveal a SAT witness](#section-6)
- [7. Changing headers in the record reduction](#section-7)
- [8. A rank cost for transferring hardness](#section-8)
- [9. One spare output bit](#section-9)
- [10. Recovering hidden affine fibers locally](#section-10)
- [11. Why two flips suffice at one spare bit](#section-11)
- [12. When a fiber needs several tables](#section-12)
- [13. When the graph has a unique optimum](#section-13)
- [14. Equal-size fibers with prescribed answers](#section-14)
- [15. Filling the row and column quotas](#section-15)
- [16. Realizing a whole query transcript](#section-16)

<a id="section-1"></a>

## 1. What an observation determines

A masked graph table prescribes two bits in each four-entry square. The writer knows a key for every vertex. An observer sees some function of those keys. How many total Boolean tables must the observer list to ensure that one of them supplies every missing entry consistently?

For arbitrary parity observations, a shortest list can be computed deterministically in time proportional to its length, up to polynomial factors. For nonlinear observations, even when one table serves an entire fiber, finding that table can be as hard as inverting a specified permutation.

### 1.1 When an evaluator reveals a minimum cover

Suppose that a public encoder has $M$ possible outputs, at most $p$ completions serve each output, and the graph has minimum cover size $\tau$. With $L$ independent key positions, counting forces $Mp \ge 2^{L\tau}$. At equality, if $`L \gt \lfloor \log_{2} p\rfloor`$, a deterministic algorithm with access to the forward encoder alone finds a minimum vertex cover using $O(pv)$ evaluations on a $`v`$-vertex graph.

With one spare bit and one table per observation, a random key and its single and double flips recover a minimum cover with probability at least $1-2/L$. Even when all outputs are equally likely, a general deterministic algorithm would imply $\mathrm{P}=\mathrm{NP}$. Sections 9–16 give these proofs and deterministic algorithms for hidden affine fibers and for balanced observations with a unique optimum.

### 1.2 Scope of the reduction question

The extraction and inversion theorems separate two tasks. The first asks for a cover of a public graph. The second asks for a completion compatible with keys behind a particular published value. The permutation construction makes the published word uniform for every permutation. A deterministic reduction from SAT to ordinary scalar MCSP still requires a circuit-size gap between the two source cases. [Goldberg, Juvekar and Kabanets, §1](https://eccc.weizmann.ac.il/report/2026/091/download/).

<a id="section-2"></a>

## 2. The conflict graph of a fiber

Let $G$ have $v$ vertices. A key $K$ gives one bit to every vertex at each of $L$ positions, for $d=vL$ bits in total. At edge $uv$ and position $r$, write a for the pair of key bits. The partial table prescribes zero at a and one at the complementary address $a\oplus 11$. A candidate completion $T$ prints all four bits of each square. This is the construction in §3.2 of the supplied monograph.

For a four-bit square $t$ the permitted pairs are those $c$ with $t(c)=0$ and $t(c\oplus 11)=1$. Each antipodal pair contributes at most one possibility. The result is empty, a singleton, or two points sharing one coordinate. Collect the forced endpoint bits across all edges. If they agree, the compatible keys form exactly a coordinate subcube. At each position the pinned vertices form a cover.

Known values on a cover also suffice to print a table. On an edge use one of its covered endpoints and return its ciphertext bit XOR its key bit. This gives the prescribed zero and one for every key with the indicated values.

Join two keys when they differ at both endpoints of one edge in one position. For every nonempty observation fiber, the exact minimum list length is the chromatic number of this graph on the keys in that fiber.

A single table serves an independent set. In each square, the keys in that set use at most two patterns, with at least one common fixed coordinate. Conversely opposite patterns prescribe conflicting labels, so each compatible table serves only an independent set. Color each key by its first successful table, or print a table for each color class. [Witsenhausen on zero-error coding and graph coloring](https://ieeexplore.ieee.org/document/1055607/).

### 2.1 One underlying edge already realizes all finite graphs

For a desired graph $H$, represent each of its vertices by a key and each of its edges by a position. Put 00 at the first endpoint, 11 at the second, and 01 everywhere else. Add binary identifier positions using only 00 and 01. The keys are distinct and conflict exactly on $H$. Thus deciding whether three completions suffice is NP-complete even when the fiber is explicitly listed. [Garey, Johnson and Stockmeyer on graph 3-colorability](https://doi.org/10.1016/0304-3975%2876%2990059-1).

<a id="section-3"></a>

## 3. The optimal list after parity observations

Suppose the observation is $AK+b$ over the binary field. A row may mix key bits from all vertices and positions. Put $R=\mathrm{row}(A)$. For any choice $W$ of a cover in each position, write $E(W)$ for the span of the corresponding coordinate unit vectors, and set $\rho$ to the minimum of $\dim (R+E(W))-\dim R$ over all such choices.

Every nonempty fiber has a shortest list of exactly $2^{\rho}$ tables. For a uniform key in that fiber, a list of $p$ tables can succeed with probability at most $\min (1,p/2^{\rho})$, and this probability is attained.

The coordinate literals forced by a compatible table have incremental rank at least $\rho$. Given the observation, their probability is either zero or two to the negative incremental rank. Add this bound over the $p$ tables. Conversely, fix a minimizing family of covers. Its specified coordinates have exactly $2^{\rho}$ equally likely assignments on the fiber. Print the endpoint table for each selected assignment. These slices cover the corresponding fraction.

### 3.1 Search in time proportional to the optimum list length

Start with the public $`\mathrm{span}\,R`$. If its coordinate units already give a cover in every layer, stop. Otherwise take an uncovered edge in some layer. Branch on adding its first or its second endpoint unit. Each increases dimension by one, and a feasible extension must contain at least one of them. Try depth bounds from zero until the first success. The search visits $O(2^{\rho})$ nodes in total. Gaussian elimination then enumerates all the coordinate assignments and their full tables in $2^{\rho}$ times polynomial input size.

### 3.2 Recover a cover directly from the observed forms

A faster procedure adjoins both endpoint units whenever an edge is uncovered. At least one belongs to any fixed optimal cover family, and lies outside the previous span. Hence there are at most $\rho$ iterations. The final dimension is at most $\mathrm{rank} (A)+2\rho$. Its coordinate units cover every layer. Choosing the smallest layer gives a verified cover of size at most $\lfloor (\mathrm{rank} (A)+2\rho)/L\rfloor$, using only the public matrix and graph.

A public adaptive sequence of parity queries obeys the same decoding theorem on each feasible transcript. The queries along that transcript and their answers specify its affine fiber.

<a id="section-4"></a>

## 4. Recovering a cover without an inverse

Each compatible table admits at most $2^{d-L\tau}$ keys. If at most $p$ such tables cover each of at most $M$ observations, summing over all keys proves $Mp\ge 2^{L\tau}$. At equality, every table in a witnessing list attains the maximum volume. Every box lies wholly inside its fiber, the boxes are disjoint, and each pins a minimum cover at every position. Otherwise the sum would fall short of $2^{d}$.

Choose any key $K$. At position $r$ compute the set $`D_{r}(K)`$ of vertices whose individual flip changes the public observation. A flip of an unpinned bit stays in the same box, hence in the same fiber. Thus $`D_{r}(K)`$ is contained in that box’s minimum cover. For $p=1$ the fiber is the whole box, so a single such test at each vertex recovers its minimum cover.

For general $p$, search breadth first. At a node with key $K$ inspect its next unused position. If $`D_{r}(K)`$ covers the graph, return it. Otherwise choose an uncovered edge $uv$. Create two children by flipping $u$ alone and $v$ alone at that position.

Both children keep the original observation. They differ at both endpoints of $uv$, and every descendant keeps those differences because later flips use fresh positions. Consequently all keys at the same search depth are pairwise conflicting. If $`L\gt \lfloor \log_{2} p\rfloor`$ and no cover appeared, depth $`\lfloor \log_{2} p\rfloor +1`$ would contain more than $p$ mutually conflicting keys in one fiber. The search therefore returns a minimum cover in $O(pv)$ forward evaluations.

### 4.1 With slack, sensitivity is a separate sufficient condition

Suppose the total number of sensitive individual key bits is at most $B$ on every input. At each node inspect all fresh positions and choose one whose set $`D_{r}(K)`$ is smallest. The same conflict argument returns a cover by depth $`\lfloor \log_{2} p\rfloor`$. At that depth at least $`L-\lfloor \log_{2} p\rfloor`$ positions remain before the next choice. The cover size is at most $`\lfloor B/(L-\lfloor \log_{2} p\rfloor)\rfloor`$, using $O(pvL)$ evaluations. This also applies when every observation has a certificate on its input fixing at most $B$ bits.

One parity bit can be sensitive to every input coordinate. The affine rank theorem in Section 3 and the sensitivity theorem here therefore cover different encoders.

<a id="section-5"></a>

## 5. A sharp inversion test

Fix an efficiently evaluable permutation $f$ on $`q`$-bit words. The graph consists of one edge with endpoints A and $B$. Give it $q$ header positions and $q$ payload blocks of $R$ positions each. Write $L=q(1+R)$. Let $t$ be the $`q A`$-bits in the header. Publish $f(t)$. In block $i$ publish the A-bit at every position when $`t_{i}=0`$, and the $`B`$-bit when $`t_{i}=1`$.

The resulting $`L`$-bit word is uniform for uniform keys. Given $f(t)$ and the published payload, exactly $L$ independent bits are free: the $`B`$-header and the unselected payload bits. Thus a single completion works on the entire fiber. Someone who knows $t$ prints it by selecting A in the header and the indicated side in every block.

If a decoder given just the observation prints at most $p$ tables and succeeds on a uniform input key with probability $\varepsilon$, one can invert $f$ on a uniform challenge with probability at least $\varepsilon -p\cdot 2^{-\lceil R/2\rceil}$.

Given the challenge $y$, choose a uniform payload and run the decoder. In each candidate square read a forced side, choosing either if both are forced. A candidate with an impossible square can be dropped. Take the majority side in each payload block to form a suggested preimage $t'$. Forward evaluation tests $f(t')=y$.

Fix $y$, the public payload and the decoder’s random coins. If the suggested word is wrong, on at least $\lceil R/2\rceil$ positions of one block the forced side is free in the actual fiber. All of those distinct independent bits must take the values specified by this table. The bound follows by adding the probabilities over the list. Conversely an inverter gives a common completion whenever it returns a valid preimage.

Taking $R=q$, a polynomial list with inverse-polynomial success implies inversion with noticeable probability. The implication holds for every permutation family. A one-way permutation makes this particular decoding task hard on average. Evaluating the encoder on chosen keys still allows the graph-cover algorithm in Section 4. Knowledge of an original key also reveals its header $t$ directly.

<a id="section-6"></a>

## 6. A worst-case list can reveal a SAT witness

Use the same single edge, header and payload. For a supplied formula $\phi$ on $q$ variables, publish the $`B`$-header bits. In each payload block publish the side named by $`t_{i}`$ when $\phi (t)=1$, and publish the A side otherwise. The writer evaluates its input’s tag directly in polynomial time. Its output remains uniform on $L$ bits.

For every observation one default table serves all unsatisfying tags. There is also one table per satisfying assignment, selecting that assignment’s side in each block. The header always uses $B$. Hence at most two tables cover each entire fiber whenever $\phi$ has at most one satisfying assignment.

A uniform polynomial-time algorithm that prints a polynomial-sized list covering an entire given fiber whenever two tables suffice would imply $\mathrm{NP}=\mathrm{RP}$. This holds even for this single-edge encoder.

For a uniquely satisfiable $\phi$ run the proposed algorithm on the all-zero observation. Among the keys in that fiber, condition on the unique satisfying tag $t$. The unused payload bits are still independent. Unless one candidate majority-decodes to $t$, their total conditional coverage is at most $p\cdot 2^{-\lceil R/2\rceil}$. Take $R$ at least the formula input length. For a polynomial list and large inputs this is strictly below one, contradicting full coverage. Checking $\phi$ on every proposed tag identifies the witness and gives zero acceptance on unsatisfiable instances.

Randomized isolation maps a satisfiable input to a uniquely satisfiable one with inverse-polynomial probability, while preserving unsatisfiability. Repetition yields the claim, including when the decoder itself outputs a covering list with inverse-polynomial probability. [Valiant and Vazirani, 1986](https://ics.uci.edu/~vazirani/ValVaz.pdf).

On a uniquely satisfiable formula the default table alone works for almost every uniform tag. Full fiber coverage is essential for this SAT argument. Section 5 gives the separate average-case result.

### 6.1 Finite replay

The archived checker compares optimal lists against exact graph coloring on 358 affine fibers, realizes all 1,024 labeled five-vertex graphs, and checks 10,240 deterministic cover searches. Direct enumeration also checks 1,024 orientation probabilities and all 16 Boolean predicates on two-bit tags.

<a id="section-7"></a>

## 7. Changing headers in the record reduction

The monograph’s conditional record construction employs a certified $`N`$-bit raw key $f$ of bounded-time hardness rate $\delta$, an exponentially secure demi-bit of seed length $d$, and short witness-indistinguishable proofs. Take these three assumptions, called $H1, H3$ and $H4$ there. The independent hitting-word assumption $H2$ enters at a later step of the original construction.

Fix a NO graph. An auxiliary word $z$ selects a complete scalar record table $`F_{z}`$. Bad syntax, a nonedge or a rejected proof gives zero. For a nonimage $z$, a verified proof guarantees that all endpoints of the encoded edge decrypt to the same bit. At endpoint $j$ the value is a public ciphertext bit plus the binary inner product of $f$ and a public vector $`\ell_{j}`$. The XOR amplifier reads a fixed number $w$ of raw bits, so $`\ell_{j}`$ has at most $w$ nonzero coordinates.

In §2.1 the fixed-coin tester rejects every image and accepts each nonimage $y$ whose complete $`F_{y}`$ has an addresswise program shorter than $\lfloor \delta N/3\rfloor$ at the protected clock. Demi-bit security therefore bounds their number by $`K_{0}=\lfloor 2^{d+1-\alpha d}\rfloor`$. We use this property of the original proof to constrain simulations that can change both headers and proofs. [Hirahara and Ilango, underlying record method](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf).

An interpreter may change headers, select templates after earlier answers and make polynomially many calls. Across all its actual accepted calls, choose one decryption form per call. If those forms together have binary $`\mathrm{rank}\,r`$, at most $wr$ raw key coordinates suffice to reproduce every one of its answers.

Every accepted actual call must use a nonimage template. Choose a basis among its selected forms. Their combined support $U$ has at most $wr$ coordinates, and every selected form vanishes outside $U$. To simulate an accepted query, inspect its public header and choose any endpoint whose form lies entirely on $U$. One exists on the actual path. All such endpoints decrypt to the same bit. Return its ciphertext XOR the parity of the stored raw key bits. Rejected queries need no key bits. Induction on the calls gives the entire adaptive transcript.

The support $U$ may depend on the NO graph, the key and the actual interpreter. It is supplied as charged program data. There is no need to determine the actual adaptive paths in advance or to enumerate every proof address.

<a id="section-8"></a>

## 8. A rank cost for transferring hardness

Let $a$ be the bit length of the interpreter, including every template name, lookup description and graph parameter it needs. Put $q=\min (N,wr)$. Store $U$ by its rank among the subsets of size at most $q$, and store $f$ on $U$. If the simulation has $t$ wrong source rows, supply their addresses and flip those answers. For addresses of $m$ bits the exact description length is at most

```math
a + \log_{2}(\sum_{j\le q} \binom{N}{j}) + q + tm + O(\log N),
```

with the logarithmic count rounded up.

Subset unranking and raw-bit retrieval use fixed polynomial time. Fix the interpreter time exponent and the needed simulation clock before choosing the multiplier in $`d=C \log_{2} N`$, as permitted in §2.1. Scanning each compact proof and its $w$ coordinates per endpoint preserves this order of parameter choices.

Choose any $0\lt c\lt 1/2$ satisfying $`h_{2}(c)+c\lt \delta /3`$, where $`h_{2}`$ is binary entropy. If $a=o(N), t=o(N/\log N)$ and $r\le cN/w$, this program fits the tester’s cutoff. Hence at most $`K_{0}`$ nonimage words on a NO graph can admit any such simulation. The restriction allows arbitrary changes of header and polynomially many adaptive calls. The archive checks its simulation identity on 16,200 calls, including 4,326 for which a different endpoint supplies the answer.

### 8.1 What would suffice to remove the hitting word

A deterministic graph-polynomial writer would suffice under $H1, H3$ and $H4$ if it printed an ordinary table $U$ of cost at most $S'$ on YES and, on every NO graph, more than $`K_{0}`$ distinct nonimage slices each admitted an exact circuit using one call to $U$ and $b$ further gates, with $hS'+b\le 2hS$. Here $S$ is the original record budget and $h$ its chosen gap.

Indeed, if $U$ had cost at most $hS'$ on a NO graph, substituting its circuit once would make all those slices cost at most 2hS. The same density tester bounds them by $`K_{0}`$. This contradiction gives the NO direction at cutoff $S'$. For a writer built from nonimage record templates, the preceding theorem shows that covering so many slices requires a simulation that reaches linearly many independent raw decryption forms, or incurs one of the stated description or error costs.

Constructing a writer with those properties remains open. The bound identifies a necessary property of this approach and provides a quantitative test for proposed simulations.

<a id="section-9"></a>

## 9. One spare output bit

At exact information cost the forward encoder finds a minimum vertex cover by Section 4. Allow a single extra output bit and consider an algorithm that can choose arbitrary keys and obtain their observations. Its input includes the public graph and length parameters. Its only access to the encoder is by evaluation.

If a deterministic polynomial-time algorithm recovers a minimum cover for every such polynomial-time encoder with at most $L\tau +1$ output bits and one completion per fiber, then $\mathrm{P}=\mathrm{NP}$. The same holds for a $5/4$ approximation on the stated vertex-cover gap.

Given any graph with an edge, choose $L$ polynomially large, for example $(v+1)^{2}$. Simulate the algorithm for each proposed minimum size $t$ from 1 to $v$, using output width $Lt+1$. Give a previously queried key its old answer. On a fresh key, return the next unused integer starting at zero. Count the distinct queries in this run as $q$. Use the algorithm’s polynomial time bound.

For the run with $t=\tau$ there exists one fixed evaluator giving exactly these answers. Select a minimum cover $W$. The ordinary encoder would print the $L\tau$ bits of $W$. At each of the $q$ queried keys, print instead the identifier returned by the simulation. At all other keys take the ordinary binary output and add $q$. The ordinary fibers shrink within compatible boxes. Each reserved identifier occurs on just one key. The range thus has at most $2^{L\tau}+q$ values, fitting $L\tau +1$ bits at large sizes. Comparison with the polynomially many exceptional keys gives a polynomial-time evaluator with their descriptions and $W$ built in.

The promise holds on that run, hence its returned cover has the claimed quality. Keep the smallest verified cover across all $t$. The graph algorithm performing these simulations uses neither $W$ nor the exceptional evaluator. The same reasoning works with $O(\log (vL))$ random bits by enumerating every tape with one shared dictionary of answers. [Dinur and Safra on approximating vertex cover](https://annals.math.princeton.edu/2005/162-1/p08).

The exceptional singleton fibers are deliberately small. Sections 14–16 give a second construction in which every output occurs equally often. Both lower bounds concern a universal algorithm with access to the encoder by forward evaluation.

<a id="section-10"></a>

## 10. Recovering hidden affine fibers locally

The encoder itself can be nonlinear while every one of its fibers is an affine flat. It may use a different flat for every output. Suppose only forward evaluation is available. Fix a key $K$ in a fiber $K+V$ of codimension $h$, and let $\rho$ be the logarithm of its exact list number from Section 3.

If $h+\rho \le L\tau +s$, probing all changes to at most $s+1$ key bits suffices to recover a cover of size at most $\lfloor (h+\rho)/L\rfloor$. For constant $s$, polynomial list length and $`L\gt s`$ this is a deterministic polynomial-time minimum-cover algorithm on that fiber.

Choose covers $W$ realizing $\rho$. Inside $V$ let $`V_{0}`$ consist of vectors zero on $W$. Its dimension is $d-h-\rho$. In the coordinates outside $W$, this binary code therefore has at most $h+\rho -\vert W\vert \le s$ independent parity checks. The kernel of an $`s`$-row matrix has a basis of words of weight at most $s+1$. Choose independent pivot columns and express each nonpivot as a sum of them. Its single nonpivot coordinate distinguishes the resulting kernel basis word.

Compute $U$ as the span of every probed direction that keeps $E(K)$ unchanged. The fiber hypothesis gives $`V_{0}\subseteq U\subseteq V`$. Write $`t=\dim U-\dim V_{0}`$. The computable orthogonal space $U^{\perp}$ has $`\mathrm{rank}\,h+\rho -t`$. Adding the units in $W$ raises this rank by $t$, since the vectors in $U$ zero on $W$ are exactly $`V_{0}`$. The branching algorithm of Section 3 finds a covering extension of rank at most $h+\rho$ in $O(2^{\rho})$ polynomial-time steps. Its smallest covered layer gives the result.

If an encoder has at most $2^{b}$ output values and every fiber has list number at most $p$, a uniform key lies in a fiber of codimension exceeding $b+j$ with probability at most $2^{-j-1}$ for nonnegative integer $j$. This follows by adding the sizes of those small fibers. When $`b+\lfloor \log_{2} p\rfloor \le L\tau +s`$, use probe radius $s+j+1$ to obtain the bound with high probability even for unequal affine fibers. For balanced fibers the deterministic bound applies at every key.

The replay recovered exact covers in 1,728 searches using only the evaluators of hidden affine fibers. It also checked all pairwise constraints in 88 fibers from the exceptional-output construction in Section 9. The balanced lower bound in Section 16 allows nonlinear fibers.

<a id="section-11"></a>

## 11. Why two flips suffice at one spare bit

Suppose the encoder $E$ has at most $M$ outputs and one completion works for every key with a given output. Let $`s=\log_{2} M-L\tau`$ be its surplus. Draw a uniform key $K$. For a positive integer $t$, query $E$ on every key within Hamming distance $2t$ of $K$. Put a coordinate in $P$ if it takes the same value on every probed key with observation $E(K)$. Return the smallest layer of $P$ that covers the graph.

Every trial returns a verified cover. The chance that it is larger than a minimum cover is at most

```math
[s+t(2^{s}-1)^{1/t}]/L.
```

With one spare bit, $t=1$ gives failure probability at most $2/L$. The conclusion applies to arbitrary nonlinear encoders and unequal fiber sizes.

### 11.1 How many free coordinates can the probes miss?

Fix a fiber $S$ and one compatible box $B$. Let $W$ be its pinned coordinates. They form a cover on every layer. For $K$ in $S$, let $m(K)$ count the free coordinates of $B$ that never change at a point of $S$ within distance $2t$. For every choice $J$ of at most $t$ of these coordinates, charge the pair $(K,J)$ to the point obtained by flipping $J$ in $K$. It belongs to $B$.

All charges in this box reach distinct points. In a collision, the two centers lie at distance at most $2t$. They must therefore agree on every coordinate chosen at either center. They differ exactly on the symmetric difference of the two chosen sets. Hence the centers and chosen sets are identical.

Every box has size at most $2^{d-L\tau}$. Summing the distinct-point bound over all fibers gives $`E[\sum_{0\le j\le t} \binom{m}{j}]\le 2^{s}`$. For $m\ge 1$, the sum over $1\le j\le t$ is at least $(m/t)^{t}$. Use its $j=t$ term for $m\ge t$ and its $j=1$ term for $m\lt t$. Convexity yields $`E[m]\le t(2^{s}-1)^{1/t}`$.

On a uniform input, each observed fiber fits in a box of dimension $d-\vert W\vert$. Thus $`E\vert W\vert \le H(E(K))\le \log_{2} M`$. The observed $P$ consists of $W$ and the $m$ missed free coordinates. If all $L$ layers are larger than minimum, $\vert P\vert -L\tau \ge L$. Markov’s inequality proves the bound. More generally, $`s\le C \log_{2} L`$ and a fixed integer $`t\gt C`$ give polynomial time and success tending to one.

<a id="section-12"></a>

## 12. When a fiber needs several tables

Suppose each observation has a list of at most $p$ completions. Assign each key to its first successful table in some witnessing list for its observation. These hidden cells $S$ form a partition with at most $Mp$ parts. Each cell fits in its own compatible box $B$. The algorithm still sees only the public observation, and it tests every layer of its computed set $P$ directly against the graph.

Write $d=vL$ and $`s=\log_{2}(Mp)-L\tau`$. Assume $`s\le C \log_{2} L`$ and $d\le L^{b}$ for constants $C,b$, and $`p \log_{2} d=o(L)`$. Fix an integer $`t\gt C`$. Querying a radius-$`2t`$ ball about a uniform key recovers a minimum cover with probability tending to one.

The previous section’s argument on the hidden partition gives $`E[\vert W\vert -L\tau +m]\le s+t(2^{s}-1)^{1/t}=o(L)`$. A public fiber can have points from another cell nearby. These may cause the algorithm to omit a coordinate pinned in its own cell. We count the layers on which that can happen.

### 12.1 Counting boxes that disagree near the sampled key

Write $R=2t$ and $`V(d,R)=\sum_{0\le j\le R} \binom{d}{j}`$. For two boxes $B$ and $B'$ for the same observation put $a=\vert W(B)$ minus $W(B')\vert$. A point of $B$ within distance $R$ of $B'$ violates at most $R$ prescribed bits of $B'$. Once the violations have been chosen, every bit on the union of the two pinned sets is fixed. The number of such points is at most $V(d,R)\cdot 2^{d-L\tau -a}$.

There are at most $Mp^{2}$ ordered pairs. The probability of encountering a pair with $a\ge u$ is at most $p\cdot 2^{s-u}V(d,R)$. Choose $`u=\lceil s+\log_{2} p+\log_{2} V(d,R)+2 \log_{2} L+1\rceil`$. Outside an event of probability at most $L^{-2}$, a nearby box omits fewer than $u$ pins of the original box. At most $R$ shared pins have opposing values. All nearby boxes together can therefore erase at most $p(u+R)=o(L)$ true pins.

A layer can fail to reveal its minimum cover if its true cover is larger than minimum, a free coordinate never changes in its hidden cell, or a true pin appears to vary. With probability tending to one, these three causes affect fewer than $L$ layers in total. At least one layer of the observed $P$ then equals its true minimum cover. Retaining the smallest verified cover finds it.

A uniform polynomial-time writer that supplies such an evaluator on every graph has a complexity consequence. At one table and one spare bit, take polynomially many positions $L\ge 4$. On input $(G,k)$, accept only a verified cover of size at most $k$. A YES instance is accepted with probability at least $1/2$, and a NO instance is always rejected. Such a writer would give $\mathrm{NP}=\mathrm{RP}$.

The archived checker exhausts 1,140 cell-and-radius cases, 13,122 ordered two-box bounds, and 5,120 forward trials on complete small key spaces. The trials exercise both single-table and multiple-table fibers.

<a id="section-13"></a>

## 13. When the graph has a unique optimum

Suppose the graph has a unique minimum vertex cover $C$, there is one completion per observation, and every nonempty fiber has the same size. The encoder uses at most $L\tau +1$ bits. Balanced fibers must have a power-of-two size dividing $2^{d}$. At the minimum information rate Section 4 applies. Otherwise each has exactly $2^{d-L\tau -1}$ keys.

For $L\ge 2$, a deterministic algorithm recovers $C$ at any starting key in $O(d^{2})$ forward queries. It uses the observations on single and double flips and compares values from distinct fibers.

Choose a key $x$ and its $d$ neighbors obtained by flipping one coordinate. At each of these $d+1$ points compute the full single-flip boundary, the coordinates where a flip changes the observation. Also construct a set $P$ by taking coordinate $i$ whenever the observation on the ith neighbor occurs exactly once among the $d+1$ observations. Test every layer of $P$ and of every boundary against the graph, and keep the smallest verified cover.

### 13.1 The two possible fiber sizes relative to a compatible box

Choose one witnessing completion per encountered fiber. Its compatible box must pin at least $L\tau$ coordinates and have room for its entire fiber. Thus it pins either $L\tau$ or $L\tau +1$ coordinates. In the latter case the fiber fills the whole box. Its single-flip boundary is precisely its pinned set, with at most one layer larger than minimum. If any of the $d+1$ sampled points has this kind of box, the algorithm has found $C$.

Otherwise every encountered box has minimum pins in every layer. Uniqueness forces these pins to be the same set $C$ in all layers. Flipping a coordinate from $C$ gives a projection on these pins different from that of every other sampled point, so its observation occurs just once. Every remaining flip has the same projection as $x$. Their fibers each occupy half of that same box. There can be only two such labels, including the label of $x$.

At most one free flip can carry a label occurring just once. Thus $P$ consists of $L$ copies of $C$ with at most one extra coordinate. For $L\ge 2$, some layer equals $C$. The replay checked this at 684 starting keys for nonlinear balanced encoders, including encoders that use a larger cover in one layer on selected inputs.

The next three sections show what changes when the graph can have several minimum covers. A single disjoint edge supplies enough freedom to realize a deterministic algorithm’s entire transcript with balanced outputs.

<a id="section-14"></a>

## 14. Equal-size fibers with prescribed answers

To give an arbitrary sequence of forward queries distinct answers, Section 9 used tiny exceptional fibers. Here every output must occur equally often. Append a disjoint edge $AB$ to the graph. On $m$ selected positions of this edge the two endpoint bit strings form a grid point $(a,b)$ in $`[N]^{2}`$, with $N=2^{m}$. A row fixes A everywhere, a column fixes $B$ everywhere, and a mixed box chooses a side separately at each position. Every such box admits one common completion.

For $q$ prescribed grid points, choose $N$ polynomial in $q$. There are $2N$ labeled boxes including a distinct compatible label for each prescription. For any subset of prescriptions with distinct points, partition the grid among those same labels, respecting that subset and giving exactly $N/2$ points to every label.

### 14.1 Constructing mixed boxes with room for a whole fiber

There may be $u\le q$ prescriptions in a given group. Set $`B=\lceil \log_{2}(2q+2)\rceil, k=16B, m=2k`$. Choose $u$ binary words of length $k$ at mutual Hamming distance at least $k/4$. Greedily deleting balls of radius $k/4-1$ gives a code of size at least $`2^{(1-h_{2}(1/4))k}\gt q`$, where $`h_{2}`$ is binary entropy.

Pair the $m$ positions. For each codeword select one position per pair according to its bit. This gives sets $`S_{i}`$ of size $m/2$ with $`\vert S_{i}\triangle S_{j}\vert \ge k/2`$. A mixed box through prescribed point $`(a_{i},b_{i})`$ fixes its A-bits on $`S_{i}`$ and its $`B`$-bits elsewhere. Its size is $N$. It meets a single row or column in at most $\sqrt{N}$ points. Two mixed boxes meet in at most $N\cdot 2^{-k/2}$ points because both sides are fixed wherever the two orientations differ.

Begin with all $N$ row labels and $N$ column labels. Remove $u$ row labels outside the prescribed rows and replace them with the $u$ mixed boxes. Each mixed box has more than $N/2$ points outside the removed rows and outside every other mixed box. The count lost is at most $u\sqrt{N}+uN\cdot 2^{-k/2}$.

Give each mixed label its prescribed point if required in this context. Fill its quota of $N/2$ from the remaining private points. Different labels receive disjoint sets because the required points are distinct and the private points belong to just one mixed box. The same boxes can be used in every context, even when different labels need the same grid point in different contexts.

<a id="section-15"></a>

## 15. Filling the row and column quotas

The mixed labels have taken $uN/2$ cells, all in the active $N-u$ rows. Their occupied cells meet any row or column at most $\Delta =u\sqrt{N}$ times. Give every cell of the $u$ removed rows to its column. We now assign each unclaimed active cell to either its row label or its column label.

Select $N/2$ unclaimed cells in each active row for its row label. Column $j$ must have exactly $`c_{j}=N/2-D_{j}`$ such selections, where $`D_{j}`$ is the number already occupied by mixed labels in that column. Every other cell goes to its column label. Both row and column labels then contain exactly $N/2$ points.

The total row demand and the sum of the column quotas both equal $(N-u)N/2$. An integral bipartite flow exists if every set of $z$ active rows satisfies $`\sum_{j} \min (c_{j},\deg_{z}(j))\ge zN/2`$. Here $`\deg_{z}(j)`$ is the number of unclaimed cells in column $j$ on those $z$ rows. This is the cut condition for a network with unit capacity on each cell.

### 15.1 All three possible sizes of a row set

If $z\ge N/2$, then $`\deg_{z}(j)\ge z-D_{j}\ge c_{j}`$. The sum is the full demand $(N-u)N/2$, enough for these rows.

If $u\le z\le N/2$, every term is at least $`z-D_{j}`$. The sum is at least Nz$`-uN/2`$, which is at least $zN/2$ by $z\ge u$.

If $z\lt u$, every $`c_{j}\ge N/2-\Delta \ge u`$. The sum counts all available cells on the chosen rows. Each active row has at least $N-\Delta \ge N/2$ such cells.

The cut conditions give an integral assignment. A finite flow algorithm also constructs it in time polynomial in $N$. The box labels and their fixed coordinates depend only on the list of points, while the allocation of cells inside those boxes can vary with a context.

The archived program built 58 balanced partitions of a $`64`$-by-64 grid, checked all 237,568 cell assignments and 82 required labels, and confirmed that each of the 128 labels receives 32 cells. The tests include the same grid point prescribed several different labels in separate contexts.

<a id="section-16"></a>

## 16. Realizing a whole query transcript

Given a graph $G$ on $v$ vertices with minimum cover size $\tau$, form its disjoint union with edge $AB$. Its new minimum size is $\tau +1$. Take $L=(v+2)^{2}$ and simulate the proposed deterministic polynomial-time algorithm as in Section 9. Return a fresh identifier on each new queried key. Try each possible minimum size to supply the output width. In the run with the true guess, $q$ distinct queries require $m=O(\log (q+2))$ grid positions, which fit in $L$ for all sufficiently large inputs.

Even for equally frequent outputs, one completion per output and exactly one spare bit, a universal deterministic polynomial-time minimum-cover algorithm using only forward queries would imply $\mathrm{P}=\mathrm{NP}$. An algorithm using a uniform random key still succeeds with probability at least $1-2/L$.

Fix a minimum cover of $G$. A header $h$ consists of all $L$ bits of each chosen vertex and the A-bits at the $L-m$ ordinary positions of the new edge. Its remaining $2m$ bits are the grid point. The other key bits form a context. For each queried header, designate a different mixed label for each distinct queried key with that header. Within one context, distinct full keys give distinct grid points. Section 15 therefore supplies a balanced partition meeting every prescription in that context.

For other contexts with the same header, use a partition with no prescribed labels. For unqueried headers simply publish the grid row and the first $`B`$-bit. Every (header,label) has the same number of preimages because it receives $N/2$ cells in each context. One completion works for each pair using the fixed cover of $G$, side A on the ordinary positions, and the fixed box orientation on the grid positions.

The output uses $L\tau +L-m+(m+1)=L(\tau +1)+1$ bits. The queried keys have distinct outputs. A permutation supported on at most $2q$ output names makes those outputs agree with the simulated answers. The evaluator stores its chosen cover and polynomially many headers, contexts and grid tables. Their total size is polynomial because $N$ is polynomial in $q$.

On the true guess the algorithm returns a minimum cover of the augmented graph. Restrict it to $G$ and take the smallest verified cover across all guesses. This decides Vertex Cover. The simulation never constructs the hidden evaluator. As in Section 9, the oracle algorithm’s running time is polynomial in its public graph and key parameters. Its access to the graph-specific encoder is by forward evaluation only.
