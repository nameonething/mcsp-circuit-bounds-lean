[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-09-section-9"></a>

#### 9. One spare output bit

At exact information cost the forward encoder finds a minimum vertex cover by Section 4. Allow a single extra output bit and consider an algorithm that can choose arbitrary keys and obtain their observations. Its input includes the public graph and length parameters. Its only access to the encoder is by evaluation.

If a deterministic polynomial-time algorithm recovers a minimum cover for every such polynomial-time encoder with at most $L\tau +1$ output bits and one completion per fiber, then $\mathrm{P}=\mathrm{NP}$. The same holds for a $5/4$ approximation on the stated vertex-cover gap.

Given any graph with an edge, choose $L$ polynomially large, for example $(v+1)^{2}$. Simulate the algorithm for each proposed minimum size $t$ from 1 to $v$, using output width $Lt+1$. Give a previously queried key its old answer. On a fresh key, return the next unused integer starting at zero. Count the distinct queries in this run as $q$. Use the algorithm’s polynomial time bound.

For the run with $t=\tau$ there exists one fixed evaluator giving exactly these answers. Select a minimum cover $W$. The ordinary encoder would print the $L\tau$ bits of $W$. At each of the $q$ queried keys, print instead the identifier returned by the simulation. At all other keys take the ordinary binary output and add $q$. The ordinary fibers shrink within compatible boxes. Each reserved identifier occurs on just one key. The range thus has at most $2^{L\tau}+q$ values, fitting $L\tau +1$ bits at large sizes. Comparison with the polynomially many exceptional keys gives a polynomial-time evaluator with their descriptions and $W$ built in.

The promise holds on that run, hence its returned cover has the claimed quality. Keep the smallest verified cover across all $t$. The graph algorithm performing these simulations uses neither $W$ nor the exceptional evaluator. The same reasoning works with $O(\log (vL))$ random bits by enumerating every tape with one shared dictionary of answers. [Dinur and Safra on approximating vertex cover](https://annals.math.princeton.edu/2005/162-1/p08).

The exceptional singleton fibers are deliberately small. Sections 14–16 give a second construction in which every output occurs equally often. Both lower bounds concern a universal algorithm with access to the encoder by forward evaluation.

<a id="supplement-09-section-10"></a>

#### 10. Recovering hidden affine fibers locally

The encoder itself can be nonlinear while every one of its fibers is an affine flat. It may use a different flat for every output. Suppose only forward evaluation is available. Fix a key $K$ in a fiber $K+V$ of codimension $h$, and let $\rho$ be the logarithm of its exact list number from Section 3.

If $h+\rho \le L\tau +s$, probing all changes to at most $s+1$ key bits suffices to recover a cover of size at most $\lfloor (h+\rho)/L\rfloor$. For constant $s$, polynomial list length and $`L\gt s`$ this is a deterministic polynomial-time minimum-cover algorithm on that fiber.

Choose covers $W$ realizing $\rho$. Inside $V$ let $`V_{0}`$ consist of vectors zero on $W$. Its dimension is $d-h-\rho$. In the coordinates outside $W$, this binary code therefore has at most $h+\rho -\vert W\vert \le s$ independent parity checks. The kernel of an $`s`$-row matrix has a basis of words of weight at most $s+1$. Choose independent pivot columns and express each nonpivot as a sum of them. Its single nonpivot coordinate distinguishes the resulting kernel basis word.

Compute $U$ as the span of every probed direction that keeps $E(K)$ unchanged. The fiber hypothesis gives $`V_{0}\subseteq U\subseteq V`$. Write $`t=\dim U-\dim V_{0}`$. The computable orthogonal space $U^{\perp}$ has $`\mathrm{rank}\,h+\rho -t`$. Adding the units in $W$ raises this rank by $t$, since the vectors in $U$ zero on $W$ are exactly $`V_{0}`$. The branching algorithm of Section 3 finds a covering extension of rank at most $h+\rho$ in $O(2^{\rho})$ polynomial-time steps. Its smallest covered layer gives the result.

If an encoder has at most $2^{b}$ output values and every fiber has list number at most $p$, a uniform key lies in a fiber of codimension exceeding $b+j$ with probability at most $2^{-j-1}$ for nonnegative integer $j$. This follows by adding the sizes of those small fibers. When $`b+\lfloor \log_{2} p\rfloor \le L\tau +s`$, use probe radius $s+j+1$ to obtain the bound with high probability even for unequal affine fibers. For balanced fibers the deterministic bound applies at every key.

The replay recovered exact covers in 1,728 searches using only the evaluators of hidden affine fibers. It also checked all pairwise constraints in 88 fibers from the exceptional-output construction in Section 9. The balanced lower bound in Section 16 allows nonlinear fibers.

<a id="supplement-09-section-11"></a>

#### 11. Why two flips suffice at one spare bit

Suppose the encoder $E$ has at most $M$ outputs and one completion works for every key with a given output. Let $`s=\log_{2} M-L\tau`$ be its surplus. Draw a uniform key $K$. For a positive integer $t$, query $E$ on every key within Hamming distance $2t$ of $K$. Put a coordinate in $P$ if it takes the same value on every probed key with observation $E(K)$. Return the smallest layer of $P$ that covers the graph.

Every trial returns a verified cover. The chance that it is larger than a minimum cover is at most

```math
[s+t(2^{s}-1)^{1/t}]/L.
```

With one spare bit, $t=1$ gives failure probability at most $2/L$. The conclusion applies to arbitrary nonlinear encoders and unequal fiber sizes.

##### 11.1 How many free coordinates can the probes miss?

Fix a fiber $S$ and one compatible box $B$. Let $W$ be its pinned coordinates. They form a cover on every layer. For $K$ in $S$, let $m(K)$ count the free coordinates of $B$ that never change at a point of $S$ within distance $2t$. For every choice $J$ of at most $t$ of these coordinates, charge the pair $(K,J)$ to the point obtained by flipping $J$ in $K$. It belongs to $B$.

All charges in this box reach distinct points. In a collision, the two centers lie at distance at most $2t$. They must therefore agree on every coordinate chosen at either center. They differ exactly on the symmetric difference of the two chosen sets. Hence the centers and chosen sets are identical.

Every box has size at most $2^{d-L\tau}$. Summing the distinct-point bound over all fibers gives $`E[\sum_{0\le j\le t} \binom{m}{j}]\le 2^{s}`$. For $m\ge 1$, the sum over $1\le j\le t$ is at least $(m/t)^{t}$. Use its $j=t$ term for $m\ge t$ and its $j=1$ term for $m\lt t$. Convexity yields $`E[m]\le t(2^{s}-1)^{1/t}`$.

On a uniform input, each observed fiber fits in a box of dimension $d-\vert W\vert$. Thus $`E\vert W\vert \le H(E(K))\le \log_{2} M`$. The observed $P$ consists of $W$ and the $m$ missed free coordinates. If all $L$ layers are larger than minimum, $\vert P\vert -L\tau \ge L$. Markov’s inequality proves the bound. More generally, $`s\le C \log_{2} L`$ and a fixed integer $`t\gt C`$ give polynomial time and success tending to one.

<a id="supplement-09-section-12"></a>

#### 12. When a fiber needs several tables

Suppose each observation has a list of at most $p$ completions. Assign each key to its first successful table in some witnessing list for its observation. These hidden cells $S$ form a partition with at most $Mp$ parts. Each cell fits in its own compatible box $B$. The algorithm still sees only the public observation, and it tests every layer of its computed set $P$ directly against the graph.

Write $d=vL$ and $`s=\log_{2}(Mp)-L\tau`$. Assume $`s\le C \log_{2} L`$ and $d\le L^{b}$ for constants $C,b$, and $`p \log_{2} d=o(L)`$. Fix an integer $`t\gt C`$. Querying a radius-$`2t`$ ball about a uniform key recovers a minimum cover with probability tending to one.

The previous section’s argument on the hidden partition gives $`E[\vert W\vert -L\tau +m]\le s+t(2^{s}-1)^{1/t}=o(L)`$. A public fiber can have points from another cell nearby. These may cause the algorithm to omit a coordinate pinned in its own cell. We count the layers on which that can happen.

##### 12.1 Counting boxes that disagree near the sampled key

Write $R=2t$ and $`V(d,R)=\sum_{0\le j\le R} \binom{d}{j}`$. For two boxes $B$ and $B'$ for the same observation put $a=\vert W(B)$ minus $W(B')\vert$. A point of $B$ within distance $R$ of $B'$ violates at most $R$ prescribed bits of $B'$. Once the violations have been chosen, every bit on the union of the two pinned sets is fixed. The number of such points is at most $V(d,R)\cdot 2^{d-L\tau -a}$.

There are at most $Mp^{2}$ ordered pairs. The probability of encountering a pair with $a\ge u$ is at most $p\cdot 2^{s-u}V(d,R)$. Choose $`u=\lceil s+\log_{2} p+\log_{2} V(d,R)+2 \log_{2} L+1\rceil`$. Outside an event of probability at most $L^{-2}$, a nearby box omits fewer than $u$ pins of the original box. At most $R$ shared pins have opposing values. All nearby boxes together can therefore erase at most $p(u+R)=o(L)$ true pins.

A layer can fail to reveal its minimum cover if its true cover is larger than minimum, a free coordinate never changes in its hidden cell, or a true pin appears to vary. With probability tending to one, these three causes affect fewer than $L$ layers in total. At least one layer of the observed $P$ then equals its true minimum cover. Retaining the smallest verified cover finds it.

A uniform polynomial-time writer that supplies such an evaluator on every graph has a complexity consequence. At one table and one spare bit, take polynomially many positions $L\ge 4$. On input $(G,k)$, accept only a verified cover of size at most $k$. A YES instance is accepted with probability at least $1/2$, and a NO instance is always rejected. Such a writer would give $\mathrm{NP}=\mathrm{RP}$.

The archived checker exhausts 1,140 cell-and-radius cases, 13,122 ordered two-box bounds, and 5,120 forward trials on complete small key spaces. The trials exercise both single-table and multiple-table fibers.

<a id="supplement-09-section-13"></a>

#### 13. When the graph has a unique optimum

Suppose the graph has a unique minimum vertex cover $C$, there is one completion per observation, and every nonempty fiber has the same size. The encoder uses at most $L\tau +1$ bits. Balanced fibers must have a power-of-two size dividing $2^{d}$. At the minimum information rate Section 4 applies. Otherwise each has exactly $2^{d-L\tau -1}$ keys.

For $L\ge 2$, a deterministic algorithm recovers $C$ at any starting key in $O(d^{2})$ forward queries. It uses the observations on single and double flips and compares values from distinct fibers.

Choose a key $x$ and its $d$ neighbors obtained by flipping one coordinate. At each of these $d+1$ points compute the full single-flip boundary, the coordinates where a flip changes the observation. Also construct a set $P$ by taking coordinate $i$ whenever the observation on the ith neighbor occurs exactly once among the $d+1$ observations. Test every layer of $P$ and of every boundary against the graph, and keep the smallest verified cover.

##### 13.1 The two possible fiber sizes relative to a compatible box

Choose one witnessing completion per encountered fiber. Its compatible box must pin at least $L\tau$ coordinates and have room for its entire fiber. Thus it pins either $L\tau$ or $L\tau +1$ coordinates. In the latter case the fiber fills the whole box. Its single-flip boundary is precisely its pinned set, with at most one layer larger than minimum. If any of the $d+1$ sampled points has this kind of box, the algorithm has found $C$.

Otherwise every encountered box has minimum pins in every layer. Uniqueness forces these pins to be the same set $C$ in all layers. Flipping a coordinate from $C$ gives a projection on these pins different from that of every other sampled point, so its observation occurs just once. Every remaining flip has the same projection as $x$. Their fibers each occupy half of that same box. There can be only two such labels, including the label of $x$.

At most one free flip can carry a label occurring just once. Thus $P$ consists of $L$ copies of $C$ with at most one extra coordinate. For $L\ge 2$, some layer equals $C$. The replay checked this at 684 starting keys for nonlinear balanced encoders, including encoders that use a larger cover in one layer on selected inputs.

The next three sections show what changes when the graph can have several minimum covers. A single disjoint edge supplies enough freedom to realize a deterministic algorithm’s entire transcript with balanced outputs.

<a id="supplement-09-section-14"></a>

#### 14. Equal-size fibers with prescribed answers

To give an arbitrary sequence of forward queries distinct answers, Section 9 used tiny exceptional fibers. Here every output must occur equally often. Append a disjoint edge $AB$ to the graph. On $m$ selected positions of this edge the two endpoint bit strings form a grid point $(a,b)$ in $`[N]^{2}`$, with $N=2^{m}$. A row fixes A everywhere, a column fixes $B$ everywhere, and a mixed box chooses a side separately at each position. Every such box admits one common completion.

For $q$ prescribed grid points, choose $N$ polynomial in $q$. There are $2N$ labeled boxes including a distinct compatible label for each prescription. For any subset of prescriptions with distinct points, partition the grid among those same labels, respecting that subset and giving exactly $N/2$ points to every label.

##### 14.1 Constructing mixed boxes with room for a whole fiber

There may be $u\le q$ prescriptions in a given group. Set $`B=\lceil \log_{2}(2q+2)\rceil, k=16B, m=2k`$. Choose $u$ binary words of length $k$ at mutual Hamming distance at least $k/4$. Greedily deleting balls of radius $k/4-1$ gives a code of size at least $`2^{(1-h_{2}(1/4))k}\gt q`$, where $`h_{2}`$ is binary entropy.

Pair the $m$ positions. For each codeword select one position per pair according to its bit. This gives sets $`S_{i}`$ of size $m/2$ with $`\vert S_{i}\triangle S_{j}\vert \ge k/2`$. A mixed box through prescribed point $`(a_{i},b_{i})`$ fixes its A-bits on $`S_{i}`$ and its $`B`$-bits elsewhere. Its size is $N$. It meets a single row or column in at most $\sqrt{N}$ points. Two mixed boxes meet in at most $N\cdot 2^{-k/2}$ points because both sides are fixed wherever the two orientations differ.

Begin with all $N$ row labels and $N$ column labels. Remove $u$ row labels outside the prescribed rows and replace them with the $u$ mixed boxes. Each mixed box has more than $N/2$ points outside the removed rows and outside every other mixed box. The count lost is at most $u\sqrt{N}+uN\cdot 2^{-k/2}$.

Give each mixed label its prescribed point if required in this context. Fill its quota of $N/2$ from the remaining private points. Different labels receive disjoint sets because the required points are distinct and the private points belong to just one mixed box. The same boxes can be used in every context, even when different labels need the same grid point in different contexts.

<a id="supplement-09-section-15"></a>

#### 15. Filling the row and column quotas

The mixed labels have taken $uN/2$ cells, all in the active $N-u$ rows. Their occupied cells meet any row or column at most $\Delta =u\sqrt{N}$ times. Give every cell of the $u$ removed rows to its column. We now assign each unclaimed active cell to either its row label or its column label.

Select $N/2$ unclaimed cells in each active row for its row label. Column $j$ must have exactly $`c_{j}=N/2-D_{j}`$ such selections, where $`D_{j}`$ is the number already occupied by mixed labels in that column. Every other cell goes to its column label. Both row and column labels then contain exactly $N/2$ points.

The total row demand and the sum of the column quotas both equal $(N-u)N/2$. An integral bipartite flow exists if every set of $z$ active rows satisfies $`\sum_{j} \min (c_{j},\deg_{z}(j))\ge zN/2`$. Here $`\deg_{z}(j)`$ is the number of unclaimed cells in column $j$ on those $z$ rows. This is the cut condition for a network with unit capacity on each cell.

##### 15.1 All three possible sizes of a row set

If $z\ge N/2$, then $`\deg_{z}(j)\ge z-D_{j}\ge c_{j}`$. The sum is the full demand $(N-u)N/2$, enough for these rows.

If $u\le z\le N/2$, every term is at least $`z-D_{j}`$. The sum is at least Nz$`-uN/2`$, which is at least $zN/2$ by $z\ge u$.

If $z\lt u$, every $`c_{j}\ge N/2-\Delta \ge u`$. The sum counts all available cells on the chosen rows. Each active row has at least $N-\Delta \ge N/2$ such cells.

The cut conditions give an integral assignment. A finite flow algorithm also constructs it in time polynomial in $N$. The box labels and their fixed coordinates depend only on the list of points, while the allocation of cells inside those boxes can vary with a context.

The archived program built 58 balanced partitions of a $`64`$-by-64 grid, checked all 237,568 cell assignments and 82 required labels, and confirmed that each of the 128 labels receives 32 cells. The tests include the same grid point prescribed several different labels in separate contexts.

<a id="supplement-09-section-16"></a>

#### 16. Realizing a whole query transcript

Given a graph $G$ on $v$ vertices with minimum cover size $\tau$, form its disjoint union with edge $AB$. Its new minimum size is $\tau +1$. Take $L=(v+2)^{2}$ and simulate the proposed deterministic polynomial-time algorithm as in Section 9. Return a fresh identifier on each new queried key. Try each possible minimum size to supply the output width. In the run with the true guess, $q$ distinct queries require $m=O(\log (q+2))$ grid positions, which fit in $L$ for all sufficiently large inputs.

Even for equally frequent outputs, one completion per output and exactly one spare bit, a universal deterministic polynomial-time minimum-cover algorithm using only forward queries would imply $\mathrm{P}=\mathrm{NP}$. An algorithm using a uniform random key still succeeds with probability at least $1-2/L$.

Fix a minimum cover of $G$. A header $h$ consists of all $L$ bits of each chosen vertex and the A-bits at the $L-m$ ordinary positions of the new edge. Its remaining $2m$ bits are the grid point. The other key bits form a context. For each queried header, designate a different mixed label for each distinct queried key with that header. Within one context, distinct full keys give distinct grid points. Section 15 therefore supplies a balanced partition meeting every prescription in that context.

For other contexts with the same header, use a partition with no prescribed labels. For unqueried headers simply publish the grid row and the first $`B`$-bit. Every (header,label) has the same number of preimages because it receives $N/2$ cells in each context. One completion works for each pair using the fixed cover of $G$, side A on the ordinary positions, and the fixed box orientation on the grid positions.

The output uses $L\tau +L-m+(m+1)=L(\tau +1)+1$ bits. The queried keys have distinct outputs. A permutation supported on at most $2q$ output names makes those outputs agree with the simulated answers. The evaluator stores its chosen cover and polynomially many headers, contexts and grid tables. Their total size is polynomial because $N$ is polynomial in $q$.

On the true guess the algorithm returns a minimum cover of the augmented graph. Restrict it to $G$ and take the smallest verified cover across all guesses. This decides Vertex Cover. The simulation never constructs the hidden evaluator. As in Section 9, the oracle algorithm’s running time is polynomial in its public graph and key parameters. Its access to the graph-specific encoder is by forward evaluation only.

<a id="supplement-10"></a>

### 10.10  Parity clauses and affine extraction

[Standalone Markdown edition](../../../research/reports/Parity-clauses-and-affine-extraction.md)



#### Contents

- [1. Extraction with few consistency checks](#supplement-10-section-1)
- [2. A flat through a consistent solution](#supplement-10-section-2)
- [3. A random restriction with affine fibers](#supplement-10-section-3)
- [4. Removing the degree restriction](#supplement-10-section-4)
- [5. Entropy and shared parities](#supplement-10-section-5)
- [6. Large separators at sublinear entropy](#supplement-10-section-6)
- [7. A quantitative limit on representation](#supplement-10-section-7)

<a id="supplement-10-section-1"></a>

#### 1. Extraction with few consistency checks

A rank-two equation tests a few parities of the input. If many equations reuse the same parities, the clause graph can be complicated even when those parities have few linear dependencies. The number of dependencies gives a sufficient condition for explicit extraction.

**One polynomial-time bit gives each color on at least 30% of every qualifying solution set.** For systems on $n$ bits with $e = o(n)$ independent consistency checks among the distinct parity directions, the required support is $2^{o(n)}$. The bit receives only the input $x$.

Write $`V = A^{-1}(\mathrm{sat}\,F)`$, where $A$ records $m$ distinct affine parity atoms and $F$ is a conjunction of clauses of width at most two. Set $`e = m - \mathrm{rank}\,A`$. Let $`k = \lceil C \log_{2} n\rceil`$ be the affine dimension for Xin Li’s explicit one-bit extractor at error 0.1, and write $s = k + e$. Entropy here means $`\log_{2} \vert V\vert`$. [Li, Theorem 1.7](https://arxiv.org/html/2303.06802v2#S1.SS1).

| Presentation | Sufficient support entropy for 30% |
| --- | --- |
| Arbitrary clause graph | $`O(k + \sqrt{(n + e)s} \log_{2}(2 + (n + e)/s))`$ |
| $O(n)$ distinct clause edges | $`O(k + \sqrt{ns \log_{2}(2 + n/s)})`$ |
| Bounded degree after merging equal variables | $`O(k + s \log_{2}(2 + n/s))`$ |

The estimates hold for $s = o(n)$. Their constants can depend on the fixed edge density or degree. In particular, independent atoms and bounded degree need only $O(\log^{2} n)$ entropy. The estimates in Sections 3–4 give finite constants and include the case of very small support.

The monograph’s full allowance of $\lceil (102n + 50)/50\rceil$ rank-two equations permits linear $e$. Section 7 proves that some legal instances require at least $(0.130986747\ldots - o(1))n$ checks in every parity-clause representation. Selecting a uniform bit for all such systems at sublinear entropy remains open.

<a id="supplement-10-section-2"></a>

#### 2. A flat through a consistent solution

Each rank-two test $ab = c$ of affine bits is equivalent to the two forbidden-pair tests $(1 + a)c = 0$ and $a(b + c) = 0$ over the binary field. A pure product $ab = 0$ needs one test. Merge literals with the same linear direction, absorbing constants into their signs. Gaussian elimination gives $`a = n - \mathrm{rank}\,A`$, the kernel dimension, and $`e = m - \mathrm{rank}\,A`$, the codimension of the affine image. Each realized signature has $2^{a}$ original inputs. [Arvind and Guruswami, Sections 1.3 and 2.4](https://doi.org/10.4230/LIPIcs.IPEC.2021.5).

##### 2.1 Order the variables from one satisfying signature

Complement the coordinates of a satisfying signature that equal one. The zero signature now satisfies the 2-CNF. Each binary clause is an implication or forbids a pair of ones. A unit forces zero. In the positive implication digraph, identify the variables in every strongly connected component. Delete any component whose upward closure contains a forced zero or a forbidden pair. The $v$ remaining component coordinates map injectively and affinely to the original signatures.

A legal active set $U$ is closed upward under implication. Its minimal components $M$ determine $U$, since their upward closure is $U$. Removing any subset of $M$ preserves upward closure and creates no forbidden pair. This gives a full $`\vert M\vert`$-dimensional affine cube through the chosen solution. Intersect it with the signature consistency conditions. The starting point survives and dimension drops by at most $e$. Lifting back to the input adds $a$ dimensions.

##### 2.2 An absolute minority count

Let $B(v,j)$ be the sum of the binomial coefficients $(\binom{v}{i})$ for $0 \le i \le \min (v,j)$, with $B(v,j) = 0$ for $j \lt 0$. At most $2^{a}B(v,t-1)$ inputs have fewer than $t$ minimal active components, because each such component set specifies at most one signature.

If $a \ge k$, both colors occupy at least $0.4\vert V\vert$. If $a \lt k$ and

```math
\vert V\vert \gt 2^{a}B(v, k - a + e - 1),
```

then $V$ contains a $`k`$-flat and each color occurs at least $\lceil 0.4 \cdot 2^{k}\rceil$ times.

For ordinary 2-CNF without extra parity equations, the sharp maximum size at bounded flat dimension follows from the equality of the affine, projection and VC dimensions. Starting a flat at a consistent solution gives the intersection guarantee used here. [Frankl, Gryaznov and Talebanfard, Theorems 7 and 19](https://doi.org/10.4230/LIPIcs.ITCS.2022.72).

<a id="supplement-10-section-3"></a>

#### 3. A random restriction with affine fibers

Assume $a \lt k$ and write $\tau = k - a + e$. An affine extractor with fraction $\gamma$ for each color on $`k`$-flats has the same guarantee on every larger flat by partition. In Li’s application $\gamma = 0.4$. This section treats a normalized clause graph of maximum degree at most $D$, with $D \ge 1$.

Choose $0 \lt \delta \lt 1/2$ and set $p = \delta /(4D)$. Write

```math
t = \lceil \max (4\tau, 8 \ln (1/\delta))/p\rceil.
```

Each color occurs at least $\gamma (1 - 2\delta) \max {0, \vert V\vert - 2^{a}B(v,t-1)}$ times.

##### 3.1 Expose an independent set of coordinates

Mark each component independently with probability $p$. Retain each marked vertex that has no marked neighbor, obtaining an independent set $I$. For any fixed $I$, partition solutions by their values outside $I$. Every remaining clause fixes at most one of the coordinates in $I$. With the consistency checks imposed, each nonempty cell is affine, and so is its preimage in the original input space.

Take one solution with at least $t$ minimal active components, forming a set $M$. The mean number of marks among them is $\mu = p\vert M\vert \ge \max (4\tau, 8 \ln (1/\delta))$. A binomial lower-tail bound makes the probability of fewer than $\mu /2$ marks at most $\exp (-\mu /8) \le \delta$.

The expected number of marks in $M$ with a marked neighbor is at most $\vert M\vert p^{2}D = \mu \delta /4$, by a union bound over neighbors. Markov’s inequality bounds the probability of more than $\mu /4$ such losses by $\delta$. With probability at least $1 - 2\delta$, at least $\mu /4 \ge \tau$ minimal components belong to $I$.

At the chosen point these $\tau$ directions can toggle independently before imposing the parity checks. Inside its cell they give a flat of dimension at least $a + \tau - e = k$. At most $2^{a}B(v,t-1)$ points have fewer than $t$ minimal components. Averaging over $I$ bounds the total mass in $`k`$-dimensional or larger cells. Applying the extractor separately on each cell gives the displayed count.

Only the proof samples the independent set. Evaluation of the bit uses the original input and Li’s uniform algorithm.

<a id="supplement-10-section-4"></a>

#### 4. Removing the degree restriction

Use $\tau, p$ and $t$ from Section 3 with any integer $D \ge 1$. For each color, the bound takes the form $\gamma (1 - 2\delta) \max {0, \vert V\vert - 2^{a}Q}$, where $Q$ is a bound on the number of exceptional signatures.

| Clause graph | Admissible exceptional count $Q$ |
| --- | --- |
| Any graph, $m$ original atoms | $B(m, \lfloor 2m/D\rfloor) B(m,t-1)$ |
| $v$ normalized vertices, $h$ of degree $`\gt D`$ | $2^{h}B(v-h,t-1)$, with $h \le 2E/(D+1)$ for $E$ edges |
| Maximum degree at most $D$ | $B(v,t-1)$ |

##### 4.1 Arbitrary graph density

At each nonempty formula, normalize its implication components using a deterministically chosen satisfying signature of the formula. Branch on a vertex of degree above $D$. At least half its distinct neighbors occur in clauses having the same sign on this vertex. Assigning the vertex to falsify that literal forces at least $D/2$ neighbor values, or the branch is empty. Mark this choice 1 and its alternative 0.

Each choice consumes at least one component dimension, each surviving 1 choice at least $D/2$ additional dimensions. Repeating until degree is at most $D$ gives terminal words of length at most $m$ with at most $\lfloor 2m/D\rfloor$ ones. The words are prefix-free. Padding with zeros bounds their number by $B(m,\lfloor 2m/D\rfloor)$. The charts at the leaves are injective affine substitutions, so the consistency codimension stays at most $e$. Sum the bounded-degree estimates over the disjoint cells.

##### 4.2 Sparse graphs

Keep the $h$ higher-degree components fixed and sample $I$ on the other $v-h$ vertices. A solution with fewer than $t$ minimal elements outside the fixed set is determined by its $h$ fixed bits and those outside minima. Their union with the active fixed components contains every minimum and has upward closure $U$. This gives the second count in the table without a branching tree.

Setting $\delta = 1/20$ gives a leading fraction 0.36 when $\gamma = 0.4$. A support of at least six times the exceptional count $2^{a}Q$ therefore gives $0.36 \cdot 5/6 = 0.30$ of each color.

<a id="supplement-10-section-5"></a>

#### 5. Entropy and shared parities

Take $s = k + e = o(n)$, so $m \le n + e$. If $a \ge k$ there is no exceptional mass. Otherwise $a \lt k$, and the entropy cost of $2^{a}$ is at most $k$. To estimate the binomial sums one may use $`B(m,j) \le 2^{m h_{2}(j/m)}`$ for $0 \le j \le m/2$, where $`h_{2}`$ is binary entropy.

##### 5.1 Optimizing the finite estimates

**Any number of clauses.** Take $D = \lceil \sqrt{(n + e)/s}\rceil$. Both $2m/D$ and the threshold $t$ from Section 3 are $O(\sqrt{(n + e)s})$ for fixed $\delta$. The sum of the logarithms of the two binomial sums is $`O(\sqrt{(n + e)s} \log_{2}(2 + (n + e)/s))`$. This is $o(n)$ whenever $s = o(n)$.

**Linearly many edges.** For $E = O(n)$, take $D$ to be the larger of 1 and the ceiling of $`\sqrt{n/[s \log_{2}(2 + n/s)]}`$. The $h$ bits describing high-degree coordinates cost $O(n/D)$. The logarithm of $B(v-h,t-1)$ costs $`O(Ds \log_{2}(2 + n/s))`$. Both are $`O(\sqrt{ns \log_{2}(2 + n/s)})`$.

**Bounded degree.** For constant $D$ the only binomial sum has upper index $O(s)$. The exceptional entropy is $`O(k + s \log_{2}(2 + n/s))`$. For $k = O(\log n)$ and $e = O(\log n)$ this is $O(\log^{2} n)$.

##### 5.2 Conditioning common masks

Let $W$ be any $`u`$-dimensional space of input parities. Fix its values and reduce all atom directions modulo $W$, dropping constants and merging coincidences. Gaussian elimination gives the rank and number of surviving distinct directions. Each nonempty slice is an affine chart in the original input space, so the same $`H_{n}`$ applies with its original dimension threshold.

If every slice guarantees at least $`\gamma '(\vert V_{\mathrm{slice}}\vert - B_{*})`$ points of each color, then each color on $V$ has at least $`\gamma ' \max {0, \vert V\vert - 2^{u}B_{*}}`$ points.

For example, occurrences of each independent $`x_{i}`$ may appear either as $`x_{i}`$ or as $`x_{i} + z`$ for one common independent coordinate $z$. The original atom list can have linear excess. Fixing $z$ recovers independent directions on the other coordinates. More generally $u = o(n)$ still permits a sublinear overall entropy threshold when all residual defects are $o(n)$ uniformly.

<a id="supplement-10-section-6"></a>

#### 6. Large separators at sublinear entropy

**Grid.** In an $r$ by $r$ array of bits, let each one imply its right and lower neighbors. There are $n = r^{2}$ variables and $2n - 2r$ pure-product equations. Monotone boundaries give exactly ($2r$ choose $r$) solutions, of entropy $2\sqrt{n} - O(\log n)$. The normalized graph has degree four and independent atoms. Each color occupies at least 30% for all sufficiently large $r$.

##### 6.1 An irredundant presentation of linear separator width

For even $s$, let $n = s^{4}$ and place the bits in $t = s^{3}$ chains of length $s$. Impose the $n - t$ consecutive implications along the chains, so each chain is a string of zeros followed by ones. The first $s/2$ positions of each chain form a core of total size $N = n/2$.

Take a simple cubic edge expander on $N$ vertices. Assign its vertices uniformly to core positions. Delete edges inside a chain and all but one edge between each pair of chains. For some placement this deletes $O(\sqrt{n})$ edges. Internal edges and pairs of adjacent edges with matching endpoint chains contribute $O(N/t)$ in expectation. Disjoint edge pairs have only two possible matchings, and either matches both chain labels with probability $O(1/t^{2})$. Their total contribution is $O(N^{2}/t^{2})$. [Bollobás, The Isoperimetric Number of Random Regular Graphs](https://doi.org/10.1016/S0195-6698%2888%2980014-3).

Each remaining edge forbids its two bits both being one. This gives fewer than $1.75n$ rank-two equations and maximum degree five. Every exclusion is essential because its two chains can be all ones with all others zero. Every implication has a witness supported on its antecedent alone.

There are at most $(s + 1)^{t}$ solutions. Setting the entire core to zero leaves at least $(1 + s/2)^{t}$ solutions. The entropy is $\Theta (n^{3/4} \log n)$, sufficient for the bounded-degree theorem.

In every order of the presented equations, take the first prefix to see at least half the core vertices. It has seen $N/2$ or $N/2 + 1$. The expander cut still has $\Omega (n)$ crossing edges after the deletions. Each such edge belongs to the suffix and its seen endpoint belongs to both side spans. Degree three gives $\Omega (n)$ distinct shared coordinate directions. Thus the linear-separator criterion in monograph §6.5 requires linear entropy for this list. The present bound gives 30% of each color on its sublinear-entropy support. Alternative equation descriptions can have different separators.

<a id="supplement-10-section-7"></a>

#### 7. A quantitative limit on representation

Suppose a nonempty set $V$ has no $`k`$-dimensional affine flat, where $k = o(n)$. In any parity-clause presentation $a \lt k$. The pointwise counting argument in Section 2 uses no extractor and gives $\vert V\vert \le 2^{a}B(n + e, k - a + e - 1)$. If $`\log_{2} \vert V\vert \ge (\rho - o(1))n`$ and $e/n$ tends along a subsequence to $\lambda \lt 1$, the binary entropy bound gives

```math
\rho \le (1 + \lambda) \log_{2}(1 + \lambda) - \lambda \log_{2} \lambda,
```

where $`0 \log_{2} 0 = 0`$.

The right side increases strictly with $\lambda$. Section 6.13 of the supplied monograph constructs full-budget product systems with no $`\lceil \sqrt{\log_{2} n}\rceil`$-flat and entropy at least $`(\log_{2}(3/2) - o(1))n`$. At $`\rho = \log_{2}(3/2)`$ the equality has root $0.1309867472315\ldots$. These systems require $e \ge (0.1309867472315\ldots - o(1))n$ in every representation.

Fixing $u = o(n)$ input parities leaves some slice with at least $\vert V\vert /2^{u}$ points. This slice still avoids the same flat and lives in $n - u$ dimensions. It retains the same asymptotic lower bound on its parity dependency count. The all-system sublinear-entropy problem therefore still needs an argument beyond reducing the number of parity directions in every large slice.

##### 7.1 Finite checks

A standard-library Python checker enumerates all 165 nonempty three-variable 2-CNF relations, every satisfying root and every affine slice. It also checks deterministic samples on five, seven and eight bits. It verifies each smaller cube by its point set, affine closure, its intersection dimension and the conditional fibers used in the relative proof.

| Verified structures | Count |
| --- | --- |
| Rooted formulas $/$ nonempty slices | $620 / 23,256$ |
| Pointwise cube intersections $/$ affine fibers | $38,073 / 149,455$ |
| Terminal cells in the degree-reduction trees | 266 |

From `research/replays/masked-keys/parity_clauses`, run `python -B check_parity_clause_extraction.py`. The finite checks concern the combinatorial steps. Li’s extractor guarantee and the asymptotic estimates enter through the proofs.

<a id="supplement-11"></a>

### 10.11  Finding the inputs of a hidden circuit

[Standalone Markdown edition](../../../research/reports/Finding-the-inputs-of-a-hidden-circuit.md)



#### Contents

- [1. Main results](#supplement-11-section-1)
- [2. The model and the two conclusions](#supplement-11-section-2)
- [3. Coefficients and a read-once component](#supplement-11-section-3)
- [4. A decomposition and the number of supports](#supplement-11-section-4)
- [5. An explicit repair for one extra gate](#supplement-11-section-5)
- [6. What the inductive repair must produce](#supplement-11-section-6)
- [7. Simulating the inner expression](#supplement-11-section-7)
- [8. Reassembling the support](supplements-08.md#supplement-11-section-8)
- [9. A finite description of raw coefficients](supplements-08.md#supplement-11-section-9)
- [10. Computing a coefficient without knowing its sign](supplements-08.md#supplement-11-section-10)
- [11. Short witnesses for every repair](supplements-08.md#supplement-11-section-11)
- [12. Listing supports with the public evaluator](supplements-08.md#supplement-11-section-12)
- [13. Recovering a cover near the gate threshold](supplements-08.md#supplement-11-section-13)
- [14. Why the list exponent must grow](supplements-08.md#supplement-11-section-14)
- [15. The examples have the exact claimed surplus](supplements-08.md#supplement-11-section-15)
- [16. A quasipolynomial list without a gate bound](supplements-08.md#supplement-11-section-16)
- [17. Cover recovery with no additive loss](supplements-08.md#supplement-11-section-17)
- [18. Two finite examples and the checks](supplements-08.md#supplement-11-section-18)
- [19. Cubic graphs and the ordinary MCSP question](supplements-08.md#supplement-11-section-19)

<a id="supplement-11-page-1"></a>
<a id="supplement-11-section-1"></a>

#### 1. Main results

*A research note on Levin's MCSP program*

> A public encoder labels Boolean inputs with one of M addresses. A hidden decoder turns the addresses into bits. For every fixed e, a deterministic algorithm can list the exact essential support of each such decoded function that has all its essential singletons positive and uses at most |S| − 1 + e binary gates. The running time is polynomial in the number of inputs and addresses.

This resolves the fixed-surplus case of the support-extraction question in the Levin–MCSP research program. Its simplest application concerns a graph encoded by positive edge examples. Even with an arbitrary nonlinear encoder and decoder, a fitting circuit within a constant of the minimum vertex-cover threshold yields a comparably small cover that one can find from the encoder alone.

The decoder, its circuit, the support S and the locations of reused signals are all hidden. An encoder may distinguish many strings on which the decoder returns the same bit. The list guarantee allows several hidden decoders for a single public encoder.

##### Why the read-once argument stops at the first reused wire

A normalized read-once tree has a nonzero multilinear coefficient on every subset of its support. The three-variable function NAE(s,a,b) = (s XOR a) OR (s XOR b) has three gates on three essential variables. All three singletons are positive, but its cubic coefficient is zero. A support test that looks only at that coefficient loses the correct answer.

The proof repairs the lost coefficients using a public calculation over the three-element field. Pages [2](#supplement-11-page-2)–[5](#supplement-11-page-5) give the model, a support count and an explicit repair for one extra gate. Pages [6](#supplement-11-page-6)–[13](supplements-08.md#supplement-11-page-13) prove the general fixed-surplus algorithm. Pages [14](supplements-08.md#supplement-11-page-14)–[15](supplements-08.md#supplement-11-page-15) exhibit enough different hidden supports to force the list exponent to grow. Pages [16](supplements-08.md#supplement-11-page-16)–[17](supplements-08.md#supplement-11-page-17) give a second cover algorithm. It works at arbitrary surplus and vertex degree in deterministic quasipolynomial time.

<a id="supplement-11-page-2"></a>
<a id="supplement-11-section-2"></a>

#### 2. The model and the two conclusions

*Definitions and statements*

Let V be a set of N input coordinates. An evaluator E maps subsets of V, identified with binary strings, to at most M addresses. For a decoder d with values in {0,1}, write F(A) = d(E(A)). A coordinate is essential if flipping it can change F on some input. Write S for the essential coordinates. Call v singleton-positive if F({v}) = 1. Throughout the main proof F(∅) = 0 and every member of S is singleton-positive.

A gate may compute any Boolean function of two bits. Constants, wire negations and fanout are free. Count the binary gates of a single-output circuit computing F on the whole N-input cube. For a nonconstant function the connectivity lower bound is |S| − 1. A circuit with at most |S| − 1 + e gates has surplus at most e. The empty support is handled separately.

> Theorem 1. For each fixed nonnegative integer e, a deterministic algorithm given E and V outputs a list containing S for every decoder satisfying these hypotheses. Its time, output length and number of calls to E are polynomial in N and M, with constants and exponents depending computably on e. An explicit description of a circuit or decoder is unnecessary.

##### A counting bound with a smaller exponent

The number of distinct supports actually realized by these decoders is at most the sum of binom(M−1,j) for 0 ≤ j ≤ e+1, with terms above M−1 zero. The upper bound is exact for read-once circuits and has the correct quadratic order at surplus one. The polynomial list computed in Theorem 1 may also contain unrealized supports.

##### The graph consequence

Let H have maximum degree Δ, an edge and vertex-cover number τ. Prescribe F(∅) = 0 and F({u,v}) = 1 on every edge uv. If some decoder fits these examples using g ≤ τ − 1 + k gates, there is a deterministic algorithm returning a verified cover of size at most g+1 in polynomial time for fixed k and Δ. This conclusion does not require positive singleton examples. In particular the cover is minimum at g = τ − 1. Algorithms may take upper bounds on e or k.

<a id="supplement-11-page-3"></a>
<a id="supplement-11-section-3"></a>

#### 3. Coefficients and a read-once component

*Starting the induction*

For nonempty T put c(T) = $`\sum_{A\subseteq T}`$ $(-1)^{|T|-|A|}$ F(A). These integers are the coefficients of the unique multilinear polynomial for F on the Boolean cube. Write μ(T) = c(T)² in the field $`F_{3}`$, and put μ(∅) = 1. For a fixed public T, μ(T) is a known polynomial of degree at most two in the unknown bits d(a). Group the $2^{|T|}$ terms by their observed addresses, then square.

If the circuit has surplus zero, prune it and remove inessential inputs by setting them to constants. For g gates and s essential inputs its connected input–gate graph has 2g edges and g+s vertices, giving cycle rank g−s+1. Equality at g=s−1 makes it a tree. Unary functions may be absorbed into the next gate or output sign. Normalize every wire so it is zero on the all-zero input, absorbing each flip into adjacent truth tables.

Every leaf singleton must change each intermediate wire on its unique path to the output. A binary gate therefore has outputs 0,1,1 at 00,10,01. Its two possibilities are OR and XOR, with polynomials x+y−λxy, where λ is 1 or 2. To compute c(T), fix all inputs outside T to zero. The surviving tree on T has full coefficient equal to the product of −λ over its binary nodes. If T is a subset of S, that coefficient is a signed power of two. An input outside S gives coefficient zero.

> Write $`U_S(T)=\mathbf{1}[T\subseteq S]`$. For a normalized read-once tree, μ = $`U_{S}`$ on every subset, including the empty set.

##### Cutting at the earliest reused signal

An unused input can be fixed to zero without changing F. In a live normalized circuit remove redundant gates, including gates with the same operand twice. Sum over every nonoutput signal of its number of uses minus one. The result is g−|S|+1. If it is positive, choose a topologically earliest signal with at least two uses. Its ancestry is a read-once tree with leaves W, and information from those leaves exits this tree only at its root s. A shared primary is the one-leaf case. Every singleton in W changes s, so this tree computes a normalized OR/XOR function R.

<a id="supplement-11-page-4"></a>
<a id="supplement-11-section-4"></a>

#### 4. A decomposition and the number of supports

*Counting before reconstruction*

Let X = S ∖ W. Pin s to 0 or 1 in the rest of the circuit, obtaining $`F_{0}`$ and $`F_{1}`$. On the cube, F = $`F_{0}`$ + R($`F_{1}`$−$`F_{0}`$), with the two factors on disjoint coordinates. Write ΔF = $`F_{1}`$−$`F_{0}`$. At the origin $`F_{0}`$(∅)=0 and ΔF(∅)=1. Every member of X stays singleton-positive in $`F_{0}`$. Ignored coordinates are carried along with zero coefficients.

Setting W to zero removes |W|−1 gates in the tree and makes at least two distinct consumers of s unary or constant. If X is nonempty, the resulting circuit on X has surplus at most e−1. If X is empty, F=R on its support. Recursion partitions S into at most e+1 disjoint blocks. On any one block with other inputs fixed to zero the function is a normalized read-once function. Indeed on W alone F=R, and on X alone F=$`F_{0}`$.

##### A different row polynomial for each support

Choose one realization $`d_{i}`$ for each distinct support $`S_{i}`$ and order by increasing cardinality. For this realization choose its structural partition above. Let $`p_{i}`$(d) be the product of the unsquared multilinear coefficients $`c_{B}`$(d) on its nonempty blocks B, as a polynomial in a variable decoder d over $`F_{3}`$. The empty partition gives one. Each block is read-once on its own, so $`p_{i}`$($`d_{i}`$) is nonzero. If $`S_{i}`$ contains a coordinate absent from $`S_{j}`$, the block containing it has coefficient zero at $`d_{j}`$. Thus the matrix of $`p_{i}`$($`d_{j}`$) is upper triangular with nonzero diagonal. Its other entries may vanish freely.

The row degree is at most e+1, powers of Boolean labels reduce to the first power, and the label at E(∅) is fixed to zero. The matrix factors through the squarefree monomials of degree at most e+1 in M−1 labels. This proves the count on page [2](#supplement-11-page-2). At e=0 it is exactly M in the worst case. Use the least selected index among M−1 coordinates as address, with one extra address for the empty set. Threshold decoders give the M different prefix supports, each realized by an OR tree or zero.

Building these rows could require the unknown partition and exponentially many probes. The reconstruction proof instead produces exact incidence vectors on small, algorithmically chosen tests.

<a id="supplement-11-page-5"></a>
<a id="supplement-11-section-5"></a>

#### 5. An explicit repair for one extra gate

*The first non-tree case*

Use the commutative algebra $`F_{3}`$[$`x_{v}`$ : v ∈ V]/($`x_{v}`$²). An array is a polynomial whose T-coefficient is the array entry at T. Multiplication, written \*, sums A(P)B(T ∖ P) over P ⊆ T. The Hadamard product ∘ multiplies matching coefficients. The unit 1 is supported at the empty set. $`U_{Y}`$ equals the product of (1+$`x_{v}`$) over v ∈ Y. Every element A satisfies A³=A(∅) by Frobenius. An element with nonzero constant has inverse A(∅)A². Powers and division without a ∘ use \*.

Here $`F_{0}`$ is read-once. Choose w ∈ W and put h(B)=$`c_{\Delta F}`$(B)² modulo three, including h(∅)=1. On T ⊆ S meeting W, μ(T)=h(T ∩ X) by the separated product on page [4](#supplement-11-page-4). On T ⊆ X, μ(T)=1. If h is always one on X, μ already equals $`U_{S}`$.

Otherwise choose B ⊆ X with h(B)=0. Omit w and B from the remaining universe. Put Z=$`U_{W \setminus  \{w\}}`$ and Y=X ∖ B. For C equal to ∅ or B define $`a_{C}`$(T)=μ(T ∪ C ∪ {w}) and $`b_{C}`$(T)=μ(T ∪ C)−$`a_{C}`$(T). Then $`a_{C}`$=Z\*$`h_{C}`$, where $`h_{C}`$(T)=h(T ∪ C) on subsets of Y and vanishes elsewhere. Also $`b_{C}`$=$`U_{Y}`$−$`h_{C}`$. Thus $`a_{B}`$−$`a_{\varnothing}`$=Z\*($`b_{\varnothing}`$−$`b_{B}`$). The latter parenthesis has constant −1, so its inverse is minus its square.

> On the remaining coordinates the exact support signature is $`a_{\varnothing}`$ − $`b_{\varnothing}`$ \* ($`a_{B}`$−$`a_{\varnothing}`$) \* ($`b_{\varnothing}`$−$`b_{B}`$)². Its degree in public address labels is at most eight.

To find small candidate anchors, first run the read-once list algorithm on page [12](supplements-08.md#supplement-11-page-12) and log every test. If it discards the true support, some logged test T has μ(T) different from 1[T ⊆ S] for the true decoder. Such T lies in S, meets W and has h(T ∩ X)=0. Try each w ∈ T and every nonempty B ⊆ T ∖ {w}. One choice gives the identity above. Each logged T has logarithmic size. Restore w and B to each resulting support, and check covers in the original graph.

<a id="supplement-11-page-6"></a>
<a id="supplement-11-section-6"></a>

#### 6. What the inductive repair must produce

*A bounded expression in public rows*

An anchor is an essential coordinate chosen during the proof. Arrays on a remaining universe are evaluated with all removed coordinates absent unless a specified slice forces them in. Write $`\partial_{B}`$A(T)=A(T ∪ B) on T disjoint from B. Restriction to B=0 uses A(T) on the same reduced universe. Coefficient slicing is linear. A factor on variables disjoint from B passes through the slice in a separated product.

We prove by induction that computable bounds L(e), K(e) suffice for the following assertion. There exist at most L(e) anchors and a formula of size at most K(e) that gives $`U_{S \setminus  \mathrm{anchors}}`$ from μ on the unanchored universe. Allowed operations are addition, subtraction, \*, ∘, slices and zero restrictions at named anchors, scalar constant extraction A ↦ A(∅)·1, and field constants times the ring unit. Bound the formula as a tree, allowing recomputation of a shared subexpression. This convention also bounds its degree in decoder labels. A folded inverse of a unit stands for A(∅)A².

If the function is constant zero, μ is already $`U_{\varnothing}`$. If it is read-once, page [3](#supplement-11-page-3) applies. Otherwise make the cut on page [4](#supplement-11-page-4), take w ∈ W, and put Z=$`U_{W \setminus  \{w\}}`$. The inner induction for $`F_{0}`$ supplies essential anchors in X and a formula for the support on the rest of X. The inner formula takes $`\mu_{0}`$ as input. The public evaluator supplies only μ for the original function, so the inner formula must be simulated.

On the universe omitting w, start with $`C_{0}`$=μ−$`\partial_{\{w\}}`$μ, $`C_{1}`$=$`\partial_{\{w\}}`$μ, $`C_{2}`$=0. Every component has the form $`Z^{j}`$\*$`H_{j}`$ with $`H_{j}`$ supported on subsets of X. The sum of the three $`H_{j}`$ equals $`\mu_{0}`$. Indeed $`C_{1}`$=Z\*h with h(T)=$`c_{\Delta F}`$(T)² on X, h(∅)=1. $`C_{0}`$ vanishes on sets meeting W ∖ {w} and equals $`\mu_{0}`$−h on X. Save the original $`C_{1}`$ as an auxiliary A=Z\*h, restricting it to future unanchored universes as needed.

> We can compute with the components $`C_{j}`$ using public operations. The hidden factors $`H_{j}`$ appear only in the proof of the identities.

<a id="supplement-11-page-7"></a>
<a id="supplement-11-section-7"></a>

#### 7. Simulating the inner expression

*Three components over the field of three elements*

For any partial result keep an ordered triple with component j equal to $`Z^{j}`$\*$`H_{j}`$. Its represented inner result is $`\sum_{j}`$ $`H_{j}`$. Restricting any old anchors to zero commutes with this representation. The identities Z³=1 and $`Z^{j}`$(T)=$`j^{|T|}`$ on the variables of Z, with $`0^{0}`$=1, give the operation rules below.

##### Disjoint convolution and coefficientwise multiplication

For \*, multiply each pair of components j,k by \* and add the result to component j+k modulo three. For ∘, take their coefficientwise product and add it to component jk modulo three. In fact a coefficient splits into the product of a W-part and an X-part. On a W-mask of size t the pointwise product of the W-factors is $`j^{t} k^{t}`$=$`(jk)^{t}`$. Ignored coordinates contribute zero throughout.

Addition and subtraction act componentwise. Put a scalar ring unit in component 0. To extract the coefficient of the empty set as a scalar unit, sum the constants of all three components and put the resulting scalar in component 0. Slicing a set of inner anchors acts on each component separately, since all inner anchors lie in X. These rules turn a bounded inner formula into three bounded public formulas.

At the end write X′ for X with the inner anchors removed and W′=W ∖ {w}. The components are $`C_{j}`$=$`Z^{j}`$\*$`H_{j}`$, where Σ $`H_{j}`$=$`U_{X′}`$. Put h(B)=($`H_{0}`$(B),$`H_{1}`$(B),$`H_{2}`$(B)) for B ⊆ X′. The sum of its coordinates is one. Differences from h(∅) therefore lie in the two-dimensional plane of vectors with sum zero. Their span has rank 0, 1 or 2.

##### Rank zero

Here $`H_{j}`$=$`\lambda_{j} U_{X′}`$. If $`\lambda_{1}`$ or $`\lambda_{2}`$ is nonzero, the corresponding $`C_{j}`$ ∘ $`C_{j}`$ is $`U_{W′ \cup  X′}`$. All nonzero field elements square to one. Otherwise $`U_{X′}`$=$`C_{0}`$ ∘ $`C_{0}`$. The array A ∘ $`U_{X′}`$ is the X′-factor of the saved A. Its constant is one, so Z=A\*(A ∘ $`U_{X′}`$)<sup>−1</sup>. Return Z\*$`U_{X′}`$. These identities still hold when W′ or X′ is empty.

<a id="supplement-11-page-8"></a>
