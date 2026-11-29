# Linear specifications and evidence for ordinary circuit hardness

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/exact-multiplexer/README.md)

## Contents

- [1. Linear specifications and the circuit budget](#section-1)
- [2. How many parities are needed?](#section-2)
- [3. Fold the address space without losing rank](#section-3)
- [4. Store one field element per interval](#section-4)
- [5. Count the gates and fingerprint the table](#section-5)
- [6. An easy distribution for every fixed measurement list](#section-6)
- [7. Why the parity answers look uniform](#section-7)
- [8. Compress a bin with a short independent seed](#section-8)
- [9. Cover every adaptive transcript](#section-9)
- [10. Recover a cover through an unknown decoder](#section-10)
- [11. Which encoders permit deterministic recovery?](#section-11)
- [12. Read-once supports from ternary coefficients](#section-12)
- [13. A sharp obstruction for polynomial images](#section-13)
- [14. Why every high-entropy source has small capture](#section-14)
- [15. A more efficient restriction for dependent ANDs](#section-15)
- [16. How the gate budget changes the answer](#section-16)
- [17. An interactive proof with two table parities](#section-17)
- [18. Why the two checks suffice](#section-18)
- [19. One table parity cannot give the same guarantee](#section-19)
- [20. How long must a single static proof be?](#section-20)
- [21. A deterministic compiler for dense systems](#section-21)

<a id="section-1"></a>

## 1. Linear specifications and the circuit budget

Suppose we know the parity of the entries in each of $d$ chosen subsets of a truth table. How small a circuit can still agree with all $d$ observations? The answer has the same leading term for every independent system of measurements.

For fixed $`\delta \gt 0`$ and $n^{1+\delta} \le d \le 2^{n}$, every rank-$`d`$ parity specification has a completion of ordinary gate size at most **$`(1+o(1))d/\log_{2} d`$**. For every such measurement matrix, some right-hand side requires that many gates to leading order.

A deterministic compiler runs in polynomial time in the full table length throughout this range. For a fixed measurement matrix the completions it produces form a binary linear space. Only a small lookup changes with the answers. Section 21 gives the deterministic construction for dense systems.

### 1.1 What this settles

**Ordinary MCSP evidence.** At gate budget $s=n^{2}$, the fewest table-specific parities that can rule out every easy circuit is $`(1+o(1))s \log_{2}s`$ for every hard table. A randomized decision algorithm with fixed two-sided error needs just as many, even when it chooses measurements adaptively. Sections 2–9 prove both statements.

**Proofs of hardness.** At the same budget, two global parities are necessary and sufficient for an interactive proof with perfect completeness and soundness error $1/3$. Sections 17–20 also determine the optimal static proof length at two queries and error $1/4$ when verification time is unrestricted.

**Wide incidence sketches.** A randomized algorithm extracts an approximate cover from any polynomial-range encoder admitting a small fitting circuit, even with an arbitrary hidden decoder. There are exact deterministic recovery results for several hidden function classes. Sections 10–12 give their hypotheses.

**Quadratic zero sets.** The supremal support-entropy rate for avoiding all polynomial sources of any fixed positive degree at growing sublinear min-entropy is $`\log_{2}(3/2)`$. Sections 13–15 give the obstruction, its matching upper bound and a separate result for dependent AND gates.

Binary gates have unrestricted fan-out. Section 16 gives the larger-budget extension and a finite exact result for smaller budgets. The source archive includes the detailed arguments and checks. A deterministic polynomial-time reduction from SAT to one ordinary MCSP instance remains open.

<a id="section-2"></a>

## 2. How many parities are needed?

Let $N=2^{n}$ and let $`E_{s}`$ be the set of $`n`$-input truth tables having at most $s=n^{2}$ full-basis binary gates. For one table $T$ outside $`E_{s}`$, a parity certificate is a list of observed linear measurements such that no table in $`E_{s}`$ gives those same answers. Its cost is their binary rank. Measurements may depend on $T$.

| Access model | Number of independent bits |
| --- | --- |
| A certificate for a particular hard table | $`(1+o(1))s \log_{2} s`$ for every hard table |
| One nonadaptive randomized linear sketch, worst-case error $1/3$ | $`(1+o(1))s \log_{2} s`$, optimal |
| Adaptive randomized parities, worst-case two-sided error $1/3$ | $`(1+o(1))s \log_{2} s`$, optimal |
| A certificate that the zero table is easy | $`N - (1+o(1))s \log_{2} s`$ |
| One fixed deterministic linear sketch exact on all tables | Exactly $N-1$ for all large $n$, from the preceding companion |

For the hard-table lower bound, every set of fewer than $`(1-\varepsilon)s \log_{2} s`$ observations has an easy completion, for each fixed $`\varepsilon \gt 0`$ and large $n$. For the upper bound a uniformly random linear map with $`\lceil \log_{2} \vert E_{s}\vert \rceil +1`$ output bits separates a fixed hard $T$ from every easy table with positive probability. Section 5 bounds $`\vert E_{s}\vert`$ and gives a succinct field construction.

For the zero table, the accepting fiber is a subspace contained in $`E_{s}`$, so its dimension is at most $`\log_{2} \vert E_{s}\vert`$. The linear right inverse of the synthesis theorem supplies a subspace of dimension $`\lfloor (1-\varepsilon)s \log_{2}s\rfloor`$ consisting entirely of easy tables. Testing the orthogonal complement certifies zero at the displayed codimension.

These bounds concern the information needed. Verifying that no small circuit has the reported fingerprint can require a search through circuit descriptions. The resulting polynomial-length fingerprint has no known polynomial-time static verification procedure for all hard inputs.

<a id="section-3"></a>

## 3. Fold the address space without losing rank

For Sections 3–9 take $d$ polynomial in $n$ and at least $n^{1+\delta}$. Section 16 gives the estimates for larger $d$.

Write the measurements as a binary $`d`$-by-$`N`$ matrix $A$ with columns indexed by $`n`$-bit addresses in numerical order. The required output is a Boolean table $T$ with $AT=b$. Take the first $d$ columns that successively increase rank. Denote their indices by $`p_{1} \lt \cdots \lt p_{d}`$. A binary linear hash $h$ to $`r \le 2\lceil \log_{2}d\rceil +2`$ bits can separate these positions. For example, multiply the address by a nonzero $`n`$-bit field element and take $r$ output bits. Each pair collides with probability less than $2^{-r}$.

Use a field $K$ with $`2^{m} \gt 2`$nd and $m=O(\log n)$. For a seed $t\in K^{n}$ put $`u(x)=\prod_{i:x_{i}=1} t_{i}`$. Form a $`K`$-valued matrix $C$ by adding A’s columns in each hash bucket, weighting column $x$ by $u(x)$. The folded matrix has only $\mathrm{poly} (d)$ columns. We can choose the weights to retain $`\mathrm{rank}\,d`$ even when ordinary addition within the buckets would give zero.

The minor on $`h(p_{1}),\ldots,h(p_{d})`$ is a nonzero polynomial in $t$. Under $`t_{i}=Z^{2^{i}}`$ with zero-based indices its unique lowest power of $Z$ comes from the greedy basis.

Indeed, a nonzero determinant term in Cauchy–Binet uses a basis of A with one column per selected bucket. The exponent is the sum of its address indices. Its $`j`$-th index is at least $`p_{j}`$ for every $j$, so only the greedy basis attains the minimum sum. Its binary determinant equals one. Before the substitution the multivariate degree is at most nd. Some $t\in K^{n}$ therefore works by the polynomial root bound.

There is a deterministic choice in $\mathrm{poly} (N)$ time. Specialize one $`t_{i}`$ at a time to an element of $K$, keeping the remaining variables at the displayed powers of $Z$. The degree in $`t_{i}`$ is at most $d$, so some choice preserves a nonzero polynomial in $Z$. Each univariate test has degree at most $d(N-1)$ and can be made by exact arithmetic or by testing an extension field of polynomial size in $N$. The field multiplication hash can likewise be found by testing at most $N$ scalars.

The argument uses the minimum-weight basis to prevent cancellation in characteristic two. Related general rank-condensation constructions are described by [Forbes and Guruswami](https://arxiv.org/abs/1411.7455).

<a id="section-4"></a>

## 4. Store one field element per interval

Expand each of $`C`$’s short-address columns into $m$ binary columns using a fixed basis of $K$. The binary rank is $d$. A nonzero binary row relation would also be a row relation on $C$ over $K$. Traverse the short addresses in order, closing an interval when its columns increase the previous binary span by at least $k$ dimensions. Each interval gains at most $k+m-1$ dimensions. Permit a shorter final interval. The number $J$ of intervals satisfies $J\le d/k+1$.

Extend a binary basis by the new columns in each interval. One invertible binary row change $P$ sends the successive basis columns to unit vectors. The rows assigned to an interval vanish on all earlier intervals. Within their own interval their $`K`$-valued coefficient rows are independent over the binary field.

Use an extension $L$ of $K$ with binary degree $`\ell =\Theta ((\log_{2}d)^{4})`$. Set $`k=\ell -m-\lceil \log_{2}((d+1)(r+1))\rceil -3`$, so $\ell /k$ tends to one. On a short address $y$ use $`v(y)=\prod_{i:y_{i}=1} z_{i}`$ for one common $z\in L^{r}$. For row $i$ and interval $g$ let $`Q_{i}^{g}`$ be the sum over that interval of (PC$`)_{iy} v(y`$). On any diagonal block, every nonzero binary combination of its $`Q_{i}^{g}`$ is a nonzero polynomial of degree at most $r$. Independence supplies a nonzero coefficient, and each $y$ has its own squarefree monomial.

At most $J\cdot 2^{k+m}$ such polynomials must stay nonzero. Their total failure probability at random $z$ is at most $J\cdot 2^{k+m}r/2^{\ell}\lt 1$. An exhaustive search over at most $2^{O((\log n)^{5})}$ seeds is polynomial in $N$ for fixed asymptotic parameters.

For a fixed nonzero binary functional $\lambda$ on $L$, output

```math
T(x)=\lambda (u(x)v(h(x))H_{g(h(x))}).
```

The only syndrome-dependent data are the $J$ field elements $`H_{g}`$.

In each diagonal block the values $`Q_{i}^{g}`$ are binary independent in $L$. Multiplication followed by $\lambda$ is a nondegenerate pairing, since multiplication by a nonzero field element is bijective. The bits of $`H_{g}`$ therefore control all required bits in that block. Solve the blocks from last to first. Equivalently, use binary Gaussian elimination on the whole packed system with free variables set to zero. This defines a linear right inverse.

<a id="section-5"></a>

## 5. Count the gates and fingerprint the table

The fixed hash costs $O(nr)$ gates. Compute $u$ by $n$ conditional multiplications by fixed $`K`$-elements, using $O(nm^{2})$ binary gates. Computing $v$ and doing the final $`L`$-arithmetic takes a polynomial in $\log n$. Compare the short address with the $J-1$ interval endpoints and sum the comparison bits, costing $O(J(r+\log J))$. These costs are $o(d/\log d)$ in the stated range.

The memory contains $M=J\ell \le (1+o(1))d$ bits. To read its $\ell$ outputs, split the low $`2 \log_{2}\log_{2} M + O(1)`$ address bits from the high prefix. Partition the low minterms into groups of $`t=\lfloor \log_{2}M-5\log_{2}\log_{2}M\rfloor`$. In each group build every subset OR. For each output and active high prefix select one subset per group, OR the selections, AND with the high prefix, and OR the results. Pad the last prefix with zeros. The catalogs cost $o(M/\log M)$. The main term is $`(1+o(1))M/\log_{2} M`$, including the high- and low-prefix indicators. The archive gives the rounding.

For the lower bound, expand a $`g`$-gate circuit depth first from the output. Expand each gate on first visit and use its assigned name thereafter. The resulting binary tree has $g+1$ leaves. Each leaf names a variable, constant or gate in $`\log_{2}(n+g+2)`$ bits, rounded up. The shape, signs and gate operations cost $O(g+1)$ more bits. At $`g=(1-\varepsilon)d/\log_{2}d`$ this counts fewer than $2^{d}$ functions, while a rank-$`d`$ specification has exactly $2^{d}$ syndromes. This proves the worst-case leading constant for each matrix.

### 5.1 A succinct hard-table certificate

Interpret a table $F$ as the coefficient vector of $`P_{F}(Z)=\sum_{x\lt N} F(x)Z^{x}`$. Take a binary field with more than $`N\vert E_{s}\vert /\gamma`$ elements. For fixed hard $T$ each easy $F$ can collide at only $N-1$ or fewer evaluation points, by the nonzero polynomial $`P_{F}-P_{T}`$. A uniform point separates $T$ from every easy $F$ with probability at least $1-\gamma$. Its coordinates and the fingerprint each have $`(1+o(1))s \log_{2}s`$ bits for fixed $\gamma$. A prescribed point can be checked against $T$ in a single sequential pass.

Enumerating the easy outputs to test range membership costs $2^{O(s \log s)}\mathrm{poly} (N)$ time. Earlier bounds for partial tables with specified individual entries provide related context. [Andreev et al., §2](https://eccc.weizmann.ac.il/report/1996/055/revision/1/download/).

<a id="section-6"></a>

## 6. An easy distribution for every fixed measurement list

For a two-sided lower bound we need one distribution on easy tables that works for all measurement lists. For any fixed small $`\xi \gt 0`$ and $d$ of order $s \log s$, choose the first hash and the first field weights at random as in Section 3, now with $`2^{r} \gt d^{2}/\xi`$ and $`\vert K\vert \gt `$ nd$`/\xi`$. For any fixed rank-$`d`$ matrix the first folded matrix has full rank except with probability at most $2\xi$. The distribution is independent of that matrix.

Take a power of two $b$ giving $k=d/b$ between $(\log d)^{4}$ and $2(\log d)^{4}$. Hash the short addresses a second time to $b$ bins, using $`t`$-wise independent bin labels, where $`t=\lceil 10 \log_{2}(d/\xi)/\eta \rceil`$ and $`\eta =(\log_{2}d)^{-1/4}`$. A random degree-$`(t-1)`$ polynomial on the $`r`$-bit field followed by truncation supplies these labels. The second hash costs $\mathrm{polylog} (n)$ gates.

For the analysis select $d$ independent binary columns of the first folded matrix. Each short address contributes a weight $`w_{y} \le m`$ to this selection. With probability at least $1-\xi$ every bin gets at most $`K_{0}=\lceil (1+\eta)k\rceil`$ pivot bits. For one bin normalize the selected weights by $m$. Its total $S$ has mean $\mu =k/m$. The expected sum of ordered products on $t$ distinct cells is at most $\mu^{t}$ by $`t`$-wise independence. When $`S\gt t`$ this sum is at least $S(S-1)\cdots (S-t+1)$, since each item weighs at most one. At $S\ge (1+\eta)\mu$ the tail is at most $`[\mu /((1+\eta)\mu -t)]^{t}`$. Here $t\le \eta \mu /2$ for large $n$. Union over $b$ bins.

In each bin $g$ store two independent uniform field elements $`a_{g}, b_{g}`$. The table returns $`\lambda (u(x)b_{g}a_{g}^{y})`$ with $y=h(x)$. Only the short address $y$ is used as an exponent.

Choose the last field’s degree $\ell$ to be the smallest multiple of $m$ at least $`K_{0}/2+r+\tfrac{1}{2} \log_{2}b+\log_{2}(1/\xi)+3`$. The pooled memory is $2b\ell =(1+o(1))d$ bits. Field powering has only $r$ input exponent bits and polylogarithmic field degree. Thus every table in the distribution has ordinary size at most $`(1+o(1))d/\log_{2}d`$. The choices of pivots above enter only the proof of its distributional guarantee.

<a id="section-7"></a>

## 7. Why the parity answers look uniform

Condition on a good first-stage matrix and bin layout. Each nonzero binary combination of the $d$ measurements supplies a nonzero word on the selected $d$ pivots. If the word occupies $j$ bins, then in each occupied bin the corresponding field polynomial in $`a_{g}`$ has a nonzero coefficient and degree less than $2^{r}$. Averaging over the independent $`b_{g}`$ makes the expected sign zero unless that polynomial vanishes at $`a_{g}`$. The absolute bias of the parity is therefore at most $2^{j(r-\ell)}$.

There are at most $`\binom{b}{j}\cdot 2^{K_{0}j}`$ combinations using $j$ bins. The sum of squared biases is bounded by $`(1+2^{K_{0}+2r-2\ell})^{b}-1 \lt \xi^{2}`$. Parseval and Cauchy–Schwarz give total variation distance at most $\xi /2$ from the uniform syndrome. Including the exceptional choices gives distance at most $4\xi$. Smaller-rank lists follow by extending and projecting.

Set $`d=\lfloor c s \log_{2}s\rfloor`$ with any fixed $c\lt 1$. Every sampled table is easy, while a uniformly random table is hard with probability $1-o(1)$. For each fixed coin setting of a nonadaptive algorithm the two answer distributions are within $4\xi$, and averaging preserves the bound. Choosing $\xi$ small compared with the required acceptance gap rules out any such algorithm. Section 5 gives the matching upper bound.

### 7.1 A way to fill a residual syndrome space

Set $\ell$ instead to at least $`K_{0}+r+\log_{2}(b/\xi)+3`$, rounded to a multiple of $m$. Now the sum of absolute biases is below $\xi$. Conditional on the initial good parameters, the bias for one character equals the probability over the $`a_{g}`$ that the character annihilates every memory value $`b_{g}`$. By a union bound, except with probability $\xi$, no nonzero character annihilates that memory. The linear memory map then spans all $d$ syndrome bits. Adding the exceptional initial probabilities gives success at least $1-4\xi$ for each fixed system. Smaller-rank systems follow by extension.

The larger field yields size $`(2+o(1))d/\log_{2}d`$ for this stronger property. Sections 8–9 apply it only to a vanishing fraction of the original $d$ dimensions. This lets a decision procedure choose its parity queries adaptively while retaining the sharp leading constant in the lower bound.

The finite replay compares the exact syndrome distribution with the product of finite-field root counts on 280 Fourier coefficients. It separately verifies the load estimate’s moment identity on every quadratic hash on eight inputs.

<a id="section-8"></a>

## 8. Compress a bin with a short independent seed

Keep the successful first fold and balanced bins of Section 6. Choose a basis of $d$ binary columns for the analysis. At most $`q_{g}\le K_{0}`$ of them lie in bin $g$. The column indexed by a short address $y$ and a field coordinate $j$ records the $`j`$-th binary coefficient of that folded column. Together $z=(y,j)$ has $u=O(\log d)$ bits. Pad with zero columns at invalid coordinates and outside the bin.

For $`\varepsilon =1/\log_{2}d`$ and

```math
\ell =K_{0}+\lceil \log_{2}(4/\varepsilon)\rceil +1,
```

each bin chooses a binary matrix $S$ with $\ell$ columns from a short seed. For every fixed rank-$`q`$ system $B$ on its local coordinates, with $`q\le K_{0}`$, the compressed matrix BS still has $`\mathrm{rank}\,q`$ with probability at least $1-3\varepsilon$.

First hash $z$ to $p=O(\log \log d)$ bits using a random field multiplier, with $`2^{p}\gt K_{0}^{2}/\varepsilon`$. A bin’s $q$ greedy pivots collide with probability at most $\varepsilon$. Apply the weighted folding argument of Section 3 to the binary system $B$, using a field of degree $`m'=\lceil \log_{2}(2uK_{0}/\varepsilon)\rceil`$. The chance of losing rank at this step is at most $\varepsilon$. Expand each folded column in its binary basis. The resulting matrix has $`P=2^{p}m'=\mathrm{polylog}\,d`$ binary columns.

Share one fixed list of $L$ binary matrices of shape $P$ by $\ell$ across every bin. For any rank-$`q`$ matrix on these $P$ columns, a uniform random final matrix loses rank with probability at most $2^{q-\ell}\le \varepsilon /4$. Over $L$ independent choices the chance that more than $\varepsilon L$ fail is $\exp (-\Omega (\varepsilon L))$. There are at most $`(K_{0}+1)2^{K_{0}P}`$ systems. A list with $`L=O((K_{0}P+\log K_{0}+1)/\varepsilon)`$ thus works for every system. Its entire description has polylogarithmic length. A bin stores only an independent random index, its hash multiplier and its $u$ small-field weights, together costing $O(\log d \log \log d)$ bits.

For a given $z$, form $S(z)$ by summing the matrix rows indexed by its hash value and the nonzero coordinate bits of its local field weight. This implements exactly the binary fold followed by multiplication by the chosen list matrix. Give each bin a uniform $`\ell`$-bit word $`\beta_{g}`$. At address $x$ the preliminary table returns the sum, over $j$, of the $`j`$-th bit of the original weight $u(x)$ times $`\langle S_{g}(y,j),\beta_{g}\rangle`$. Its syndrome therefore has coefficient matrix $`[C_{g}S_{g}]_{g}`$, where $`C_{g}`$ contains the original binary columns in that bin.

One pooled lookup returns the seeds and $`\beta`$-word for the addressed bin. It contains $(1+o(1))d$ bits. The entire shared matrix list and the remaining per-input calculations cost polylogarithmically many gates. Thus every preliminary table costs at most $`(1+o(1))d/\log_{2}d`$ gates.

<a id="section-9"></a>

## 9. Cover every adaptive transcript

Maintain the selected basis of $d$ columns and visit the bins in order. At a bin $g$, temporarily set aside its $`q_{g}`$ original pivots. Quotient the syndrome space by the span of the other $`d-q_{g}`$ maintained columns. The original columns of $g \mathrm{span}$ that quotient. The quotient depends only on earlier bins’ random choices, so the independent local seed has the Section 8 guarantee.

If the compression spans the quotient, replace the $`q_{g}`$ pivots by that many compressed columns completing the maintained basis. Otherwise keep the original pivots in the basis and mark them. Conditional on the past, the expected number marked in this bin is at most $`3\varepsilon q_{g}`$. At the end all unmarked columns belong to the compressed matrix and are independent. The expected total marked is at most $3\varepsilon d$. With probability at least $1-3\sqrt{\varepsilon}$ the compressed rank is at least $d-d'$, for $d'=\lceil \sqrt{\varepsilon} d\rceil$.

Choose a second table independently using the larger-field construction of Section 7 at $`\mathrm{rank}\,d'`$. Conditional on the preliminary seeds, the quotient by their memory image is a fixed system of at most $d'$ rows. The second family spans it except with probability $4\xi$. Its gate cost is $`O(d'/\log_{2}d')=o(d/\log_{2}d)`$. XOR the two table outputs.

For each fixed rank-$`d`$ measurement matrix $A$, the combined memory spans every syndrome with probability at least $1-7\xi -3\sqrt{\varepsilon}$. Every realized table costs at most $`(1+o(1))d/\log_{2}d`$. On full rank, uniform memory gives every syndrome probability exactly $2^{-d}$.

Every feasible leaf of a deterministic adaptive parity-query tree is an affine flat. A leaf of $`\mathrm{rank}\,q\le d`$ inherits the same multiplicative lower bound for its probability relative to uniform, by extending the measurements to $`\mathrm{rank}\,d`$ and summing over refinements. Leaves are disjoint. Summing over all leaves that report “hard” and averaging the algorithm’s coins preserves this domination.

Take $`d=\lfloor c s \log_{2}s\rfloor`$ for any fixed $c\lt 1$, with $s=n^{2}$. Every generated table is easy, and a uniform table is hard with probability $1-o(1)$. An algorithm with worst-case two-sided error $e\lt 1/2$ must therefore satisfy $e\ge (1-7\xi -o(1))(1-e-o(1))$, impossible for a sufficiently small fixed $\xi$. The one-field-point upper bound in Section 5 proves equality to leading order.

The source archive gives the complete local matrix and bin-replacement argument, plus finite tests of the rank, the constructed table and the quotient distribution.

<a id="section-10"></a>

## 10. Recover a cover through an unknown decoder

Let $H$ be a graph on $N$ vertices with maximum degree $\Delta$. A public evaluator $E$ maps any $`N`$-bit input to one of $M=\mathrm{poly} (N)$ addresses. A hidden decoder gives $F=D\circ E$ with $F(0)=0$ and $`F(e_{u}+e_{v})=1`$ on every edge. Suppose $F$ has $s$ binary gates. The essential support $S$ has at most $s+1$ vertices and covers every edge. Write $P$ for vertices with $`F(e_{v})=1`$ and $J$ for the ignored vertices. Every neighbor of a vertex in $J$ belongs to $P$.

For fixed $\Delta$ and $`\varepsilon \gt 0`$, a randomized polynomial-time algorithm using only $H$ and $E$ returns a verified cover of size at most $s+1+\varepsilon N$ with probability at least $2/3$. Deterministic enumeration of its samples takes quasipolynomial time.

On a small vertex set $B$ enumerate all candidate subsets A for which some address labelling gives zero on supports disjoint from A and one on supports meeting A exactly once. Opposite prescribed values must have different public addresses. This criterion is computable in $2^{O(\vert B\vert)}\mathrm{poly} (N)$ time. On $B$ contained in $P\cup J$, the actual $`P`$-trace is a candidate. The VC dimension is at most $`d=\lfloor \log_{2}M\rfloor`$. Indeed, if every subset of a vertex set is realized, each singleton’s decoder recovers that coordinate on the entire subcube. The public map must be injective there.

Connect candidates differing at one vertex. Every induced subgraph has average degree at most $2d$ by the one-inclusion edge bound. Orient edges by removing minimum-degree vertices, using deterministic tie breaks. For one withheld label, predict toward the head if two candidates match the given labels. For a fixed true trace at most $2d$ positions can produce a leave-one-out error. [Haussler, Littlestone and Warmuth](https://doi.org/10.1006/inco.1994.1097).

Sample $m=O((\Delta +1)(d+1)/\varepsilon)$ distinct vertices. Try all ternary labellings as positive, ignored or unconstrained. Under the correct guess the retained training points are a uniform subset of $P\cup J$ given their count. The expected number of errors on $P\cup J$ is at most $2d(N+1)/(m+1)$ by the hypergeometric identity in the archive. Add both endpoints of every edge missed by the predicted positives. An added ignored vertex has a missed neighbor in $P$. The size is at most $\vert S\vert$ plus the false positives in $J$ plus $\Delta$ times the false negatives in $P$. Markov’s bound and choosing the smallest verified cover finish the proof.

<a id="section-11"></a>

## 11. Which encoders permit deterministic recovery?

For the monograph’s twice-subdivided cubic graphs, $N=4n$ for an $`n`$-vertex core. The preceding algorithm converts allowance cN into a genuine core independent set within $(4c+\varepsilon)n$ of optimum. Try all budgets and project the best repaired cover. The published cubic gap therefore imposes the one-bit lower coefficient $`\delta_{3}/8`$, about 0.129%, on all polynomial-range sketches if NP differs from RP. Deterministic quasipolynomial enumeration gives the same consequence if NP is outside QP. The coefficient is independent of the polynomial range exponent. [Cubic independent-set gap, Theorem 3.6](https://pure.port.ac.uk/ws/portalfiles/portal/1741272/siam_final.pdf).

### 11.1 Additive encoders

Suppose the address is a subset sum in a known finite abelian group $G$ of polynomial size, with an arbitrary decoder. Let $\mu$ be the law of the sum of a random subset of ignored columns. Its support and its translate by a positive-singleton column are disjoint. Sample a character $\chi$ with probability proportional to $\vert \mu ̂(\chi)\vert^{2}$. Orthogonality then gives zero expected real part on each positive column. Such a column is detected by $`\mathrm{Re}\,\chi \le 1/2`$ with probability at least $1/3$.

For the ignored columns, the squared Fourier magnitude is the product of $`(1+\mathrm{Re}\,\chi)/2`$. The entropy bound on the normalized squared magnitudes, together with the trivial character of weight one, shows that at most $4 \ln \vert G\vert$ ignored columns are detected in expectation. With $t$ independent characters take the union of detections. Some choice yields a repaired cover of size at most $\vert S\vert +4t \ln \vert G\vert +\Delta (2/3)^{t}\vert P\vert$. Enumerate every character $`t`$-tuple for constant $t$. The resulting deterministic allowance can approach the one-bit allowance arbitrarily closely. Conversely the cover can be encoded by the OR of a constant number of parity color classes on these bounded-degree graphs.

### 11.2 Monotone fitting functions

There is exact deterministic recovery when every input containing an edge is positive, as happens for monotone $F$. Store one independent set per observed address. Beginning with the empty set, try all independent one-vertex extensions and replace a representative only on a strict size improvement or at a new address. After at most $M(N+1)$ improvements no extension increases a stored size. For a representative having a zero address, adjoining an ignored vertex preserves its zero label and thus its independence. The largest zero-address representative must therefore have at least $\vert J\vert$ vertices. The algorithm returns the complement of the largest stored independent set without knowing any decoder bits.

The archive also gives exact recovery for union-preserving public encoders and for hidden functions of bounded Fourier dimension, using collision differences to recover their period quotient.

<a id="section-12"></a>

## 12. Read-once supports from ternary coefficients

At gate count $\tau (H)-1$ the hidden support is a minimum cover and the input–gate wiring is a tree. Every support singleton has positive output because its vertex has a neighbor outside that minimum cover. Normalize each wire by its value at zero. A gate has values 0,1,1 at inputs 00,10,01, respectively, because each child’s singleton can change the final output. Hence all gates are OR or XOR. The next argument applies to any such read-once formula on its essential variables.

Let $`c_{T}`$ be the coefficient of the nonempty squarefree monomial indexed by $T$ in the unique multilinear real polynomial of $F$. For any $T$ containing an ignored vertex it vanishes. For $T$ contained in the support, set other variables to zero and prune zero children in the read-once tree. At each joining node the top coefficient multiplies by $-1$ for OR or by $-2$ for XOR. Thus $`c_{T}^{2}`$ modulo three is exactly the indicator that $T$ is contained in $S$.

From the public evaluations on subsets of $T$, inclusion–exclusion gives a known linear form in the decoder bits equal to $`c_{T}`$ modulo three. Its square lies in the space of the $M^{2}$ ordered products of decoder bits. For the empty subset use the square of the known-positive label on any edge. The same vector of unknown products works for every queried test.

### 12.1 Keep the whole candidate list polynomial

For $k$ distinct binary points construct $k$ squarefree monomials whose incidence matrix on those points is nonsingular, over any field, and whose degrees are at most $`\log_{2}k`$. Split the last coordinate. Recursively use the union of the two projected sets, then use the intersection multiplied by the last coordinate. Subtract the two values on each doubled point to obtain independence. The recursive basis is monotone under inclusion of point sets and is downward closed. Since it has $k$ members, the degree bound follows.

Merge coordinate blocks in a binary tree. Form every union of candidate supports from the two children. If each list has at most $M^{2}$ members this gives $k\le M^{4}$ distinct tentative supports. Use their separating monomials as tests. Each needs at most $k$ public evaluations. Retain just the incidence signatures in the ternary column space of the decoder-product features. The tentative signatures are independent, so at most $M^{2}$ survive. The true support survives by the coefficient identity. At the root take the smallest candidate cover after direct edge verification.

For a signed read-once witness with support size within a constant of $\tau$ on a bounded-degree graph, only constantly many essential variables can have zero singleton coefficient. Guess them, pin them to zero, recover the remaining support, restore the guessed vertices and verify the cover. The archived checks test the coefficient identity on 6,396 nonempty subsets and independently check 156 separating bases.

<a id="section-13"></a>

## 13. A sharp obstruction for polynomial images

Let $V$ be the set of common solutions of binary affine-product equations $`a_{i}(x)b_{i}(x)=0`$. A degree-$`D`$ polynomial source is $F(U)$, where $U$ is uniform on any number of independent bits and each output coordinate of $F$ has degree at most $D$. Its min-entropy $h$ means no output point has probability greater than $2^{-h}$.

For every fixed positive degree $D$ and fixed $`\varepsilon \gt 0`$, there are sets $V$ of support entropy at least $`(\log_{2}(3/2)-\varepsilon)n`$ that capture at most $2^{-\Omega (h)}$ of every sufficiently high-entropy degree-$`D`$ source. The constants depend on $D$ and $\varepsilon$. The equations can be constructed in $2^{O(n)}$ time with those parameters fixed.

Use $t=\lceil (1+\delta)n\rceil$ random affine products with a small fixed rational $`\delta \gt 0`$. These fit the monograph’s full weighted budget. The expected number of surviving points is $2^{n}(3/4)^{t}$. We remove all sufficiently large fixed-dimensional affine flats and finitely many types of polynomial images with independent highest-degree coefficients. Avoiding those witnesses controls all input lengths.

Conversely the monograph’s affine-cover theorem gives a $`b`$-dimensional affine flat whenever $`\vert V\vert \gt (3/2)^{n}(4/3)^{b-1}`$. An affine source is available at every positive degree bound. Thus for any prescribed $h(n)\to \infty$ with $h=o(n)$, the supremal support-entropy rate for avoiding these sources, even up to vanishing captured mass, is exactly **$`\log_{2}(3/2)`$**.

### 13.1 Reduce an arbitrary polynomial image to a finite witness

For degree $e\ge 2$ the $`e`$-fold additive derivative of a degree-$`e`$ map is an alternating multilinear map. On any basis its distinct $`e`$-subsets give the top coefficients. Color each $`s`$-subset of basis vectors by all linear relations among its $\binom{s}{e}$ coefficients, in their ordered positions. A large enough finite hypergraph Ramsey number gives a homogeneous collection of any prescribed constant size. [Ramsey, On a Problem of Formal Logic](https://doi.org/10.1112/plms/s2-30.1.264).

If the relation space is zero, there is an $`s`$-dimensional restriction with all top coefficients independent. Otherwise fix a nonzero relation and one contributing $`e`$-subset. At those $e$ positions vary between two separated basis axes and sum the $2^{e}$ relations. Terms omitting any varied position cancel. The derivative on the $e$ pair-sums is zero. Leave enough intervening axes to carry this out on every $e$ of any prescribed number of pairs. Their span reduces the polynomial degree. Induct to degree one, retaining injectivity on restrictions.

<a id="section-14"></a>

## 14. Why every high-entropy source has small capture

Fix a parameter count $s$ for a degree-$`e`$ witness. Set $H=\binom{s}{e}$, and let $B$ be the number of monomials of lower degree. Each random ambient affine form pulls back to a uniform polynomial in a linear space of dimension at least $H$, since the top coefficients of the vector-valued map are independent.

There are at most $2^{1+JB}$ scalar degree-$`e`$ polynomials of absolute bias at least $1/3$, for a fixed odd $J$ depending only on $e$. In sign notation, multiply the derivative $g(x)g(x+y)$ by the sign of the mean. Its expectation at every $x$ is $g(x)\vert E g\vert$. A majority of enough random derivatives has error below $2^{-e-1}$ on average, hence some fixed list does. Degree-$`e`$ polynomials have pairwise relative distance at least $2^{-e}$, so the list specifies at most one. Each derivative has degree at most $e-1$.

If a random product $pq$ vanishes on the whole image, at least one of $p,q,p+q$ has absolute bias at least $1/3$, by expanding the indicator of $p=q=1$. The chance is at most $2^{3+JB-H}$. There are at most $2^{n(H+B)}$ parametrizations. Choose $s$ large enough that $\delta H$ dominates the fixed multiple of $B$. Then the expected number surviving all $t$ tests is at most $2^{-n}$. The affine case follows directly by counting the three ways two affine forms can have zero product. The volume indicators on distinct points are pairwise independent. Conditional expectations of the forbidden count and the squared volume deviation give deterministic construction time $2^{O(n)}$, with a constant depending on the fixed parameters.

The Ramsey induction supplies a constant $k$ such that a contained injective polynomial image on $k$ inputs contains a forbidden witness. If the preimage of $V$ under $F$ has density $p$, all points of a random affine $`k`$-cube lie there with probability at least $p^{2^{k}}$, by repeated conditioning and convexity. Any two distinct cube positions are independent uniform points, so their $`F`$-values agree with probability at most $2^{-h}$. A union bound gives $p^{2^{k}} \le \binom{2^{k}}{2}\cdot 2^{-h}$. This yields the capture estimate, also for mixtures whose components each have the given entropy.

For degree two the archive gives a smaller explicit $k$ through an alternating-bilinear derivative argument and a classification of quadratic annihilators of polar rank at least six. For higher fixed degree the constants can be very large. This is an obstruction to representing the varieties by high-entropy polynomial images. A uniform polynomial-time dispersing bit on all the varieties at sublinear entropy is still open.

<a id="section-15"></a>

## 15. A more efficient restriction for dependent ANDs

In XOR–AND circuits allow arbitrary affine combinations for free and count binary products. Suppose a product $y=A(x)B(x)$, after previous substitutions, feeds the affine input $C(x)+y$ of a subsequent product. For a uniform bit $\sigma$ impose $A(x)B(x)+C(x)+\sigma =0$. The producer becomes affine and the chosen consumer input becomes constant. One rank-two equation linearizes both gates, and any fixed original assignment survives with probability one half.

Across a block of $r$ independent producers and $r$ consumers, suppose one chosen input from each consumer has affine coefficient matrix $M$ on the producers and $M$ is invertible. Fix these $r$ chosen inputs to random bits. Solving $M$ gives affine replacements for all producers. Enforce their $r$ product equations and the consumers become affine. This costs $r$ constraints and preserves each assignment with probability $2^{-r}$. The block must be scheduled so the chosen inputs contain no unresolved earlier consumer output.

Compared to paying for two independent marked products at the same saved-equation count, each usable producer$`/`$consumer pair gains one bit in the lower bound on monochromatic log-volume. In the fully paired regime this yields an asymptotic multiplicative-complexity obstruction of **$`2.302108\ldots n`$** at the monograph’s full budget. The earlier research note gives $2.136736\ldots n$ for general circuits. The stronger number here requires the stated dependency structure.

### 15.1 What the replay checks

The parity compiler checks actual signed binary gate lists against all 1,728 rows of its small examples and retargets fixed linear families across 76 right-hand sides. It checks all 10,795 rank-two projections at a small three-variable cutoff and tests 7,680 bits of pooled multi-output lookup. The randomized proof has a separate exact Fourier and hash-moment check.

For the wide sketch proof the replay checks local concept classes, graph repairs, ternary coefficients and separating matrices. The source-image programs check fixed-degree tensor cancellations and signed derivative identities, along with the more specific quadratic classifications. Circuit certificates are also tested directly on small XOR–AND networks. The proofs, rather than extrapolation from finite inputs, establish all stated asymptotic bounds.

The gate construction answers the linear specification question. A reduction that writes a particular truth table can still exploit nonlinear structure. For the broader ordinary MCSP hardness question the published conditional nonadaptive reduction uses quasipolynomial time. [Hirahara and Ilango, FOCS 2025](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf).

<a id="section-16"></a>

## 16. How the gate budget changes the answer

### 16.1 From polynomially many constraints up to a full table

For any fixed $`\delta \gt 0`$ the synthesis bound $`(1+o(1))d/\log_{2}d`$ holds throughout $n^{1+\delta}\le d\le 2^{n}$. Use the identity if the first hash would require more than $n$ address bits. Now $r,m=O(\log d)$ and the first arithmetic costs $O(n(\log d)^{2})$. Since $d/(\log d)^{3}$ grows with $d$ and already dominates $n$ at the lower endpoint, these gates are uniformly lower order. The rest of the arithmetic costs $`\mathrm{polylog}\,d`$, and the interval and memory estimates from Sections 4–5 apply as written. At $d=2^{n}$ this gives the classical $2^{n}/n$ leading worst-case size.

At large $d$, the field construction can find its two sets of weights by random trials and exact rank tests. Each step has constant success probability. Construct the large field by a quadratic tower, finding a trace-one basis element by repeated squaring. Its degree is $O((\log d)^{4})$, and all rank tests are polynomial in the explicit table length. This gives an expected polynomial-time route. Section 21 gives a deterministic polynomial-time alternative at every rank in the theorem.

### 16.2 Other cutoffs for ordinary MCSP

For any fixed $`\delta,\rho \gt 0`$ take a gate budget $s\ge n^{1+\delta}$ with $`s \log_{2}s\le (1-\rho)2^{n}`$. The sharp table-specific and randomized adaptive parity bounds remain $`(1+o(1))s \log_{2}s`$. The constructions in Sections 6–9 have overhead polynomial in $\log d$ plus $O(n(\log d)^{2})$, and their residual dimension $d/\sqrt{\log d}$ is still superlinear in $n$. The compact count leaves $`\log_{2}\vert E_{s}\vert \le (1-\rho /2)2^{n}`$ for all sufficiently large $n$, so a uniformly random table is still hard with overwhelming probability.

At the smaller budget $0\le s\le n-2$, consider the XOR of at least $s+2$ input variables. Its exact table-specific certificate rank is **$`s+2`$**.

For the upper bound compare $T(0)$ with $`T(e_{i})`$ along $s+2$ active coordinates. Every agreeing table depends on all those variables and needs at least $s+1$ gates. Conversely take any $q\le s+1$ parity measurements. The syndrome of the target belongs to the binary span of the syndromes of the coordinate functions. At most $q$ basis columns suffice to represent it. XOR those coordinates using at most $\max (0,q-1)$ gates. This easy function agrees with all $q$ measurements. A free output sign covers a complemented target as well.

<a id="section-17"></a>

## 17. An interactive proof with two table parities

An unbounded prover can establish $`C(T)\gt s`$ with perfect completeness and soundness error below $1/3$. The verifier needs two binary linear measurements of $T$ and $\mathrm{poly} (n,s)$ communication. Each parity has a succinct description and both can be computed in the same pass over an explicit table.

Encode a candidate size-$`s`$ circuit as a polynomial-length bit string $c$, padding shorter circuits and specifying its output wire. Let Valid$`(c)`$ check the code. Let Trace$`(c,x,w)`$ check every gate value and output bit $`w_{\mathrm{out}}`$ in a claimed computation on $x$. These predicates have polynomial-size Boolean formulas. For example, for each gate reference enumerate its possible earlier sources, test the index and use the input or trace bit specified by that index.

Hardness says that for every $c$ there exist $x,w$ such that either $c$ is invalid or Trace$`(c,x,w)`$ holds and $T(x)$ differs from $`w_{\mathrm{out}}`$. The formula contains a single table atom. Over a binary extension field replace AND with multiplication, OR with $a+b-ab$, NOT with $1-a$ and XOR with addition. Replace the table atom by its multilinear extension, evaluated as a weighted sum of table entries.

At an address tuple $r$ the weight of Boolean row $z$ is $`\chi_{z}(r)=\prod_{i:z_{i}=1} r_{i} \cdot \prod_{i:z_{i}=0}(1-r_{i})`$. Write $`\widetilde{T}(r)=\sum_{z} T(z)\chi_{z}(r)`$. At Boolean addresses only the selected weight is one. The matrix of the quantified formula becomes a polynomial $P$ of known degree $D=\mathrm{poly} (n,s)$. With one claimed field value for $\widetilde{T}(r), P$ can be evaluated directly at any point.

### 17.1 Keep every univariate check short

First multilinearize every variable by replacing the polynomial along that variable with the line through its values at 0 and 1. Then eliminate the innermost variable. The universal operator multiplies the two endpoint values, and the existential operator computes their OR. Multilinearize every surviving variable after each quantifier. These steps preserve Boolean truth. If there are $q$ individual quantified bits, the expression has $J=q(q+1)/2+q$ operators. Each intermediate individual degree is at most $\max (D,2)$. The final expression is one field element, which is one exactly for a hard table.

This is the degree-reduction arithmetization of a quantified Boolean formula. [Shen, IP = PSPACE: Simplified Proof](https://www.lirmm.fr/~ashen/mathtext/ip/1992/ip-pspace-simplified.pdf).

<a id="section-18"></a>

## 18. Why the two checks suffice

Trace the expression backwards from the claimed final value one. At an operator in coordinate $i$ the prover sends a degree-at-most-$`D`$ univariate polynomial $g$ for its child, with the other coordinates fixed at the current point. The verifier checks the claimed parent value against the prescribed combination of $g(0)$ and $g(1)$. For a multilinearization that combination is the line’s value at the current coordinate.

If the local check passes, the verifier samples a fresh uniform field point a and continues with the child value $g(a)$. Whenever the parent claim is false, a polynomial that passes the local check must differ from the actual child restriction. The probability that the two agree at a is at most $D/\vert F\vert$. Summing over the $J$ steps bounds the chance of losing a false claim by $JD/\vert F\vert$.

At the bottom the prover commits to a field value $v$ for $\widetilde{T}(r)$. Evaluate the public formula using $v$. Then compare two independent random binary coordinates of $v$ against the two actual table parities with weights $`\lambda_{j}(\chi_{z}(r))`$.

A false $v$ passes both comparisons with probability $1/4$, because each $`\lambda_{j}`$ is a fresh uniform binary linear functional on the field. If $v$ is correct, a false bottom claim fails the direct formula check. Take $`\vert F\vert \gt 16JD`$, increasing $D$ to at least two. Total soundness error is at most $1/16+1/4=5/16$. An honest prover with a hard table passes with certainty.

The final address tuple is determined solely by the verifier’s field challenges and the fixed operator order. The verifier can privately sample these challenges and both functionals in advance, compute the two parities in one pass, and reveal challenges only as the protocol requires. The verifier keeps the final functionals, the two measurement masks and their answers private until the prover commits to $v$. Each row weight costs $\mathrm{poly} (n,s)$ work. Reading the explicit table takes $2^{n}\mathrm{poly} (n,s)$ time.

For $s=n^{2}$ the unassisted decision problem needs $`(1+o(1))s \log_{2}s`$ parities. Polynomial interaction brings this down to two for verifying a claim of hardness. A short noninteractive proof with efficient deterministic verification for every hard table is still open.

The replay checks arithmetic transitions for all 16 two-input tables at gate budget zero and exhausts the binary fingerprint tests over an eight-element field. The general soundness bound uses the polynomial root argument above.

<a id="section-19"></a>

## 19. One table parity cannot give the same guarantee

Continue to count only binary parity measurements of $T$, with no additional access to the table. Allow measurements to depend on the prover’s messages and every previous answer. At the quadratic gate budget a single measurement cannot give perfect completeness and soundness error $1/3$, even with unlimited interaction.

More generally, with any fixed $k$ measurements and perfect completeness, the optimal worst-case soundness error is $2^{-k}+o(1)$. Thus the two measurements used in Section 18 are optimal at soundness $1/3$ for all sufficiently large $n$.

### 19.1 An easy distribution meeting every short transcript

Choose a field $K$ with $`\vert K\vert \gt n^{2}`$ and binary degree $O(\log n)$. Fix a nonzero binary linear functional $\lambda$. Choose independent uniform elements $`t_{1},\ldots,t_{n},\beta`$. Use the table $`U(x)=\lambda (\beta \prod_{i:x_{i}=1}t_{i})`$. Each realized table has $O(n \log^{2}n)$ gates by conditional multiplication by fixed field elements. Thus it is easy for all sufficiently large $n$.

Take any nonzero parity mask a on table entries. The polynomial $`\sum_{x}a_{x}\prod_{i:x_{i}=1}t_{i}`$ is nonzero because distinct $x$ give distinct squarefree monomials. Its total degree is at most $n$. Averaging the character of the parity over $\beta$ gives zero unless this polynomial vanishes. Its absolute bias is therefore at most $n/\vert K\vert \lt 1/n$. Fourier inversion gives mass at least $2^{-r}-1/n$ to each given affine flat of codimension $r$.

### 19.2 Simulate the prover for a hard table

Fix a hard table $T$ and one honest prover strategy for $T$. On an easy input, a cheating prover can simulate this strategy. Fix both parties’ coins. The genuine transcript for $T$ imposes at most $k$ independent parity equalities. Any easy table in that same affine flat gives the identical transcript, including all later probe choices. Perfect completeness makes that transcript accepting. Average over the coins and the easy distribution. Some fixed easy table is accepted with probability at least $2^{-k}-1/n$.

Conversely, the protocol in Section 18 can use $k$ independent final functionals and a field with $`\vert F\vert \gt nJD`$. Its error is at most $2^{-k}+1/n$ and its honest prover always succeeds. The communication is polynomial in $n$ for $s=n^{2}$. The finite replay also checks the easy distribution’s Fourier bound directly for all nonzero two-input table masks.

<a id="section-20"></a>

## 20. How long must a single static proof be?

At $s=n^{2}$, fix any $k\ge 1$ parity queries. With perfect completeness and error $2^{-k}$, the optimal length of a proof given before the verifier draws its coins is **$`(1+o(1))s \log_{2}s`$ bits** when verifier computation is unrestricted. This includes two queries at error $1/4$.

### 20.1 One proof must survive repeated tests

Let $L$ be the proof length, $c$ the completeness, and $0\lt e\lt c$ the soundness. Fix $0\lt \alpha \lt 1$ and put $`d=\lfloor \alpha s \log_{2}s\rfloor`$. By Section 9 there is one distribution on easy inputs that puts at least $p$ times uniform mass on each affine flat of codimension at most $d$, for some fixed $`p\gt 0`$.

Choose a uniform $`L`$-bit proof. Test it $R=\lfloor d/k\rfloor$ times with independent coins and accept only if all repetitions succeed. On a uniform table the probability of acceptance is at least $(1-o(1))2^{-L}c^{R}$, since almost all tables are hard and each hard table has a valid proof. On each easy table it is at most $e^{R}$. For fixed proof and coins, the accepting leaves are disjoint flats at depth at most $d$. Summing their domination bounds and averaging gives $`L\ge R \log_{2}(c/e)-O(1)`$. Setting $c=1$ and $e=2^{-k}$, then taking $\alpha$ toward one, gives the claimed lower bound.

### 20.2 A short index selects a common fingerprint

Put $N=2^{n}$ and choose a binary field of degree $m$ with $`2^{m}\gt 4N\vert E_{s}\vert`$, using the compact count from Section 5. For each particular hard table, at most a quarter of the field points collide with any easy table’s polynomial evaluation. A list of $N+1$ independently sampled points misses that table with probability at most $4^{-(N+1)}$. Union over all $2^{N}$ tables. There is one fixed list with a separating point for every hard table.

The proof gives the list index and the claimed field value $v$, using at most $`n+1+m=(1+o(1))s \log_{2}s`$ bits. Check that $v$ is outside the easy range at this point. Compare $k$ independent random binary coordinates of $v$ with the corresponding $k$ actual table parities. A false value passes with probability $2^{-k}$. An honest separating value always passes.

A uniform unbounded verifier can find the first suitable list by exhaustive search. Alternatively its $O(Nm)$ bits can be public advice. Even given the list, the range check here enumerates small circuits. Efficient static verification for all hard tables is still open.

<a id="section-21"></a>

## 21. A deterministic compiler for dense systems

Use the first hash and weights from Section 3, then the consecutive intervals and single binary row transformation from Section 4. Write $`k=\lceil (\log_{2}(d+2))^{4}\rceil, m`$ for the global field degree, and $K=k+m-1$. Each interval $g$ contributes $`q_{g}\le K`$ independent diagonal rows on binary coordinates $(y,j)$, where $j$ indexes a field bit. They vanish on earlier intervals. Pad coordinates outside the current interval with zeros.

Each local coordinate has $u=O(\log d)$ bits. Apply the deterministic first-fold method again to that local binary system, using $O(\log \log d)$ hash bits and a field of $O(\log \log d)$ binary degree. The pivot search and the univariate determinant tests are polynomial in $2^{u}=\mathrm{poly} (d)$. Expand the folded entries in binary. Each resulting diagonal row space $`V_{g}`$ is still $`q_{g}`$-dimensional, and its new ambient dimension $P$ is only $`\mathrm{polylog}\,d`$. The local multiplier and field weights need $O(\log d \log \log d)$ bits per interval.

One shared binary matrix $R$ of shape $P$ by $\ell$, where $`\ell =K+\lceil \log_{2}(2J+2)\rceil`$ for $J$ intervals, is injective on every known $`V_{g}`$. It can be constructed in deterministic polynomial time.

For random $R$ the expected number of surviving pairs $(g,v)$, with nonzero $`v\in V_{g}`$ and $vR=0$, is at most $J\cdot 2^{K-\ell}\lt 1$. Construct $R$ column by column. Let $`W_{g}`$ be the subspace annihilating the completed columns. Given a partly fixed column, let $`U_{g}`$ consist of vectors in $`W_{g}`$ supported on the fixed coordinates. Let $`U_{0}`$ be its subspace orthogonal to the prescribed bits. The conditional expected number of nonzero survivors of this column in group $g$ is $`(2^{\dim W}-2^{\dim U})/2+2^{\dim U_{0}}-1`$. The remaining columns contribute the same positive factor. Binary elimination computes all three dimensions. Choose each next bit so the total expectation does not increase. The final nonnegative integer is zero.

At each local address combine the appropriate rows of $R$ using its local weight bits as in Section 8. The compressed diagonal blocks retain their rank and the earlier-interval zeros persist. One $`\ell`$-bit word per interval therefore supplies every syndrome. Solve the block system with free coordinates zero for a linear right inverse. The gate cost for the common $R$ and all local calculations is $`\mathrm{polylog}\,d`$. One pooled lookup contains $(1+o(1))d$ bits, including interval seeds. The leading gate count remains $`d/\log_{2}d`$. All compilation steps are now deterministic and polynomial in $2^{n}$.

The archived compiler emits signed two-input gates for any prescribed syndrome. Five test systems gave 282 circuits and 8,580 address checks against the formula above. A second checker evaluated another 72 gate lists one address at a time and verified the original parities and additivity of the right inverse.
