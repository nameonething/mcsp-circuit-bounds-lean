<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 5 · [Page 3 →](page-3.md)

# Part 6. Quadratic varieties, finite witnesses and explicit extraction

<!-- navigation:end -->

<a id="quad-sumset-obstruction"></a>

### 6.6  A sumset extractor can be constant on an exponentially large rank-two variety

Xin Li's explicit one-bit extractor works on the XOR of two independent $`n`$-bit sources of min-entropy $`C\log_2 n`$. The gate-elimination question asks for both colors on large solution sets of equations $ab+c=0$, with $a,b,c$ affine. The gap between these statements persists even for functions with a known $4n-O(\log n)$ ordinary circuit lower bound. [Li, Theorem 1.7](https://arxiv.org/pdf/2303.06802) · [Mishra and Santhanam, revision 1, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

**Proposition.** There is a uniform polynomial-time family $`F_n`$ with the following properties for all sufficiently large $n$.

1. On the XOR of any two independent $`n`$-bit sources, each of min-entropy at least $`C\log_2 n`$, the output has statistical distance at most $1/10+o(1)$ from a fair bit.
2. $`F_n`$ is zero on an explicitly described set $`S_n`$ of $2^{\lfloor n/12\rfloor}$ points defined by at most $n$ rank-two equations. This is within the gate-elimination budget $\lceil(102n+50)/50\rceil$.
3. Its ordinary circuit size is at least $4n-O(\log n)$. Changing any polynomial number of its truth-table rows preserves the same leading lower bound.

Thus the sumset guarantee and a strong unrestricted circuit lower bound can both hold for an explicit bit which fails the target quadratic disperser predicate. The proposition makes no assertion about Li's original bit on the displayed variety. It establishes that a proof using only the sumset guarantee, interpreted as a black-box property of the output function, cannot give the full quadratic conclusion.


<a id="quad-sumset-obstruction--a-bound-on-the-probability-of-hitting-a-sidon-set"></a>

#### A bound on the probability of hitting a Sidon set

Let $`S\subseteq\mathbb F_2^n`$ contain no four distinct elements with XOR zero. For each nonzero $d$, there is at most one unordered pair of elements of $S$ with difference $d$. Hence $|S\cap(S+d)|\le2$. Such sets are called Sidon sets in this group.

Let $X,Y$ be independent with all point masses at most $1/K$. For $`p=\Pr[X+Y\in S]`$, and an independent copy $X'$ of $X$, Jensen's inequality applied after conditioning on $Y$ gives

```math
p^2\le \Pr[X+Y\in S,\ X'+Y\in S]\le \frac{p}{K}+\frac{2}{K}.
```

For the diagonal term $X=X'$, each summand has a squared point mass for $X$, bounded by its point mass divided by $K$. For $X\ne X'$, at most two values of $Y$ meet both tests, by the difference bound. In particular $p\le\sqrt{3/K}$. Flipping a bit function on any subset of $S$ changes its output probability by at most this amount on every such source. The same bound holds for any mixture of those source distributions. This argument uses independence and allows repeated representations of the same XOR.


<a id="quad-sumset-obstruction--an-explicit-variety-small-in-every-such-source"></a>

#### An explicit variety small in every such source

For completeness, here is a uniform construction of the tested set. Put $m=\lfloor n/12\rfloor$. Choose $`d=\lceil\log_2(3m+1)\rceil`$ and model $`x\in\mathbb F_2^m`$ as a list of $k=\lceil m/d\rceil$ coefficients of a polynomial $`P_x(T)`$ over $`\mathbb F_{2^d}`$, padding only the final coefficient. Choose $3(k-1)+1$ distinct field elements. For independent binary inputs $a,b$, the three nonzero polynomials $`P_a,P_b,P_a+P_b`$ have total degree at most $3(k-1)$. At some selected evaluation point $`P_a`$ and $`P_b`$ are distinct and nonzero, hence linearly independent as binary vectors in dimension $d$.

In this inner $`d`$-dimensional binary space choose pairs of linear forms greedily. For each independent pair of vectors, a uniformly random pair of forms has an invertible $`2`$-by-$`2`$ evaluation matrix with probability $6/16$. Greedily cover at least this fraction of the remaining pairs each step. At most $3d$ steps suffice since $2^{2d}(5/8)^{3d}\lt 1$. Enumerating pairs of forms and vectors takes polynomial time in $2^d=O(m)$, and a field basis can be built in this time by polynomial trial division. Compose the inner forms with evaluations to obtain $R\le 3d(3(k-1)+1)\le9m+3d$ binary pairs $`(L_i,M_i)`$. Every pair of independent directions is detected by at least one of their $`2`$-by-$`2`$ determinants.

The variety is the graph $`y_i=L_i(x)M_i(x)`$, followed by zero padding to $n$ coordinates. For large $n$, $m+R\le n$. There are $R$ product equations and $n-m-R$ affine zero equations, hence $n-m$ equations in all. Every $x$ gives a unique point. Four distinct graph points summing to zero would project to an affine plane in the $x$ coordinates, since the projection on the graph is injective. The second difference of every $`L_iM_i`$ in its two independent directions would vanish. This contradicts the determinant property. This explicit graph and its construction also appear in the preceding package. [Earlier construction and finite checks](page-1.md#quad-structured-extractors)


<a id="quad-sumset-obstruction--the-modified-bit-and-its-circuit-cost"></a>

#### The modified bit and its circuit cost

Define $`F_n`$ to output zero on this graph and Li's sumset-extractor bit elsewhere. Both tests are uniform and polynomial time. On the finitely many small $n$ for which the construction does not fit, use Li's bit alone. Choose the constant $C$ required by Li for error $1/10$. The change in error is at most $`\sqrt{3}\,2^{-\lceil C\log_2 n\rceil/2}`$ at that entropy. Rounding an entropy promise by one bit only changes the constant in this estimate. This proves the first two assertions.

The uniform distribution on any affine flat of dimension $`k\ge C\log_2 n`$ is itself the sum of two independent uniform variables on that flat and its underlying linear subspace, each of min-entropy $k$. Thus each color of $`F_n`$ occupies at least a third of every such flat for large $n$. For an edit budget $n^a$ with any fixed $a\ge0$, choose $`k=O_a(\log n)`$ with $`k\ge C\log_2 n`$ and $`2^k/3\gt n^a`$. Each edited function still takes both colors on every $`k`$-flat. Applying the affine-disperser lower bound $4n-10k$ proves the third assertion, including the unedited case. The quadratic zero set and the lower bound persist in the same function before editing.

The separator theorem in this package gives positive extraction on many other rank-two varieties. Its use of both independent factors cannot certify this Sidon graph by finding a sumset with two large factors entirely inside it. [Positive separator theorem](page-1.md#quad-linear-separators) · [Finite probability check](../12-replay-and-sources.md#verification)

<a id="quad-weighted-leaves"></a>

### 6.7  How much of a weighted gate-elimination tree needs an extractor guarantee?

Fix Li's explicit sumset-extractor bit $H$. In the ranked elimination calculus, a fraction $\alpha=2^{-o(n)}$ of uniform inputs reaching leaves of linear path separator dimension $W=o(n)$ on **one** legal tree suffices for a $3.05n-o(n)$ exact gate lower bound. The same counting argument measures Hamming disagreement for every circuit and every such tree, including circuits that approximate $H$.

The exact size of this particular bit already has the stronger lower bound $4n-O(\log n)$. Li's Theorem 1.7 gives affine extraction on every flat of dimension $d\ge C\log n$ for the same bit. Mishra and Santhanam's Theorem 4.1, revision 1, gives $g\ge4n-10d$ for every polynomial-time dimension-$`d`$ affine disperser. A hypothesis quantified only over circuits of size below $3.05n$ computing this bit exactly therefore has an empty domain for all sufficiently large $n$. The structural questions concern low-width leaves of actual elimination trees, and the quantitative consequences for approximate circuits or for other targets having the required local extraction property. [Li, Theorem 1.7](https://arxiv.org/pdf/2303.06802) · [Mishra and Santhanam, revision 1, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="quad-weighted-leaves--counting-actual-leaves-from-the-checked-branching-interface"></a>

#### Counting actual leaves from the checked branching interface

At a node of remaining potential $\Phi$, a constant outcome can terminate. Otherwise a splitting equation produces two outcomes. The checked interface supplies $`d_0,d_1\ge50`$ with

```math
2^{-d_0/102}+2^{-d_1/102}\le1 .
```

Indeed the two terms are bounded by the rational weights in its integer certificate. Each child is either constant immediately or can be continued from potential at most $`\Phi-d_i`$. A ranked tree satisfying these conditions has at most $3\cdot2^{\Phi/102}$ terminal leaves. Induct on $\Phi$. A node with no recursive child has at most two leaves. For two recursive children the bound follows by summing the induction hypotheses and using the displayed inequality. For one recursive child with drop $d$, its parent's potential satisfies $\Phi\ge d\ge50$. Hence

```math
1+3\cdot2^{(\Phi-d)/102}\le3\cdot2^{\Phi/102}.
```

For the last inequality it suffices that $`2^{50/102}\gt 4/3`$, which follows from $`50/102\gt 3/7`$ and $`8\cdot3^7\gt 4^7`$. The count permits an arbitrarily large claimed drop on any immediately constant side. The initial circuit with $g$ gates has $\Phi\le20g+41n$. The rank-two specialization and its original weighted gate theorem have Lean 4.36 proofs. This leaf-count and averaging refinement is a separate mathematical consequence. [Checked rank-two patch](../../sources/rank-two-lean.md#src-ranklean-rank-two-patch) · [Original branching interface](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L5783-L5790)


<a id="quad-weighted-leaves--an-average-over-uniform-inputs"></a>

#### An average over uniform inputs

Choose the budget $K=\lceil(102n+50)/50\rceil$ and consider a candidate with $20g\lt 61n$, since the desired $3.05n$ leading bound already holds otherwise. Each root-to-leaf list has at most $K$ equations: all queries except possibly the last consume at least 50 units of potential, and the root has at most $20g+41n$. As in the companion note, a list has scopes of dimension at most $d=3$, including after appending at most $n$ neutral coordinate tests. Put $`q_0=K+n`$, $`k=\lceil C\log_2 n\rceil`$ and $`B=q_0 2^d(2^k-1)^2`$.

For a terminal leaf $L$, let $w(L)$ be the minimum path separator dimension among its presentations by at most $K$ rank-two equations and the possible orders and scopes. It suffices to use any witnessed upper bound in its place. The leaf is monochromatic for the computed function. The companion's monochromatic cut bound therefore gives $|L|\le B2^{w(L)}$. In particular, even though the full table has $2^n$ rows, after giving an input ending in leaf $L$ weight $2^{-w(L)}$ each leaf contributes at most $B$. Writing $L(x)$ for the unique reached leaf, summing and applying the leaf count yields

```math
2^n\,\mathbb E_{x\ {\rm uniform}}2^{-w(L(x))}
\ \le\ 3B\,2^{(20g+41n)/102}.
```

Thus if an $\alpha$ fraction of input rows reaches leaves with $w(L)\le W$, then

```math
g\ \ge\ 3.05n-5.1\bigl(W+\log_2(1/\alpha)+\log_2(3B)\bigr).
```

Here $`\log_2(3B)=O(\log n)`$, with an explicit value once Li's entropy constant is fixed. To exceed $3n$, it is enough that $`W+\log_2(1/\alpha)+\log_2(3B)\lt n/102`$. Conversely, if $g\le(3.05-\delta)n$ for fixed $`\delta\gt 0`$, on **every** such tree the fraction with $w(L)\le W$ is at most $`3B\,2^{W-20\delta n/102}`$. Taking $W=10\delta n/102$ forces that fraction to be exponentially small. The $`2^n`$-point expectation is an analysis of the tree; evaluating the explicit bit still takes polynomial time in its $n$ input bits. [Li's hard function for sumset sources, Theorem 1.7](https://arxiv.org/pdf/2303.06802)

The same argument uses branch decompositions if their widths are easier to bound on reachable leaves. The companion's tree monochromatic volume bound gives $`|L|\le B_{\rm tree}2^{2w_{\rm tree}(L)}`$ with, for example, $`B_{\rm tree}=q_0[(2^k-1)^3+2^d(2^k-1)]`$. A fraction $\alpha$ of inputs reaching tree width at most $W$ contributes the same conclusion with $2W$ and $`B_{\rm tree}`$ in place of $W$ and $B$.


<a id="quad-weighted-leaves--hamming-error-on-actual-terminal-leaves"></a>

#### Hamming error on actual terminal leaves

Let a circuit with $g$ gates compute any $f$, let $N=2^n$, and write $`\eta=\Pr_x[f(x)\ne H(x)]`$. Fix any certified tree for this circuit, with the same equation budget as above. Use Li's extractor at a fixed error $\epsilon\lt 1/2$, put $\gamma=1/2-\epsilon$, $M=2^k$, and set $`F=2q_0 2^d M`$. Let $\alpha$ be the mass of leaves of path width at most $W$. Then

```math
\eta\ \ge\ \gamma\left(\alpha-F\,2^{W/2}
 \sqrt{3\alpha\,2^{(20g-61n)/102}}\right).
```

Indeed, $f$ is constant on each terminal leaf. The first-crossing argument in the companion note proves that each color of $H$ occurs at least $\gamma(u-F2^{w/2}\sqrt u)$ times on any leaf of size $u$ and width $w$. If the expression is positive, the stopping threshold $\sqrt{u/2^w}$ lies in $`[1,u)`$ as required. Otherwise nonnegativity suffices. Sum the guaranteed errors over the low-width leaves. For their sizes $`u_i`$, Cauchy–Schwarz gives $`\sum_i\sqrt{u_i}\le\sqrt{\ell\alpha N}`$, where $`\ell\le3\cdot2^{(20g+41n)/102}`$ counts all terminal leaves. Division by $`N`$ gives the inequality. If $`\alpha\gt \eta/\gamma`$, the equivalent gate bound is

```math
g\ \ge\ 3.05n-5.1\left(W+\log_2(3F^2)+
                    \log_2\frac{\alpha}{(\alpha-\eta/\gamma)^2}\right).
```

There is also a direct bound on the mass of spoiled leaves. At $\epsilon=0.1$, every width-$`\le W`$ leaf of size at least $`64q_0^2 2^{W+2d}M^2`$ has each color of $H$ on at least $`30\%`$ of its points. Consequently all such large leaves together receive at most $\eta/0.3$ of the uniform inputs, for every circuit and every legal tree within the equation budget. For example, if all leaves have $w=o(n)$, the gate bound above holds with leading constant $3.05$ even if the circuit may err on any fixed fraction less than $\gamma$. Proving that a sufficiently large input mass has small width for a general class of approximants remains a separate problem. [First-crossing decomposition](page-1.md#quad-linear-separators)

The companion finite checker computes the exact maximum leaf count at potentials zero through 2,200 using the eleven drop pairs from the source, and checks $L^{102}\le3^{102}2^\Phi$ at every index using integers. At potential 2,200 the recurrence gives 6,488,064 leaves. This recurrence allows every certified shape at every potential and therefore bounds the reachable shapes. [Finite verification and replay](../12-replay-and-sources.md#verification)

<a id="quad-residual-circuit-width"></a>

### 6.8  Separator dimension of the remaining circuit on an actual gate-elimination state

Consider Li's explicit sumset extractor $H$ at constant error $\epsilon\lt 1/2$, entropy $`k=\lceil C\log_2 n\rceil`$, and $\gamma=1/2-\epsilon$. A polynomial-size circuit approximating $H$ with uniform error at most $\gamma-\delta$, for any fixed $`\delta\gt 0`$, has a large linear separator in **every** ordering of the tests defining its gate values. This also gives a restriction on a reachable state's history and its still-active output cone, including dense affine input wires. The result holds for an arbitrary correct residual circuit on the state, including minimizing choices of the residual circuit. [Li, Theorem 1.7](https://arxiv.org/pdf/2303.06802)


<a id="quad-residual-circuit-width--a-graph-that-has-a-unique-witness-for-each-input"></a>

#### A graph that has a unique witness for each input

Let $`V\subseteq\mathbb F_2^n`$ be the current solution set. Fix a presentation by $p$ tests of affine projections of dimension at most three. Let $P$ be the span of their homogeneous forms and $`w_P`$ their linear separator width in a chosen order. Width means the maximum, over cuts in the order, of the dimension of the intersection of the two test spans. Assume a remaining one-output binary circuit evaluates $f$ correctly on $V$, with affine forms as primary wires. This is the core-evaluation clause of the repository's SemiCircuit.ValidOn. Its additional linear-layer conditions already hold on $V$. [Source definition](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L1000-L1014)

Trim to the output's actual syntactic ancestors. Write $g$ for their number of gates, $t$ for the number of distinct named primaries used, $W$ for the span of the primaries' homogeneous forms and $r=\dim W$. Define $c=\dim(P\cap W)$. For each $`b\in\{0,1\}`$ form a system over $`(x,y_1,\dots,y_g)`$. Keep the state tests and for every gate add the local test $`y_j=\mathrm{op}_j(u,v)`$. Its three inputs are affine forms of the augmented variables. Every binary truth table has the form $`a uv+b_1u+b_2v+b_0`$, so the gate has a one-product equation. Conjoin the requested output sign and value with the test at its producer. The combined test is an arbitrary predicate of the same three affine forms. A primary output uses a unary test and a constant output accepts the whole state in exactly one fiber.

Use one always-accepting singleton scope for each used primary. Add neutral directions complementary to the total span at the end. At most $n$ are needed because the gate scopes span every $`y_j`$ coordinate. Set $q=\max(1,p+t+g+n+1)$, an upper bound on the number of tests, and $d=3$. For the two fibers one can use identical scopes and the same ordering, including when only the acceptance predicates differ. Each accepted $x$ has exactly one tuple of gate values. Projection onto $x$ bijects the two augmented solution sets with $`V_b=\{x\in V:f(x)=b\}`$.

In the path decomposition of the companion note, a good rectangle has the form $`z_0+A+B`$ with unique representations and $|A|,|B|\ge2^k$. Projection is linear, with a possible fixed shift. Its injectivity on the whole solution set implies injectivity on each factor with the other one fixed, and on the joint product. Thus projection preserves the two entropies and the uniform law on the rectangle. The original $`n`$-input $H$ extracts on these projected rectangles. In particular, entropy $k$ is set using the original input length. [Rectangle decomposition](page-1.md#quad-linear-separators)

Set $F=2q2^d2^k$, and let $w$ be the augmented width. Each color of $H$ has at least $`\gamma(|V_b|-F\,2^{w/2}\sqrt{|V_b|})`$ inputs in $`V_b`$ by the first-crossing estimate. Summing errors on both fibers and using $`\sqrt{|V_0|}+\sqrt{|V_1|}\le\sqrt{2|V|}`$ gives, for $V\ne\varnothing$,

```math
\eta_V:=\Pr_{x\in V}[f(x)\ne H(x)]\ \ge
\gamma\left(1-F\,2^{w/2}\sqrt{\frac{2}{|V|}}\right).
```

Consequently **every** ordering of these tests, when $`\eta_V\lt \gamma`$, has

```math
w\ \ge\ \log_2|V|-1-2\log_2 F+2\log_2(1-\eta_V/\gamma). \tag{1}
```

More generally, (1) applies to every uniquely witnessed affine-scope presentation of both output fibers with common width upper bound $w$, test count $q$, and local dimension $d$. It also permits separate orderings for the two fibers by taking the larger width. For exact agreement the monochromatic estimate in the companion note gives the sharper constant $`|V_b|\le q2^{w+d}(2^k-1)^2`$.


<a id="quad-residual-circuit-width--a-width-upper-bound-from-the-residual-output-cone"></a>

#### A width upper bound from the residual output cone

There exists an ordering of the history and gate tests of width at most

```math
c+\max\!\left(w_P,\;g+1-r+3\lceil\log_2(t+g+1)\rceil\right). \tag{2}
```

First treat the $t$ named primaries as independent formal coordinates. Use one vertex for each primary and each gate of the output cone. A vertex's test scope contains its own coordinate and, for a gate, its two parents' coordinates. The $2g$ arcs are counted with multiplicity. Select one outgoing arc at each vertex except the output. The circuit is acyclic, each vertex reaches the output, and the selection gives exactly $t+g-1$ arcs. The selected arcs therefore form a tree rooted at the output, of maximum undirected degree three. There are $g-t+1$ additional arcs.

Order a tree by recursively removing a centroid, listing its components contiguously, then listing the centroid. Existence of a centroid follows by walking toward a component containing more than half the vertices until none does. At a cut inside a component, at most three edges incident with the current centroid are additional crossing edges. The largest component has at most half the current vertex count, giving at most $`3\lceil\log_2(t+g+1)\rceil`$ crossing tree edges at any cut. Each unselected arc can add at most one crossing edge. A formal coordinate shared across the cut is the source of a crossing arc, since it occurs only at its own defining test and at its readers. Coordinate subspaces intersect in their common coordinates. This proves the formal width bound.

Now substitute the actual primary forms and keep all $y$ coordinates unchanged. On the formal dual this is a linear map $D$ whose kernel has dimension $t-r$. For any subspaces $A,B$,

```math
\dim(DA\cap DB)=\dim(A\cap B)+\dim(\ker D\cap(A+B))
 -\dim(\ker D\cap A)-\dim(\ker D\cap B).
```

Hence the substitution increases width by at most $t-r$. Constants are absorbed into the local predicates. If the output is a primary or a constant, its core scopes can be ordered with width zero, which also meets (2).

Place the history before the core order. The core forms lie in $`W'=W\oplus\langle y_1,\ldots,y_g\rangle`$, with $\dim(P\cap W')=c$. For a cut within the history, write its two spans as $A,B\subseteq P$. Then $A\cap(B+W')\subseteq B+(P\cap W')$, so its dimension is at most $\dim(A\cap B)+c$. For a cut within the core, interchange $P$ with $W'$ and reverse the cut. Neutral complementary tests appended at the end contribute zero width. Combining the two layouts gives (2).


<a id="quad-residual-circuit-width--consequences-for-real-circuits-and-their-trees"></a>

#### Consequences for real circuits and their trees

At any actual state of polynomial description size and conditional error at most $\gamma-\delta$ for a fixed $`\delta\gt 0`$, (1) and (2) imply

```math
c+\max\{w_P,\;g+1-r+3\lceil\log_2(t+g+1)\rceil\}
\ \ge\ \log_2|V|-O(\log n).
```

This gives three ways an accurate residual core can persist on a large state. Its history can have a wide separator, the history can overlap substantially with the remaining forms, or the core can have many gates relative to its input rank. At different states the history presentation and order may be chosen afresh. At the terminal stage the core can be taken constant and the inequality reduces to the history's own lower bound.

At the root $`V=\mathbb F_2^n`$ and $c=0$. Every polynomial-size circuit with $\eta\le\gamma-\delta$ has augmented path width at least $n-O(\log n)$ in **every** ordering. Its ordinary primaries are independent, so (2) also yields $g\ge n+t-O(\log n)$. If $n-t\ge k$, the circuit is constant on every subcube given by the $t$ read bits, whereas each color of Li's affine extractor occurs with probability at least $\gamma$ on every such subcube. Thus $\eta\lt \gamma$ gives $t\ge n-k+1$ and, at fixed positive margin, $g\ge2n-O(\log n)$. Chen and Kabanets' parity-decision-tree representation already yields a stronger numerical gate bound for constant-error approximation of logarithmic-entropy affine extractors. At $g\le(2.5-\delta')n$ for fixed $`\delta'\gt 0`$, the total mass of leaves of dimension below $k$ is $2^{-\Omega(n)}$, hence the circuit's error is at least $\gamma-o(1)$. The separator conclusion and the state-specific inequality give additional geometric information. For exact evaluation of this same bit, Mishra and Santhanam already give $4n-O(\log n)$. [Chen and Kabanets, Lemma 4.6](https://www2.cs.sfu.ca/~kabanets/papers/linsize-eccc.pdf) · [Mishra and Santhanam, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

The graph presentation keeps an auxiliary bit for every remaining gate. The original-variable width of terminal leaves in minimizing legal trees and the mass reaching those leaves require separate analysis. The independent averaging statement describes what a mass estimate would imply for approximating circuits. These results are paper proofs. The executable check exercises the graph, width gluing and unique projections on finite circuits. [Hamming error on terminal leaves](#quad-weighted-leaves) · [Finite verification and replay](../12-replay-and-sources.md#verification)

<a id="quad-ranktwoentropy"></a>

### 6.9  A uniform extractor on every rank-two variety above entropy 0.584963n

Let $`V\subseteq\mathbb F_2^n`$ be the common zero set of any number of Boolean equations $ab+c=0$ with affine forms $a,b,c$. Put $`k=\lceil C\log_2 n\rceil`$, where $C$ is Li's constant for a one-bit affine extractor with error $0.1$. The **same polynomial-time bit** $`H_n`$ has at least

```math
0.4\left(|V|-(3/2)^n(4/3)^{k-1}\right)
```

points of each color on $V$ for $k\ge1$. In particular both colors occur on at least $`30\%`$ of the points if $|V|\ge4(3/2)^n(4/3)^{k-1}$. The entropy threshold is $`(\log_2(3/2))n+O(\log n)=0.5849625\ldots n+O(\log n)`$. It applies to every variety in the rank-two specialization of the weighted gate proof, including those with many equations or large separators. This linear entropy threshold still gives an exponential support requirement. The target for a $3.05n-o(n)$ consequence *from the weighted theorem* is sublinear entropy. Li's same bit already has an independent exact $4n-O(\log n)$ gate lower bound from its affine dispersal. [Li, Theorem 1.7](https://arxiv.org/pdf/2303.06802) · [Checked rank-two specialization](../../sources/rank-two-lean.md#src-ranklean-rank-two-patch) · [Mishra and Santhanam, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="quad-ranktwoentropy--a-fractional-cover-by-affine-subspaces"></a>

#### A fractional cover by affine subspaces

There are affine subspaces $L\subseteq V$ with positive rational weights $`w_L`$ such that

```math
\sum_{L\ni x} w_L=1\quad(x\in V),\qquad
\sum_L w_L(3/2)^{\dim L}\le (3/2)^n.                 \tag{1}
```

Start on the full affine space with weight one. Restrict each new equation to each affine cell left by the preceding equations. Deleting empty branches and retaining a whole cell when its test holds identically preserves (1). For a proper test, the possible triples $(a,b,c)$ on the cell form an affine subspace of $`\mathbb F_2^3`$. If at most two accepted triples remain, their set is affine (unless empty), so its preimage is one smaller affine cell of weight one. For three accepted triples the image has dimension two. Indeed dimension three would give the full cube with exactly four accepted triples, and dimension at most one has at most two triples in total. Any pair of the three accepted triples is an affine line. Use all three such lines with weight $1/2$ each. Their preimages have codimension one and each accepted triple occurs twice. For four accepted triples in a proper test the image has dimension three. Use its six pairs with weight $1/3$ each. The preimages have codimension two and each accepted triple occurs three times. Thus each split is an exact nonnegative representation of the indicator on the parent. On a parent of dimension $d$ the total child weight times $(3/2)^{\dim}$ is at most its initial budget, since

```math
3(1/2)(3/2)^{d-1}=(3/2)^d,\qquad
6(1/3)(3/2)^{d-2}\le(3/2)^d.
```

Multiply by the parent weight and recurse through the finite equation list. This gives (1), including when several paths yield the same affine set. The total weight at a point outside $V$ is zero.

Alternatively, each equation $ab=c$ is precisely the conjunction $(1+a)c=0$ and $a(b+c)=0$. Each forbidden pair of affine bits is one parity-two-clause constraint. Arvind and Guruswami's Theorem 15 and Remark 16 used the corresponding local two-of-three branching probability for randomized satisfiability search on an affine subspace. Formula (1) tracks the affine leaves' dimensions and their exact mass at **every** surviving point. This yields the uniform-source color bound. Li and Zuckerman's Theorem 2.3 concerns unrestricted constant-degree zero sets at high linear entropy, with exponentially small error and multiple output bits. [Arvind and Guruswami, Section 2.3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol214-ipec2021/LIPIcs.IPEC.2021.5/LIPIcs.IPEC.2021.5.pdf) · [Li and Zuckerman, Theorem 2.3](https://eccc.weizmann.ac.il/report/2018/110/download/)

For cells of dimension less than $k$, the inequality $2^{\dim L}\le(4/3)^{k-1}(3/2)^{\dim L}$ bounds their total point mass by $(4/3)^{k-1}(3/2)^n$. On every other cell at least $`40\%`$ of its points have each color of $`H_n`$. Weighted summation is exact by (1) and gives the stated theorem. More generally any dimension-$`k`$ affine extractor with error $\epsilon\lt 1/2$ gives the same bound with $1/2-\epsilon$ in place of $0.4$. In particular a variety without an affine $`k`$-flat has size at most $(3/2)^n(4/3)^{k-1}$.

For this local affine-cover proof the base $3/2$ is sharp already in two coordinates. The acceptable set $xy=0$ has three points. Its contained affine cells have size one or two. For $1\le c\le2$ each such cell has budget $c^{\dim L}\ge(c/2)|L|$. Any exact nonnegative cover therefore needs total budget at least $3c/2$. Fitting it inside the parent's $c^2$ requires $c\ge3/2$. This only concerns an argument processing one equation at a time with that geometric budget.


<a id="quad-ranktwoentropy--sublinear-entropy-with-random-cubic-coefficients"></a>

#### Sublinear entropy with random cubic coefficients

At the gate proof's $K=\lceil(102n+50)/50\rceil$, a *random* Boolean cubic already works at entropy $k=O(n^{2/3})$. Sample the coefficients of all squarefree monomials of degree zero through three independently and uniformly. Alrabiah and coauthors' concentration theorem for a fixed min-entropy-$`k`$ source gives error $2^{-\Omega(k)}$ with failure probability $2^{-\Omega(\binom{k}{\le3})}$ for this fixed degree and all sufficiently large $k$. The number of rank-two systems is at most $2^{3(n+1)K}$ by counting the three affine forms per equation, with zero padding. For sufficiently large constant $C'$, at $k=\lceil C'n^{2/3}\rceil$ the union bound is $2^{-\Omega(n^2)}$. The sampled $O(n^3)$ bits specify an evaluator taking $O(n^3)$ binary operations per address. Each surviving cubic gives the weighted $3.05n-O(n^{2/3})$ implication. The selection of its coefficients is randomized once for the entire function. [Alrabiah et al., Theorem 1 and Section 4.2](https://arxiv.org/pdf/2405.10297)

Degree three is the least fixed degree permitting a sublinear entropy threshold for the full rank-two class. Every quadratic is affine on the cosets of a totally isotropic space of dimension at least $\lceil n/2\rceil$, by symplectic reduction of its alternating polar form. An additional linear equation gives a monochromatic affine flat of dimension at least $\lceil n/2\rceil-1$. Such flats fit the stated equation budget. The cubic existence conclusion leaves both a uniform cubic construction and the general uniform subexponential-support question open.

Run `python -B check_fractional_cover.py` from this directory. It tested all 4,096 triples of affine forms on three inputs, obtaining 128 distinct zero sets. The 8,401 complete systems comprise every unordered pair of distinct three-input zero sets, all singletons, the empty system, and 144 fixed-seed systems on four through six inputs. Of these systems, 7,555 had nonempty varieties. The script checked the affine-cell property, every point's exact rational weight, the dimension budget, the small-cell mass bound, and equivalence to two clauses of parities. The asymptotic assertions about Li's bit and the random cubic use the cited theorems. [Finite checker](../../sources/rounds-9-12.md#src-round11-extractor-check-fractional-cover-py)

<a id="quad-andinterpolation"></a>

### 6.10  A multiplicative-complexity obstruction to subexponential-support dispersal

Let $m$ be the number of two-input ANDs in a Boolean circuit with free XOR, constants, and negations. For the rank-two variety budget $K=\lceil(102n+50)/50\rceil$, any circuit with

```math
m\le (2.136736358\ldots-\delta)n
```

for fixed $`\delta\gt 0`$ is constant on a legal variety of size $`2^{\Omega_\delta(n)}`$. The exact coefficient is given below. For unrestricted quadratic equations and $K\ge n$, this obstruction extends up to $(2.409420840\ldots-\delta)n$ ANDs. There is no assumption about the depth of the circuit or the density of the affine transformations between ANDs. These are necessary conditions on any proposed subexponential-support disperser. They concern the nonlinear gates alone, a different cost from total $`B_2`$ gates in the known $4n-O(\log n)$ exact bound. Boyar and Find discuss the distinction between single-output multiplicative lower bounds and bounds for multiple outputs or restricted algebraic circuits. [Boyar and Find, Sections 2–3](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=919080) · [Mishra and Santhanam, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="quad-andinterpolation--a-random-collection-of-exact-monochromatic-certificates"></a>

#### A random collection of exact monochromatic certificates

Order the ANDs topologically. Each gate multiplies two affine functions of the original variables and the values of preceding ANDs. The output is an affine function of the variables and ANDs. Discard gates with no route to the output. In a minimal affine normal form the last AND occurs with coefficient one in the output. Equivalently one may first remove gates unused by the *affine coefficient expressions*, so the final surviving AND has this property. Let $m\ge1$ count the surviving gates. With zero ANDs, a majority affine output fiber already has at least $2^{n-1}$ points using at most one affine equation.

Choose $j$ of the first $m-1$ gates, where $0\le j\le m-1$. Process these first $m-1$ gates in order. After each successful restriction its output has an affine replacement on the surviving domain. The current gate therefore has two affine inputs $u,v$ in the original variables. Use the following independent random choices.

- At each of the $m-1-j$ unmarked gates select $`(a,b)\in\{0,1\}^2`$ uniformly. Keep
  $(u+1+a)(v+1+b)=0$. This excludes exactly the corner $(a,b)$. On every kept input the product $uv$ agrees with the affine function
  $`\displaystyle (1+b)u+(1+a)v+(1+a)(1+b).`$
  This identity follows by expanding $uv+(u+1+a)(v+1+b)$. Exactly three of the four choices keep any fixed true input.
- At each of the $j$ marked gates choose a uniform bit $a$, require $u=a$, and replace $uv$ by $av$. Exactly one of the two choices keeps each true input. A pair of affine equalities $`L_1=L_2=0`$ can be stored as the one-product equation $`(1+L_1)(1+L_2)=1`$. An unpaired equality remains affine.
- Leave the last AND as a product. The final output is now $uv+L$ for an affine $L$. Choose its required value $b$ uniformly and add $uv+L+b=0$.

For every set of choices, the resulting common zero set $V$ is monochromatic for the original circuit. This follows inductively because each enforced equation guarantees its corresponding affine replacement on the entire surviving set. The choices use at most

```math
(m-1-j)+\lceil j/2\rceil+1=m-\lfloor j/2\rfloor
```

rank-two-or-affine equations. For **every** fixed original input, preceding successful choices recover the correct gate values, so its exact probability of belonging to the final set is

```math
p=2^{-1-j}(3/4)^{m-1-j}.
```

Hence $\mathbb E|V|=2^n p$ and some such $V$ has at least $\lceil 2^n p\rceil$ points. Given the circuit, a deterministic algorithm finds such a certificate using time polynomial in $2^n$ and the circuit size. Track all surviving rows. Exclude a least frequent corner at each unmarked gate, keep a most frequent side at each marked gate, and finish with a majority output value. Each step retains at least its stated fraction. Degenerate or repeated inputs cause no difficulty.


<a id="quad-andinterpolation--constants-and-hamming-error"></a>

#### Constants and Hamming error

Put $`\lambda=\log_2(4/3)`$. For $1\le m\le 2K-1$, take $j=\max(0,2(m-K))$. If $m\le K$, the guaranteed logarithmic volume is $n-1-\lambda(m-1)$. If $K\lt m\le2K-1$, it is

```math
n+2(1-\lambda)K-(2-\lambda)m+\lambda-1.
```

Consequently, for $K=(\kappa+o(1))n$ with $\kappa=102/50$, the critical AND coefficient of this proof is

```math
c_*=\frac{1+2(1-\lambda)\kappa}{2-\lambda}=2.136736358999\ldots .
```

Any family dispersing every legal variety of support $2^{o(n)}$ therefore has multiplicative complexity at least $`(c_*-o(1))n`$. For example, two layers of at most $n$ coordinatewise ANDs each, with arbitrary affine transformations before, between, and after, yield a monochromatic legal set with logarithmic size at least $`(\log_2(9/8))n-O(1)`$. The conclusion holds just as well for arbitrary serial circuits with the same AND budget.

For unrestricted quadratic equations use $j=0$ regardless of $m$. A nonempty common zero set specified by many equations has a presentation by at most $n$ unrestricted quadratic equations. To see this, choose $n$ independent uniform linear combinations. Each outside row survives with probability $2^{-n}$, and fewer than $2^n$ rows are outside. Thus some choice keeps the same set. This compression is used solely for unrestricted quadratics. The resulting AND coefficient is $1/\lambda=2.40942083965\ldots$. The argument proving the rank-two coefficient uses only the explicit packing step above. [Quadratic-system compression](page-3.md#quad-sidonpatch)

If a target $h$ has a relative share at least $\rho$ of each color on every legal variety of size at least $s$, let $`\eta=\Pr[f(x)\ne h(x)]`$ for a circuit $f$ with the stated parameters. The exact per-input coverage gives

```math
\eta\ \ge\ \rho\max\!\left(0,1-\frac{s-1}{2^n p}\right).
```

Indeed, the expected number of errors in $V$ is $p2^n\eta$. Each large $V$ contributes at least $\rho|V|$ errors, and the expected mass in sets of size below $s$ is at most $s-1$. For the unrestricted version, every sampled nonempty set has an equivalent compressed presentation, so the same expectation applies. The relative premise is stronger than a requirement of just one point of each color. On a single multiplication with two independent affine inputs, $3/4$ is the largest agreement of any affine replacement with the product over the four possible input pairs. The theorem does not assert optimality of the resulting global AND coefficients.

Run `python -B check_and_interpolation.py` from this directory. The checker compiled all 64,008 certificates for 252 circuit and marked-gate cases on three through five inputs, with one through six ANDs. Every original input had the predicted coverage. The stored equations verified monochromaticity, the maximum-volume lower bound and the expected number of errors against the parity target. The examples include repeated and constant gate inputs. [Reproducible finite checker](../../sources/rounds-9-12.md#src-round11-extractor-check-and-interpolation-py)

<a id="quad-implicitseed"></a>

### 6.11  One polynomial-size key for all rank-two varieties at quadratic support

At arity $n$ and equation budget $K=\lceil(102n+50)/50\rceil$, there is a single polynomial-time evaluator $H(n,\alpha,\beta,x)$ with the following guarantee. Sample one length-dependent key $(\alpha,\beta)$ of $O(n^2)$ uniform bits. Except with probability $2^{-\Omega(n^2)}$, each color occupies at least $|V|/16$ points on **every** rank-two variety $V$ of size at least $s=O(n^2)$. With its key fixed, the evaluator's Boolean degree is at most $`\log_2 n+O(1)`$. The same key is used on every address and for all systems. The running time is polynomial in $n$ even though the full coefficient vector can have $n^{\Theta(\log n)}$ entries. Choosing a good key in uniform polynomial time remains open.

The quadratic order of the support matches the lower bound from the rank-two grid construction. The order of the Boolean degree is necessary even at an arbitrary fixed polynomial support. The result supplies one advised function for each length and an efficient sampling procedure. [Rank-two grid bound](page-1.md#quad-rank-two-gate-elimination) · [Cohen and Tal, Theorem 1](https://arxiv.org/pdf/1404.0654)


<a id="quad-implicitseed--an-implicit-small-bias-polynomial"></a>

#### An implicit small-bias polynomial

Put $L=3(n+1)K$, $r=16(L+2)$, $s=8r$, $`k=\lfloor\log_2(s/2)\rfloor`$, and $d=\lceil k/2\rceil$. Treat the finite cases $`s\gt 2^n`$ as vacuous and use the zero bit there. Otherwise $1\le d\le n$. Let $m$ be the least integer $2\cdot3^j$ with $j\ge0$ and $m\ge n+r$. Use the polynomial-basis field $`\mathbb F_{2^m}`$ with modulus $Z^{2\cdot3^j}+Z^{3^j}+1$. This is the cyclotomic polynomial for order $3^{j+1}$. The multiplicative order of $2$ modulo $3^{j+1}$ is $2\cdot3^j$, since $`v_3(4^{3^i}-1)=i+1`$. The valuation follows inductively by factoring $a^3-1$ for $a\equiv1\bmod3$. The Frobenius orbit of a primitive root therefore has the full degree $m$, proving irreducibility. In particular $m\lt 3(n+r)$ in the nonvacuous range.

For $`S\subseteq\{0,\ldots,n-1\}`$ put $`I(S)=\sum_{i\in S}2^i`$. Pick independent field elements $\alpha,\beta$ uniformly. The coefficient of the squarefree monomial $x^S$ is the binary dot product of $\beta$ with the polynomial-basis coordinates of $\alpha^{I(S)}$, including $\alpha^0=1$. For any nonempty set of coefficient positions, its parity has absolute bias at most $(2^n-1)2^{-m}\lt 2^{-r}$. Indeed the associated nonzero polynomial in $\alpha$ has distinct exponents and degree at most $2^n-1$. Outside its root set the dot product with uniform $\beta$ is balanced. This is the elementary polynomial-evaluation small-bias construction with monomials indexed by subset masks. [Alon, Goldreich, Håstad and Peralta](https://www.wisdom.weizmann.ac.il/~oded/p_aghp.html)

Evaluation needs $O(nd)$ field operations. Starting at $\gamma=\alpha$, successively square to get the $`\gamma_i=\alpha^{2^i}`$. Maintain $`e_j`$ equal to the degree-$`j`$ elementary symmetric sum of the $`\gamma_i`$ for processed positions with $`x_i=1`$. Initialize $`e_0=1`$ and the other entries to zero. At each included position update $`e_j\leftarrow e_j+\gamma_i e_{j-1}`$ in descending order for $j=d,\ldots,1$. Return $`\langle\beta,\sum_{j=0}^d e_j\rangle`$. The product for any selected $S$ is exactly $\alpha^{I(S)}$. Polynomial-basis schoolbook multiplication and reduction take $O(m^2)$ bit operations each. This gives an elementary polynomial bound on both evaluation time and representation size without enumerating the monomials.


<a id="quad-implicitseed--simultaneous-color-counts"></a>

#### Simultaneous color counts

For any $2^k$ points in the Boolean cube, the evaluation vectors of squarefree monomials through degree $d$ have rank at least $`D_d(k)=\sum_{i=0}^d\binom{k}{i}`$. A $`k`$-flat attains the bound. In our choice $`D_d(k)\ge2^{k-1}\ge r`$. This is the binary-cube Hilbert-function bound. [Golovnev, Guo, Hatami, Nagargoje and Yan, Corollary 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol317-approx-random2024/LIPIcs.APPROX-RANDOM.2024.41/LIPIcs.APPROX-RANDOM.2024.41.pdf)

Fix $V$ of size $v\ge s$. Extract disjoint batches of $r$ linearly independent evaluation rows while at least $2^k$ points remain. The batches cover at least $v/2$ points. On a single batch, every specified $`r`$-bit pattern has probability at most $2^{-r}+2^{-r}$, because every nontrivial character of the output is a nonempty parity of coefficients. Fourier expansion of a point indicator gives the bound. At most $`2\cdot2^{H_2(1/4)r}`$ patterns have fewer than $r/4$ of one color. If the whole set has fewer than $v/16$ of either color, at least half the batches must fail this test. Markov's inequality gives failure probability at most $`8\cdot 2^{-(1-H_2(1/4))r}\le8\cdot 2^{-3r/16}`$.

There are at most $2^L$ systems, by describing three affine forms for each equation $ab+c=0$ and padding shorter lists with zero equations. Union bounding gives the explicit failure estimate $2^{L+3-3r/16}=2^{-2L-3}$. Thus successful keys give the absolute extractor count $b=\lceil s/16\rceil$ in the checked Hamming-ball theorem. With $`t=\lceil\log_2(4s)\rceil`$ it gives $61n\le20g+102t$ for every circuit computing a bit at Hamming distance less than $b$ from the selected bit. These exponent and multiplicity statements use no cryptographic hypothesis. Construction of the key is the remaining nonuniform step. The whole property can be checked and a key found deterministically in $2^{O(n^2)}$ time by enumerating keys, systems and points. [Checked rank-two weighted theorem](../../sources/rank-two-lean.md#src-ranklean-rank-two-patch)

The same proof with **fixed degree three** uses $d=3$ and $k$ the least integer with $`D_3(k)\ge r`$, at $s=2^{k+1}$ when $s\le2^n$. This gives constant relative color counts at entropy $O(n^{2/3})$ with only $O(n^2)$ key bits. At the polynomial-support end, Cohen and Tal show that a degree-$`d`$ function with $`2\le d\le(\log_2 n)/10`$ has a monochromatic affine flat of dimension $`\Omega(d\,n^{1/(d-1)})`$, with an absolute implied constant. If $d=o(\log n)$, the ratio of this lower bound to $\log n$ diverges. Degree at most one also has a monochromatic hyperplane. These flats use at most $n$ affine tests. Hence every family dispersing at $s=n^{O(1)}$ for the present budget has degree $\Omega(\log n)$, and the successful keys attain this order. The lower bound does not specify the optimal constant multiplying $`\log_2 n`$. [Cohen and Tal, Theorem 1](https://arxiv.org/pdf/1404.0654)

The batching argument extends the earlier quadratic list for predetermined tests by increasing the Boolean degree and evaluating its entire implicit coefficient vector in polynomial time. The conclusion covers every system, including systems chosen after seeing the key. Run the adjacent standard-library checker from this directory using the command in its module header. [Earlier list](page-5.md#quad-quadraticfrontier) · [Finite verification](../../sources/rounds-9-12.md#src-round12-extractor-check-implicit-seed-py)

The replay checked 2,048 dynamic-programming evaluations against monomial expansion and all 255 nonempty coefficient parities of the three-input fixture. The maximum absolute bias was $448/4096=7/64$, attaining the elementary root bound in this fixture. Across all 4,096 keys, 1,050 gave the desired color share on all 85 three-input rank-two varieties of size at least five. This small threshold is a finite test choice. The sharp Hilbert rank was also checked on all 14,811 four-input subsets of size two, four, eight or sixteen. At the theorem's own parameters for $n=24$ the arithmetic gives $K=50$, $s=480{,}256$, degree at most $9$, a 236,196-bit key and failure probability at most $2^{-7503}$.

<a id="quad-postselection"></a>

### 6.12  A uniform polynomial-support extractor under the record construction's H3

The single baseline hypothesis H3 implies a uniform polynomial-time Boolean function $`H_n`$ and a constant integer $`A\gt 0`$ such that every ordinary binary quadratic variety $`V\subseteq\mathbb F_2^n`$ of size at least $s=n^A$ contains at least $\lceil3|V|/8\rceil$ points of each color, at every sufficiently large arity. The exponent $A$ comes from an external extractor theorem. The conclusion covers the weighted rank-two budget and arbitrary lists of unrestricted quadratics. It gives a conditional solution of the polynomial-support extractor question. Levin's question and the unconditional extractor remain open. [Ball, Chattopadhyay, Gurumukhani, Shaltiel and Zhao, Theorem 13.1](https://arxiv.org/html/2611.07829v1#S13)


<a id="quad-postselection--exact-hardness-and-postselection"></a>

#### Exact hardness and postselection

H3 assumes a single uniform polynomial-time $`g_d:\{0,1\}^d\to\{0,1\}^{d+1}`$ and $`\alpha\gt 0`$. For every sufficiently large $d$, a nondeterministic circuit of size at most $2^{\alpha d}$ rejecting the entire image accepts at most a $2^{-\alpha d}$ fraction of all length-$`(d+1)`$ strings. Define $W(y)=1$ exactly when $`y\notin\mathrm{im}g_{|y|-1}`$, assigning the empty input any fixed value. Exhausting the seeds gives one deterministic $`2^{O(|y|)}`$-time algorithm for $W$. At length $\ell=d+1$, the one-set has density at least $1/2$. An exact existential nondeterministic circuit for $W$ therefore violates H3 if it has size at most $2^{\beta\ell}$, with any fixed $0\lt \beta\lt \alpha$ and sufficiently large $\ell$.

This is exactly Assumption 4.10 of Ball and coauthors. Their Definition 4.7 uses existence of a witness for the one-set. The assumption asks for one language in uniform $\mathsf E$ with this lower bound at every sufficiently large length. It requires no separate hardness for the complementary language. The range language here even has polynomial-size nondeterministic circuits by guessing seeds. The original H1 time-bounded deterministic description lower bound concerns a different model, and its certified language has polynomial-size nondeterministic circuits from the certificates for value one. Thus using that H1 language itself as the hard function would miss Assumption 4.10. A lengthwise nonuniform generator or hardness on just infinitely many lengths also would not yield the argument above. [Definitions 4.7 and Assumption 4.10](https://arxiv.org/html/2611.07829v1#S4.SS2)

Use the identity sampler on $n$ independent uniform bits. Postselect on the input satisfying all the equations. In a rank-two list, evaluate the affine forms, their products and conjunction. For ordinary quadratics of arbitrary list length, a basis of their coefficient span of dimension at most $1+n+\binom n2$ suffices. Evaluate all squarefree monomials once and form the necessary parity checks. This is a deterministic postselection circuit of size $O(n^4)$, and its accepting probability is exactly $`|V|/2^n\gt 0`$. The conditional distribution is exactly uniform on $V$, with min-entropy $`\log_2|V|`$. Definition 4.27 requires only positive success probability, so it also covers exponentially rare varieties. This describes a circuit for each variety and does not require efficiently sampling a point by repeated rejection. [Definition 4.27](https://arxiv.org/html/2611.07829v1#S4.SS3)

Apply Theorem 13.1 at fixed size exponent $c=6$ and error $\varepsilon=1/8$. Its single polynomial-time extractor works on every such conditioned distribution of entropy at least $`C\log_2 n`$ for a constant $C$. Choosing $A=\max(1,\lceil C\rceil)$ proves the claim. The baseline weighted theorem therefore applies with $b=\lceil3s/8\rceil$ and $`t=\lceil\log_2(4s)\rceil`$. Every $f$ at Hamming distance less than $b$ from this $`H_n`$ satisfies $`61n\le20C_{B_2}(f)+102t`$. The external theorem supplies a general-purpose extractor and does not bound its algebraic degree by three. [Theorem 13.1](https://arxiv.org/html/2611.07829v1#S13) · [Weighted Hamming-ball theorem](https://github.com/nameonething/mcsp-circuit-bounds-lean/blame/add7a5a1e0fdc75fa4f6e5c463748f44db574db5/McspLean/WeightedQuadElim.lean#L15948-L15962)

<a id="quad-affinethreshold"></a>

### 6.13  The sharp entropy rate for finding affine flats in bounded-rank quadratic varieties

Over $`\mathbb F_2`$, consider any finite system of quadratic equations on $n$ bits. Suppose the polar form of each equation has rank at most $2r$, where $r\ge1$ is fixed. An affine flat of dimension $j$ is a coset of a $`j`$-dimensional linear subspace. Put

```math
a_1=3/2,\qquad a_r=2^{r/(r+1)}\quad(r\ge2),\qquad
B_r(n,k)=a_r^n(2/a_r)^{k-1}.
```

**Theorem 1 (large varieties).** Let $1\le k\le n$. If a bit $h$ takes each value on at least a $\gamma$ fraction of every $`k`$-dimensional affine flat, then for every solution set $V$ as above each color occurs at least
```math
\gamma\max\{0,|V|-B_r(n,k)\}
```
times on $V$. The same bit works simultaneously for every number of equations. In particular take Li's polynomial-time bit with $\gamma=0.4$ and $`k=\lceil C\log_2 n\rceil`$ for a sufficiently large constant $C$. Every $V$ with $`|V|\ge 2B_r(n,k)`$ contains at least $|V|/5$ points of each color. For $r=1,2,3$ the leading support exponents are respectively $`\log_2(3/2)`$, $2/3$ and $3/4$. For ranks beyond six the unrestricted trace-phase estimate earlier in this volume already yields a better support exponent for extraction. The result here determines the exponent for the geometric question about affine flats. [Li, Theorem 1.7](https://arxiv.org/abs/2303.06802)

**Theorem 2 (sharpness for flats).** For $`k=\lceil C\log_2 n\rceil`$ with fixed $`C\gt 0`$, there exist systems of at most $n+O(n/k+k)$ such equations whose varieties have size $`2^{(\log_2 a_r)n-o(n)}`$ or larger and contain no $`k`$-flat. For $r=1$ one may also ensure that $V$ contains no sumset $A+B$ with $|A|,|B|\ge 2^k$. All the equations in this last statement are products of two affine forms. In particular their number lies within the weighted gate-elimination budget for large $n$. These examples leave open extraction on smaller varieties by arguments that use their values directly. They also leave open which systems can occur along the elimination path of a minimum circuit.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 5 · [Page 3 →](page-3.md)

<!-- navigation:end -->
