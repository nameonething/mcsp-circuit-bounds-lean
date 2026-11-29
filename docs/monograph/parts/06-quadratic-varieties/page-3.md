<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 5 · [Page 4 →](page-4.md)

# Part 6. Quadratic varieties, finite witnesses and explicit extraction

<!-- navigation:end -->

<a id="quad-affinethreshold--affine-geometry-of-one-equation"></a>

#### Affine geometry of one equation

Let $q$ include its constant and linear terms. Its polar form $B(u,v)=q(u+v)+q(u)+q(v)+q(0)$ is alternating and bilinear. For any two zeros $p,p+d$ of $q$ the affine permutation
```math
p+y\ \longmapsto\ p+y+(1+B(y,d))d
```
interchanges these two points and preserves $q$. In fact $q(p+y+d)+q(p+y)=B(y,d)$, and $B(d,d)=0$ makes the operation an involution. Thus the affine automorphisms preserving the zero set act transitively on it. This holds on a restricted affine ambient space with its induced coordinates as well.

For a nonempty zero set of size $s$ on an $`m`$-flat, choose a contained $`d`$-flat. Its orbit under these automorphisms covers every zero equally often. Assign each orbit member the reciprocal of this incidence count. The weighted sum of the flat indicators equals the zero-set indicator pointwise. Counting incidences gives total weight $s/2^d$. For any $a\ge1$, replacing the ambient flat by this weighted family increases no potential $a^m$ provided $s/2^d\le a^{m-d}$.

A symplectic basis of the polar form puts its nondegenerate part into $j$ pairs, with $2j$ its rank. To see this, choose $u,v$ with $B(u,v)=1$ and continue on the orthogonal complement of their span. Their pair-products have the same polar form as $q$, so the difference is affine. Translating the paired coordinates absorbs their linear coefficients. A nonconstant radical term becomes one additional coordinate $z$, and all other radical coordinates are free. Up to these free factors the zero sets are those in the table. Write $`P(x,y)=\sum_{i=1}^j x_i y_i`$.

| Equation | Ambient dimension $m$ | Size $s$ | Dimension $d$ of a largest contained flat | Required base $(s/2^d)^{1/(m-d)}$ |
|---|---:|---:|---:|---:|
| $P=0$ | $2j$ | $2^{2j-1}+2^{j-1}$ | $j$ | $((2^j+1)/2)^{1/j}$ |
| $P=1$ | $2j$ | $2^{2j-1}-2^{j-1}$ | $j-1$ | $(2^j-1)^{1/(j+1)}$ |
| $P=z$ | $2j+1$ | $2^{2j}$ | $j$ | $2^{j/(j+1)}$ |

The size in the first two rows follows by fixing $x$, including the special case $x=0$. In the first row take $y=0$. In the second take $`x=y=e_1`$ and allow the last $j-1$ coordinates of $y$ to vary. On a constant flat its direction is isotropic for $B$, hence has dimension at most $j$ in the paired coordinates. For each isotropic $`j`$-space $U$, the function $P$ is affine on its cosets. Its linear part on each coset differs from that on $U$ by the functional $`B(t,\cdot)|_U`$. These functionals run once through the dual as $t$ runs through coset representatives. Exactly one coset is constant. The sum of $(-1)^P$ on the whole space is $2^j$, and all other cosets contribute zero. The constant coset therefore has value zero. This proves the bound in the second row. A flat in the graph $P=z$ projects injectively to a flat on which $P$ is affine, so its dimension is at most $j$. The choice $y=z=0$ attains it. Free factors increase $m$ and $d$ by the same amount and multiply $s$ accordingly. A nonconstant affine equation restricts to a single hyperplane, and a constant equation leaves the ambient flat or the empty set.

At $j=1$ the largest base is $3/2$. For $j\ge2$ the third row dominates. For the first row this reduces to $(1+2^{-j})^{j+1}\le2$. At $j=2$ use $(5/4)^3=125/64$. For $j\ge3$ use $(j+1)2^{-j}\le1/2\lt \ln2$. For the second row use $2^j-1\lt 2^j$. The largest base over all ranks $2j\le2r$ is therefore $`a_r`$.


<a id="quad-affinethreshold--from-one-equation-to-the-whole-variety"></a>

#### From one equation to the whole variety

Begin with the full space with weight one. At each equation, replace each current flat by its weighted cover of the surviving points and multiply the weights. Affine restriction does not increase polar rank. At each stage the weighted indicator is exactly the indicator of the points satisfying the equations already processed, and $`\sum_F w_F a_r^{\dim F}`$ is at most $`a_r^n`$. Empty sections contribute zero. On the final flats of dimension less than $k$, the total weighted number of points is at most
```math
\sum_{\dim F\lt k} w_F a_r^{\dim F}(2/a_r)^{k-1}\le B_r(n,k).
```
Every larger flat partitions into $`k`$-flats and has at least a $\gamma$ fraction of each color. Sum with the weights to obtain Theorem 1. The tree of flats can be exponentially large. The point evaluator used in the theorem is Li's explicit extractor and uses no such tree. The rank-two case also has a direct proof with three or six affine lines. The $3/2$ local branching factor occurs in Arvind and Guruswami's randomized search algorithm for 2-Sub-Sat. [Arvind and Guruswami, Theorem 15 and Remark 16](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.IPEC.2021.5)


<a id="quad-affinethreshold--matching-examples-with-random-affine-maps"></a>

#### Matching examples with random affine maps

Fix an allowed set $`S\subseteq\mathbb F_2^m`$ of constant arity $m$. Let $p=|S|/2^m$, and let $c=m-d$, where $d$ is its largest contained affine dimension. Intersect $t$ independent inverse images of $S$ under uniform affine maps $`\mathbb F_2^n\to\mathbb F_2^m`$, with all linear and constant coefficients sampled independently. The surviving count $X$ has mean $\mu=2^np^t$ and variance $2^np^t(1-p^t)\le\mu$. Indeed distinct input points have independent uniform image values under one map, by linear independence of their augmented coordinate vectors $(1,x)$. Chebyshev gives $`\Pr[X\lt \mu/2]\le4/\mu`$.

Let $M$ be the number of nonempty affine flats contained in $S$. For any fixed $`k`$-flat, its image is a flat. If all image points belong to $S$, then the images of its $k+1$ affine basis points lie together in one of these $M$ flats. Their images are independent and uniform. The probability for one constraint is at most $M2^{-c(k+1)}$. There are at most $`4\,2^{(k+1)(n-k)}`$ affine $`k`$-flats, using the Gaussian binomial formula and $`\prod_{i\ge1}(1-2^{-i})\gt 1/4`$. The product bound already follows by multiplying the first three factors and bounding the tail below by $`1-\sum_{i\ge4}2^{-i}`$. For large $k$ choose
```math
t=\left\lceil\frac{(k+1)(n-k)+5}{c(k+1)-\log_2 M}\right\rceil
 = n/c+O(n/k+k).
```
The expected number of surviving $`k`$-flats is at most $1/8$. For $r=1$ use $`S=\{xy=0\}`$, with $p=3/4,c=1$. For $r\ge2$ use $`S=\{P=z\}`$ with $j=r$, so $p=1/2,c=r+1$. Each inverse image is given by one quadratic of rank at most $2r$. In both cases $`\log_2\mu=n\log_2 a_r+O(n/k+k)`$. With positive probability $X\ge\mu/2$ and no $`k`$-flat survives. The functions and equations asserting existence here use sampled coefficients. Their uniform selection in polynomial time would require a further argument.


<a id="quad-affinethreshold--excluding-arbitrary-large-sumsets-at-rank-two"></a>

#### Excluding arbitrary large sumsets at rank two

For rank two take $t=n+\lceil4n/k\rceil$ independent products $`\alpha_i\beta_i=0`$ of uniform affine forms. If $A+B\subseteq V$, the parity of $`q_i`$ at the four points $a+b,a'+b,a+b',a'+b'$ gives $`B_i(a+a',b+b')=0`$. Bilinearity extends this identity to the spans of all the differences. If each set has size at least $2^k$, choose $`k`$-dimensional subspaces $U,W$ in the respective spans. Let $d=\dim(U+W)$, between $k$ and $2k$. For a single equation let $L$ be the linear map to $`\mathbb F_2^2`$ given by the two homogeneous factors. The polar form on a pair of vectors is the determinant of their $`L`$-images. Its vanishing on $U\times W$ requires $L(U)=0$, or $L(W)=0$, or $L(U+W)$ contained in a one-dimensional subspace. The first two events each have probability $2^{-2k}$. Each of the three possible lines in the last event has probability $2^{-d}$. The total is at most $5\cdot2^{-d}$.

For each $d$ there are at most $`64\,2^{d(n-d)+2k(d-k)}`$ choices of $(U,W)$, by choosing a $`d`$-space and then two $`k`$-spaces inside it. Thus the probability any such pair survives is at most
```math
\sum_{d=k}^{\min(2k,n)}64\,2^{-(t-n)d+t\log_2 5+2k^2}.
```
For $`k=\lceil C\log_2 n\rceil`$ this is $2^{-\Omega(n)}$, since $(t-n)d\ge4n$, $t=n+o(n)$ and $k^2=o(n)$. The same variance bound gives $|V|\ge2^{n-1}(3/4)^t$ with high probability. A $`k`$-flat itself contains a sum of two $`2^k`$-element sets, so this proves both exclusions on the same systems. The conclusion excludes a proof that needs a large sumset wholly contained in each variety. Extractor values on a set can still be balanced even when that set contains no such sumset.

For the flat case alone there is also an exact one-equation probability. On a $`k`$-flat the two restricted factors are independent uniform affine forms among $D=2^{k+1}$ possibilities each. Their product vanishes identically precisely when the first is zero, the second is zero, or their sum is the constant one. The three events have size $D$ each, with three distinct pairwise intersections and empty triple intersection. The probability is $(3D-3)/D^2$.


<a id="quad-affinethreshold--how-much-probability-can-a-sumset-source-put-on-the-variety"></a>

#### How much probability can a sumset source put on the variety?

Suppose the polars admit no cross-orthogonal pair of $`k`$-spaces as in the preceding argument. Let $X,Y$ be independent sources, each with maximum atom at most $2^{-h}$, and put $`p=\Pr[X+Y\in V]`$. Draw independent copies $`X_0,\ldots,X_k`$ of $X$. The expected $`Y`$-mass of their common neighborhood $`\{y:X_i+y\in V\ \forall i\}`$ is $`\mathbb E_y\Pr_X[X+y\in V]^{k+1}\ge p^{k+1}`$ by convexity. The probability the $`X_i`$ are affinely dependent is at most $(2^k-1)2^{-h}$, by exposing each sample and counting the points in the affine span of the previous ones. For an independent tuple, the common neighborhood has affine dimension less than $k$ if it is nonempty. Otherwise the same four-corner identity supplies forbidden spaces $U,W$. Its mass is therefore at most $2^{k-1-h}$. Combining gives
```math
p\le\min\{1,[(3\cdot2^{k-1}-1)2^{-h}]^{1/(k+1)}\}.
```
Now set $`k=\lceil\sqrt{\log_2 n}\rceil`$, $t=n+\lceil4n/k\rceil$, and $`h\ge C\log_2 n`$. The preceding pair count still applies. With probability tending to one the same variety has size at least $`2^{(\log_2(3/2)-o(1))n}`$ and *every* such sumset source assigns it mass at most $`2^{-\Omega_C(\sqrt{\log n})}`$. Overwriting any one-bit sumset extractor with zero on this one variety increases its error on these sources by at most that amount. Thus the numerical sumset-extraction guarantee, even for all such sources, is compatible with a monochromatic rank-two variety of this size. Describing the sampled constraints takes $O(n^2)$ advice bits and evaluating them takes polynomial time given those bits. The existence proof at this sharp exponent does not select them uniformly.


<a id="quad-affinethreshold--two-deterministic-constructions-at-different-running-times"></a>

#### Two deterministic constructions at different running times

For every fixed $`\varepsilon\gt 0`$ one can construct such a variety with at least $`2^{(\log_2(3/2)-\varepsilon)n}`$ points deterministically in $`2^{O_\varepsilon(n)}`$ time for all sufficiently large $n$. Take a sufficiently large *constant* $k$ and use $t=n+\lceil4n/k\rceil$. The bound on cross-orthogonal pairs is exponentially small if $`4\gt (1+4/k)\log_2 5`$. The expected point count $\mu=2^n(3/4)^t$ satisfies $`\mu/2\ge2^{(\log_2(3/2)-\varepsilon)n}`$ by increasing $k$. If $Z$ counts the forbidden subspace pairs and $X$ counts the surviving points, the random variable
```math
Z+4(X-\mu)^2/\mu^2
```
has expectation less than one. Fix one affine coefficient at a time to minimize its conditional expectation. Compute it exactly by enumerating the candidate pairs of $`k`$-spaces for $Z$, and all ordered point pairs for $X^2$. For each test the probability factors over the independently completed equations. Enumerating the unfixed coefficients in one equation takes at most $2^{2n+2}$ trials, regardless of the number of other equations. The rational counts have polynomial bit length. There are $2^{O(kn)}$ space pairs and $O(n^2)$ fixing steps, giving the claimed running time. At completion $Z=0$ and $`X\gt \mu/2`$. For $`h\ge C\log_2 n`$ every sumset source now has mass $`O_{k}(n^{-C/(k+1)})`$ on the variety. This is a uniform construction polynomial in the length of a full truth table.

For polynomial time *in the input dimension*, the explicit Sidon construction earlier in the volume gives $2^{\lfloor n/12\rfloor}$ points. Its $R$ graph equations $y=ab$ each become the two pure-product equations $(1+a)y=0$ and $a(b+y)=0$. Each of the $n-\lfloor n/12\rfloor-R$ zero-padding equations is already a product with the constant one. Thus at most $2n$ pure-product constraints suffice. The Sidon intersection bound gives mass at most $`\sqrt{3}\,2^{-h/2}`$ on every sumset source. Overwriting Li's bit on this graph is consequently uniform polynomial time even with the pure-product restriction. Obtaining the same runtime near the sharp rate is an open uniformity question. [Explicit Sidon construction](page-2.md#quad-sumset-obstruction)

The accompanying Lean file checks the conversion of $ab=c$ into two product constraints, the exact $2^t$ multiplicity of the unpruned three-choice affine expansion on solutions of $t$ product equations, the involution identities under the displayed translation laws, and the scaled short-flat and color inequalities. The classification and the probabilistic and algorithmic asymptotics above are mathematical proofs. A separate exhaustive checker tests 2,200 quadrics, the incidence formulas on all 307 four-bit affine flats, and the cross-polar estimate for all 1,225 ordered pairs of two-spaces against all 256 linear maps to $`\mathbb F_2^2`$. [Lean verification](../../sources/rounds-9-12.md#src-round11-geometry-fractionalaffine-lean) · [Finite calculation](../../sources/rounds-9-12.md#src-round11-geometry-check-affine-threshold-py)

<a id="quad-fieldcurvecriterion"></a>

### 6.14  A uniform bit on field curves inside binary rank-two varieties

A single polynomial-time bit takes each color on at least $0.3q/D$ distinct rows of every binary set whose designated field-coordinate projection contains the image of a nonconstant degree-$`D`$ polynomial curve over $`\mathbb F_q`$. At fixed $D$ we can take $`q=\Theta_D(n^2)`$ for $n$ binary inputs. The construction handles every field-affine placement of the curve in the visible coordinates. The other binary coordinates may include arbitrary witnesses. A lifted four-coordinate BCH curve gives an actual one-product system in the gate theorem's equation budget with neither an affine plane nor a quadratic source supported on five points.

Extraction from polynomial images over large fields has a general theory. Guo, Volk, Jalan and Zuckerman's Theorem 1 treats finite fields of arbitrary characteristic and gives many output bits under its geometric and field-size hypotheses. Here a one-variable character bound gives a short one-bit proof at a specified quadratic field-size scale and a binary rank-two realization. [Guo, Volk, Jalan and Zuckerman, Theorem 1](https://arxiv.org/pdf/2211.14497)


<a id="quad-fieldcurvecriterion--the-evaluator-and-its-bound"></a>

#### The evaluator and its bound

Fix $D\ge1$, an odd prime $`\ell\gt D`$, a power $q=2^m$ with $\ell\mid q-1$, and $t\ge1$ visible field words. Choose successive positive integers $`e_i`$ greedily in increasing order, skipping multiples of $\ell$ and requiring the sets $`e_i\{1,\ldots,D\}`$ to be pairwise disjoint. A previous exponent forbids at most $D^2$ integers, since an equality would read $`je_i=he`$ with $1\le j,h\le D$. There are more than $(t-1)D^2$ nonmultiples of $\ell$ in the first $2D^2t$ positive integers. Thus $`e_t\le2D^2t`$. Set

```math
P(z)=\sum_{i=1}^t z_i^{e_i},\qquad L=D e_t\le2D^3t.
```

Fix a generator $\zeta$ of the $`\ell`$th roots of unity. Label $z$ by one when $P(z)\ne0$ and $P(z)^{(q-1)/\ell}$ belongs to $`\{\zeta^j:0\le j\lt (\ell-1)/2\}`$. Label all other inputs by zero. For any polynomial curve $`C(T)=(C_1(T),\ldots,C_t(T))`$ of positive degree at most $D$, the degree $a$ of $G(T)=P(C(T))$ is the largest $`e_i\deg C_i`$ among nonconstant coordinates. Its leading term is unique, $1\le a\le L$ and $\ell\nmid a$. Thus $G$ is not a scalar times an $`\ell`$th power, even over the algebraic closure.

Let $Z$ be its number of field roots. For each class $j$, its parameter count $`N_j`$ satisfies

```math
\left|N_j-\frac{q-Z}{\ell}\right|
\le \frac{\ell-1}{\ell}(a-1)\sqrt q,\qquad Z\le a.
```

Indeed, orthogonality expresses the indicator of a class as the average of the $\ell$ powers of a multiplicative character. Extend the characters by zero at zero. Every nonprincipal power has order $\ell$, and its character sum on $G$ has magnitude at most $(a-1)\sqrt q$ by Weil's bound. The principal contribution is $q-Z$. [Weil, On Some Exponential Sums](https://pmc.ncbi.nlm.nih.gov/articles/PMC1079093/) · [Multiplicative form, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf)

With $\rho=(\ell-1)/(2\ell)$ we obtain

```math
\left|\Pr_{u\in\mathbb F_q}[H(C(u))=1]-\rho\right|
\le \frac{a}{q}+\frac{\ell(a-1)}{2\sqrt q}.
```

In particular $\sqrt q\ge32\ell L$ gives **at least $0.3q$ parameters of each color** for every such curve. Here $`\rho\in[1/3,1/2)`$ and the error is at most $`1/64+1/1024`$. One nonconstant coordinate has degree at most $`D`$, so no image point has more than $`D`$ preimages. If a set $`V`$ merely has $`\pi(V)\supseteq C(\mathbb F_q)`$ under the fixed projection, choose one lift of each visible image point. This gives at least $`0.3q/D`$ distinct points of each color. If the projection contains all except $`u_0`$ parameter values, the lower bound becomes $`(0.3q-u_0)/D`$. Any normalizing factor for a fraction of the full $`V`$ must also account for its other points. For a prescribed constant error $`\epsilon\gt 0`$ one can take $`\ell`$ large compared with $`1/\epsilon`$ and increase $`q`$ in the displayed estimate.

**One family at every input length.** Let $r$ be the multiplicative order of $2$ modulo $\ell$ and $m$ the smallest positive multiple of $r$ satisfying $`2^m\ge[64\ell D^3(n+1)]^2`$. Use the first $tm$ binary coordinates in $t=\lfloor n/(2m)\rfloor$ consecutive field blocks. If $t=0$, output zero. Otherwise the preceding inequality holds and $`q\le2^r[64\ell D^3(n+1)]^2`$. Construct the first monic irreducible polynomial in degree $m$ by trial division and pick the first generator of $`\mathbb F_q^\times`$ by enumeration in the chosen ordering. Its power $(q-1)/\ell$ fixes $\zeta$. All of these procedures, the greedy exponent construction and binary powering cost polynomial time in $n$, since $`q=\Theta_D(n^2)`$ for the chosen fixed prime. Using any fixed irreducible polynomial and generator in a finite example gives the identical bounds.


<a id="quad-fieldcurvecriterion--relative-counts-on-weighted-multiplicative-orbits"></a>

#### Relative counts on weighted multiplicative orbits

Suppose the fiber sizes $`|\{x\in V:\pi(x)=z\}|`$ are invariant under the following action of $`u\in\mathbb F_q^\times`$. In some fixed, possibly unknown invertible field-affine coordinates on the visible $t$ words, the action sends $`z_i`$ to $`u^{d_i}z_i`$, with $`1\le d_i\le D`$. Each orbit through a nonzero vector in these coordinates is the image of a nonconstant degree-$`\le D`$ curve on $`\mathbb F_q^\times`$. This follows by applying the inverse affine change to $`(u^{d_i}z_i)_i`$. The orbit map has constant multiplicity by the orbit-stabilizer theorem, including when some weights have common divisors with $q-1$. Dropping the parameter $u=0$ removes at most one of each color. Each color therefore has probability at least $(0.3q-1)/(q-1)$ on each nonfixed orbit. The hypothesis on fiber sizes makes the visible projection of the uniform distribution on $V$ uniform on each orbit after conditioning on that orbit. If the fixed-center fiber has probability $\theta$, each color has probability at least

```math
(1-\theta)(0.3q-1)/(q-1)
```

on $V$. This criterion does not need a parametrization of the auxiliary bit values.


<a id="quad-fieldcurvecriterion--an-actual-rank-two-variety-covered-by-the-criterion"></a>

#### An actual rank-two variety covered by the criterion

Take $D=7$ and $t\ge4$. For $`s\in\mathbb F_q`$ and any injective field-affine map $`A:\mathbb F_q^4\to\mathbb F_q^t`$, prescribe the visible words

```math
C(s)=A(s,s^3,s^5,s^7).
```

For all sufficiently large $n$, reserve $m$ hidden payload bits and $3m^2$ hidden product bits. Three schoolbook multiplications suffice, namely $s\cdot s^2$, $s\cdot s^4$, and $s^3\cdot s^4$. Frobenius powers and reduction coefficients are binary linear. Each product bit is uniquely defined by one equation $`y+L_1 L_2=0`$ with binary affine forms in predecessors. The field products are linear combinations of their product bits. Define each visible bit by its prescribed affine combination of these and payload bits, and fix all unused coordinates to zero. The hidden half has room since $m=O(\log n)$ and $3m^2+m\le n/2$ eventually. Every bit except the $m$ payload bits has exactly one defining equation, giving **$`n-m`$ rank-two-or-affine equations, exactly $q$ points and at least $0.3q$ of each color**. This meets the checked $K=\lceil(102n+50)/50\rceil$ equation budget.

The variety contains no nonempty even set of at most eight distinct points with XOR zero. Otherwise injectivity of the affine placement reduces its zero sum to that of the four original field words, affineness preserving even sums. The powers $1,3,5,7$ sum to zero over the distinct parameters, and squaring supplies $2,4,6$. Even cardinality supplies power zero. The first as many of columns $0,\ldots,7$ as there are parameters form an invertible Vandermonde matrix, contradicting its product with the all-ones vector being zero. Four distinct points in an additive rectangle would violate this property. A quadratic map supported on this variety has vanishing third derivative, so on each three-cube every distinct output occurs an even number of times. Each output-fiber indicator thus has Boolean degree at most two. Its nonzero weight is at least $1/4$, giving at most four possible outputs. This is the earlier eight-point argument applied to an explicit family on which the field bit has a positive guarantee. [Earlier source-avoidance argument](page-1.md#quad-varieties-versus-sources)

The fixed projection is essential. Holding every visible coordinate at zero gives an affine flat of dimension $n-tm\ge n/2$ on which this bit is zero. Arbitrary binary-affine changes of coordinates also need not preserve low degree over $`\mathbb F_q`$. The universal rank-two bit and realizability of these particular curves as branches in minimum circuits remain open. The known exact $4n-O(\log n)$ gate lower bound for Li's separate affine-extractor bit follows from Mishra and Santhanam's Theorem 4.1 and requires no field-curve hypothesis. [Weighted rank-two theorem](../../sources/rank-two-lean.md#src-ranklean-rank-two-patch) · [Mishra and Santhanam, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="quad-fieldcurvecriterion--finite-checks"></a>

#### Finite checks

Run Python 3.10 or later with the companion script. It exhausts all 65,280 nonconstant two-word affine curves over $`\mathbb F_{16}`$ and all 4,080 nonconstant degree-at-most-two polynomials in one word. In both tests the order-three bit takes value one on two through eight of the sixteen parameters. Over $`\mathbb F_{1024}`$ it checks every parameter for 36 specified injective affine placements of the four-word BCH curve. The order-eleven half-class bit gives 430 through 486 ones. The binary-field graph fixture over $`\mathbb F_{16}`$ has 68 variables, 64 one-product equations and exactly 16 uniquely determined words. All 2,517 subsets of up to four projected words were checked for collisions of equal-parity XOR sums.

There is a nonvacuous finite uniform estimate at $q=65{,}536$. Use order three and exponents $(5,8,10,11)$ in the four visible BCH words. Their products with $`\{1,3,5,7\}`$ are all distinct. In any invertible field-affine placement at least one coordinate has degree seven. Since $3\cdot11\lt 7\cdot5$, the unique winning degree cannot be a multiple of three and is at most 77. The character estimate above guarantees at least $\lceil(65536-77-2\cdot76\cdot256)/3\rceil=8{,}849$ of each color on **every** such placement. The identity placement has exactly 21,860 ones. This specialized estimate needs $\ell\nmid\deg G$ only, and verifies that condition directly. [Finite checker](../../sources/rounds-9-12.md#src-round10-extractor-check-field-curves-py)

<a id="quad-sidonpatch"></a>

### 6.15  One bit for sumsets and lifted field curves

There is one explicit bit on $n$ binary inputs which retains Li's guarantee on **all** sumset and affine sources, up to an exponentially small additive term in their entropy, and also colors every lifted field curve in the class below. The class contains at least $2^{\Omega(\sqrt n)}$ distinct large rank-two varieties without any affine plane or quadratic source supported on five points. A different legal rank-two variety of size $2^{\Omega(\sqrt n/\log n)}$ is monochromatic for the very same bit. These two results isolate the scope of the construction. A separate transfer below proves that the general and rank-two construction questions at *some polynomial support* are equivalent.


<a id="quad-sidonpatch--changing-a-bit-on-a-sidon-set"></a>

#### Changing a bit on a Sidon set

Let $p$ be the largest integer with $N(p)=p+\binom p2\le n$. Define

```math
J(x)=(x_1,\ldots,x_p,\,(x_ix_j)_{i\lt j},\,0^{n-N(p)}),\qquad
S=J(\mathbb F_2^p).
```

The image is recognizable in $O(n)$ binary operations. It has exactly $n-p$ one-product or affine equations, one defining each product or padding coordinate from the original bits. Every nonzero difference in $S-S$ has at most two **ordered** representations. Indeed, a represented difference must have nonzero first component $w$. For a pair $J(x),J(x+w)$ the product-coordinate difference is $`w_i x_j+w_j x_i+w_iw_j`$. Choose $j$ with $`w_j=1`$. The differences determine $`x_i+w_i x_j`$ for each $i\ne j$. The two possible values of $`x_j`$ yield exactly the two orderings of the same unordered pair. Thus $S$ is a Sidon set in the binary convention.

For independent sources $X,Y$ with min-entropies $`k_X,k_Y`$, respectively, write $`u=\Pr[X+Y\in S]`$. With $X'$ an independent copy of $X$, Jensen's inequality conditional on $Y$ gives

```math
u^2\le\Pr[X+Y\in S,\ X'+Y\in S]
\le 2^{-k_X}+2^{1-k_Y}.
```

For equal $X,X'$ use the collision probability bound. For distinct $X,X'$, at most two values of $Y$ satisfy both conditions. In particular $`u\le\sqrt3\,2^{-k/2}`$ when both min-entropies are at least $k$. The same holds on every $`k`$-dimensional affine source since the uniform distribution on $a+U$ is the sum of independent uniforms on $a+U$ and $U$.

Use Li's one-bit sumset extractor $`H_0`$ with constant error $\epsilon\lt 1/2$ and entropy threshold $`k_0=C_\epsilon\log_2 n`$. On $S$ replace its value by the field bit of the first $p$ coordinates. Everywhere else keep $`H_0`$. Call the resulting bit $H$. The change in its output probability on each of these sources is at most $u$. Thus for **all** $`k\ge k_0`$, its output differs from a uniform bit by at most $`\epsilon+\sqrt3\,2^{-k/2}`$. In particular the patched bit remains an affine disperser at dimension $O(\log n)$, so Mishra and Santhanam's existing exact $4n-O(\log n)$ lower bound applies to it as well. [Li, Theorem 1.7](https://arxiv.org/pdf/2303.06802) · [Mishra and Santhanam, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)


<a id="quad-sidonpatch--which-additional-rank-two-sets-does-this-bit-cover"></a>

#### Which additional rank-two sets does this bit cover?

Use the field evaluator defined in the companion note with fixed $D\ge7$, prime $`\ell\gt D`$, and $m$ the least positive multiple of $`\mathrm{ord}_{\ell}(2)`$ such that $`q=2^m\ge[64\ell D^3(n+1)]^2`$. This time use **all** $t=\lfloor p/m\rfloor$ complete field words of the $p$ data bits. Extend the field bit by zero at small lengths with $t=0$. Its computation and shell membership test both take polynomial time in $n$. For every set $V$, apply the field-curve criterion to $V\cap S$. If the projection of this intersection onto those $t$ field words contains a nonconstant degree-$`\le D`$ field curve, $H$ has at least $0.3q/D$ points of each color on $V$. The same projection and field bit handle every such curve. [Explicit field-curve theorem and constants](#quad-fieldcurvecriterion)

Here are qualifying varieties with actual rank-two presentations. Identify four words with $B(s)=(s,s^3,s^5,s^7)$, $`s\in\mathbb F_q`$, and use any injective field-affine placement $`A:\mathbb F_q^4\to\mathbb F_q^t`$ when $t\ge4$. In the first $p$ bits take $A(B(s))$ and fix any incomplete word to zero. Lift each of these $q$ points by $J$. Inside $S$ any binary quadratic on the $p$ data bits is a *single affine equation* in the lifted coordinates, by reading its included product terms. The image of $A$ requires $(t-4)m$ binary affine equations; an affine left inverse then gives the four words. The equations requiring the last three to equal the first cubed, the first to the fifth power, and the first to the seventh power use $3m$ binary quadratics. Indeed they are field products of the first word with its square, the first with its fourth power, and the third power with the fourth power. Compose with the affine left inverse before linearizing. Including the $p-tm$ padding equations and the shell, the total is

```math
(n-p)+(t-4)m+3m+(p-tm)=n-m .
```

The source has $`q=\Theta_D(n^2)`$ points and at least $0.3q$ of each color. To count distinct examples take $A(v)=(v,Mv)$ for every $(t-4)\times4$ field matrix $M$. Two different matrices yield different sets since a nonzero linear combination of $s,s^3,s^5,s^7$ has degree at most seven and cannot vanish at all $`q\gt 7`$ parameters. The count $q^{4(t-4)}$ is $2^{\Omega(\sqrt n)}$. The Vandermonde calculation in the field-curve note shows that no nonempty even set of at most eight distinct visible words sums to zero. The same is true of their lifts, so a quadratic map supported on any one of these sets has at most four images. This property holds for the whole family of injective affine placements. The proof of color balance uses the fixed formula on $S$ and does not enumerate the placements.

There is also a monochromatic legal set inside $S$. In every complete field block allow just the two field constants $0,1$, impose even parity on the resulting $t$ bits and fix any incomplete block to zero. Each block power then equals that block's binary value. The field evaluator's polynomial is zero on every such input, so $H=0$ on every lift. This set has $2^{t-1}$ points and $(n-p)+(p-t+1)=n-t+1$ equations for $t\ge1$. It gives the claimed superpolynomial failure at $t=\Theta(\sqrt n/\log n)$. The simultaneous construction therefore supplies a concrete extension of the sumset guarantee while leaving universal dispersal open.


<a id="quad-sidonpatch--the-two-uniform-polynomial-support-questions-are-equivalent"></a>

#### The two uniform polynomial-support questions are equivalent

Use $p$ for the arity of the *ordinary* quadratic problem and $N=p+\binom p2$ for the arity of the rank-two problem, with $p\ge1$. Suppose an explicit bit $`R_N`$ disperses every set given by at most $`K_R(N)`$ one-product-plus-affine equations, at support $`s_R(N)`$. Define the unrestricted-quadratic candidate by $`F_p(x)=R_N(J(x))`$, with no padding in $J$. For every nonempty ordinary common zero set $U$, $J(U)$ is exactly the shell intersected with affine equations expressing the original quadratics. Its size and each color count are preserved. One may control the number of equations in either of two ways.

- In the $N+1$ dimensional space of squarefree polynomials of degree at most two (including the constant), choose a basis of the span of the ordinary list. This requires at most $N+1$ equations. Together with the $N-p$ product equations the total is at most $2N-p+1\le2N$. This elementary argument fits the checked budget $`K_R(N)=\lceil(102N+50)/50\rceil`$.
- Alternatively, $p$ linear combinations of the original equations suffice for the same nonempty zero set. Choose each combination uniformly and independently. A fixed outside point survives with probability $2^{-p}$. There are fewer than $2^p$ outside points, so some choice leaves none. In the empty case a constant contradiction suffices. Thus $`K_R(N)\ge N`$ suffices. This existential description is used only in proving the universal guarantee; evaluation of $`F_p`$ never searches for the combinations.

The converse holds at the same arity and support because each rank-two equation is an ordinary quadratic. The transfer works for an absolute minority count $`b_R(N)`$, and for relative balance on the whole set, with the same color guarantee. Uniform polynomial evaluation is preserved in both directions. At support $`s_R(N)=O(N^d)`$ the resulting ordinary threshold is $O(p^{2d})$. The sharp-order restricted threshold $O(N^2)$ would therefore give $O(p^4)$ by this lift. In particular, existence at **some** polynomial threshold is equivalent. The transfer does not identify the optimal exponents or yield an ordinary cubic threshold from a restricted quadratic one. For a subexponential ordinary threshold this argument needs $`\log_2 s_R(N(p))=o(p)`$, equivalently $o(\sqrt{N(p)})$ on the lifted lengths. A general $2^{o(N)}$ restricted bound alone gives no such conclusion. [Rank-two predicate, weighted gate implication and counting scale](page-1.md#quad-rank-two-gate-elimination)

The finite checker tests the Sidon mass inequality on every pair of nonempty subsets of the eight-point ambient cube, all ordinary quadratic common zero sets on three data bits and the lifted parity obstruction. It checks these finite steps directly; the uniform selection of Li's bit uses the cited theorem. [Finite checker](../../sources/rounds-9-12.md#src-round10-extractor-check-sidon-patch-py)

<a id="quad-blockcombiner"></a>

### 6.16  A limit on combining bits computed on separate input blocks

Partition the binary input into blocks of widths $`b_i\ge2`$ with $`\sum_i b_i=n`$. Each party sees only its block and the public transcript. Consider any deterministic adaptive protocol exchanging at most $C$ binary messages in total, whose output is determined by the transcript. This includes sending independent scalar or vector summaries to any Boolean combiner. It also includes choosing the next party and its local query as functions of previous messages. If a party privately computes the final bit, count that bit as one additional message.

Fix a set $`Y_i`$ in block $i$ such that every subset of $`Y_i`$ is exactly the zero set, in the full block, of at most $`k_i`$ one-product-plus-affine equations. These equations have the form $AB+L=0$ with affine binary forms. Put

```math
Q=\prod_i|Y_i|,\qquad K_0=\sum_i k_i.
```

**Monochromatic set.** Every such protocol has a monochromatic variety on at least $\lceil Q/2^C\rceil$ points using at most $`K_0`$ rank-two-or-affine equations. More generally, the same holds with $`K_0+J`$ equations if up to $J$ of its queries on each path are arbitrary rank-two tests of the entire input and $C$ counts *all* communicated outcomes, including those queries.

For any transcript, the local responses fix a subset of each party's alphabet, independently of the other parties once all messages are specified. On the grid $`\prod_i Y_i`$ the cell is therefore a product of local subsets, intersected with the at most $J$ stated global equations or their complements. Every such product is realizable using the $`K_0`$ local equations, even when one local subset is empty. A binary protocol of depth $C$ has at most $2^C$ transcripts and their cells partition all $Q$ grid points. A largest cell gives the claim. The same argument works after translating each grid independently and under any fixed invertible binary-affine reparametrization of the ambient input. Such changes preserve one-product-plus-affine equations.


<a id="quad-blockcombiner--explicit-block-capacities"></a>

#### Explicit block capacities

One needs no auxiliary coordinates for a simple grid. In a block of width $b$, split the coordinates into lengths $u=\lfloor b/2\rfloor$, $v=\lceil b/2\rceil$ and take $Y$ to be all pairs of one-hot vectors. Then $|Y|=uv$ and $k\le b+u$. In each half, enforce odd parity and impose $`x_j\sum_{i\lt j}x_i=0`$ for every position after the first. A second one would violate its equation, so this enforces exactly one. The two halves together cost $b$ equations. For each position $i$ in the first half, forbid precisely its unwanted partners by $`x_i\sum_{j:(i,j)\ {\rm unwanted}} y_j=0`$. These $u$ tests select any subset of the $uv$ pairs. Thus $`K_0\le3n/2`$ and up to $`\lceil(102n+50)/50\rceil-K_0`$ global rank-two tests fit in the weighted theorem's equation budget.

For larger blocks the previously constructed grouped grid gives $|Y|=(1/2-o(1))b^2$ with $k\le2b$. It introduces a small number of binary count coordinates *inside* each $`b`$-bit block. For a nonadaptive $`r_i`$-bit summary per block, choose the largest local fiber separately, obtaining the stronger integer bound $`\prod_i\lceil |Y_i|/2^{r_i}\rceil`$. In particular, if $`b_i=b=\Theta(\log n)`$ divides $n$ and each party sends one bit, the grouped construction supplies a monochromatic legal variety with

```math
\log_2|V|\ \ge\ \frac{n}{b}\bigl(2\log_2 b-2-o(1)\bigr).
```

This applies to every outer Boolean function, regardless of its gate count. The independent summaries can themselves be arbitrarily hard on their local inputs. For large blocks the bound is sublinear in $n$ and superlogarithmic, which already excludes polynomial support thresholds for this construction of a single bit. The full family of functions computed from a short list of candidates each seeing the entire input is outside this protocol model. [Grouped rank-two grid and equation count](page-1.md#quad-rank-two-gate-elimination)


<a id="quad-blockcombiner--how-many-hamming-edits-are-needed"></a>

#### How many Hamming edits are needed?

Suppose a target $h$ has at least $B$ points of each color on **every** legal variety of size at least $s\ge1$ using at most $`K_0`$ equations. Let $f$ be the output of a protocol as above using only local queries. Then

```math
\Pr_x[f(x)\ne h(x)]
\ \ge\ \frac{B}{3s-1}\max\!\left(0,\;1-\frac{2^C(s-1)}{Q}\right).
```

Fix any translation of the product grid. Transcript cells of size below $s$ contain at most $2^C(s-1)$ points in total. Each other cell is a rectangle and can be tiled by disjoint legal rectangles of sizes in $`[s,3s)`$. To construct the tiling, bisect a nonsingleton coordinate set as evenly as possible while the rectangle has size at least $`3s`$. Each child contains at least one third of its parent's points, hence at least $`s`$. The recursion terminates with the required tiles. Each tile has at least $`B`$ errors because $`f`$ is constant and the target has the stated two color counts. It therefore contributes errors on at least a $`B/(3s-1)`$ fraction of its points. Translating a fixed product grid uniformly makes every ambient input appear with probability $`Q/2^n`$. Averaging the tile bound over translations yields the inequality. If instead the target already has a $`\beta`$ share of each color on every large legal set, entire large cells directly yield the stronger prefactor $`\beta`$, including for the version with global queries when those additional equations are within the target's budget.

The inequalities concern any target satisfying these rank-two hypotheses. A separate exact gate theorem already gives $4n-O(\log n)$ for Li's explicit affine-extractor bit. Its hypotheses address affine flats and do not assert the universal rank-two property used for the edit estimate here. [Mishra and Santhanam, Theorem 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

The finite checker exhausts 598 local subset selectors on all rows across block widths two through six. It verifies 128 adaptive transcript rectangles in a twelve-bit fixture, tiles them into 256 large cells, and checks the translation accounting directly on all 4,096 shifts. The constructed finite target supplies both colors on the tested tiles; that test certifies the aggregation and does not assume a universal small finite extractor. [Finite checker](../../sources/rounds-9-12.md#src-round10-extractor-check-block-combiners-py)

<a id="quad-cubicthreshold"></a>

### 6.17  The optimal threshold order for quadratic-variety dispersal

Let $N=2^n$ and $K\ge n$. Among all Boolean colorings $h$ of $`\mathbb F_2^n`$, the smallest $s$ for which every common zero set of at most $K$ quadratic polynomials of size at least $s$ contains both colors is $\Theta(n^3)$. More generally, if each color must occur at least $b$ times, the optimal threshold is $\Theta(n^3+b)$, uniformly for $1\le b\le N/2$. Given the complete truth table of **any** coloring, a deterministic algorithm polynomial in $N$ finds equations for a monochromatic variety with $\Omega(n^3)$ points.

The lower bound uses the actual common-zero-set definition in the Lean repository. It makes the order of the repository's disperser existence threshold necessary. Finding a uniform, polynomial-in-$`n`$ point evaluator that attains the upper bound remains an explicit construction problem. [Repository definitions](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L553-L571) · [Golovnev and Kulikov's definitions and counting lemma](https://www.golovnev.org/papers/weighted.pdf)


<a id="quad-cubicthreshold--a-majority-color-has-many-complete-cosets"></a>

#### A majority color has many complete cosets

Fix $`A\subseteq\mathbb F_2^n`$ of density at least $1/2$. Take $`d=\lfloor\log_2(n/2)\rfloor`$ and $D=2^d$, so that $n/4\lt D\le n/2$. We first find a $`d`$-space $U$ for which the set $B$ of quotient elements representing cosets entirely contained in $A$ has density at least $2^{-D-1}$ in $`Q=\mathbb F_2^n/U`$.

Start with $`U_0=0`$. At stage $j$, the quotient has $`M_j=2^{n-j}`$ elements. Let $`B_j`$ be its complete cosets, $`a_j=|B_j|`$, and $`p_j=a_j/M_j`$. The mean of $`|B_j\cap(B_j+v)|`$ over the $`M_j-1`$ nonzero $v$ is $`a_j(a_j-1)/(M_j-1)`$ by counting ordered distinct pairs. Choose a maximizing $v$. Adjoin its lift to $`U_j`$. The complete cosets in the next quotient correspond to pairs in that intersection, so their density satisfies
```math
p_{j+1}\ \ge\ \frac{a_j(a_j-1)}{M_j(M_j-1)}
\ \ge\ p_j^2(1-1/a_j).
```

Here are error bounds for the iteration. Set $\delta=2^{-n/4}$ and take $n$ sufficiently large that $D\delta\le1/2$ and $n-d-D-1\ge n/4$. Inductively,
```math
p_j\ge 2^{-2^j}(1-\delta)^{2^j-1}\ge 2^{-2^j-1}\qquad(0\le j\le d).
```
The second inequality follows from $(1-\delta)^{D-1}\ge1-D\delta$. For the induction step, $`a_j=M_jp_j\ge2^{n-j-2^j-1}\ge2^{n/4}`$, so $`1/a_j\le\delta`$ and the displayed recurrence gives the bound at $j+1$. This proves $\rho:=|B|/|Q|\ge2^{-D-1}$. All choices can be made from the given table by enumerating shifts.


<a id="quad-cubicthreshold--a-short-list-of-linear-directions-meets-every-complete-coset-fiber"></a>

#### A short list of linear directions meets every complete-coset fiber

There is a subspace $W\le Q$ of dimension at most $`D+\lceil\log_2 n\rceil+2`$ such that $B+W=Q$. To see this, start with $W=0$ and uncovered set $C=Q\setminus B$. Enlarging $W$ by the direction $v$ replaces the uncovered set by $C\cap(C+v)$. Averaged over $v\in Q$, its density is the square of the old density. Choose a minimizing shift. As long as $C$ is nonempty, it is a proper subset and the shift strictly decreases its size, so the direction is outside the existing $W$. After at most $t$ steps the uncovered density is at most $(1-\rho)^{2^t}\le e^{-\rho 2^t}$. Taking $`t=D+\lceil\log_2 n\rceil+2`$ gives $`\rho 2^t\ge 2n\gt \ln|Q|`$, hence there are zero uncovered elements. This is a deterministic construction with an explicit table of $B$.

Choose a linear complement $Z$ so that $Q=Z\oplus W$. Write $q=\dim Z$. We have $q\ge n-D-O(\log n)$. For every $z\in Z$, some $w\in W$ has $z+w\in B$.


<a id="quad-cubicthreshold--selecting-many-complete-cosets-by-quadratic-equations"></a>

#### Selecting many complete cosets by quadratic equations

First use an elementary interpolation set in $Z$. Split its $q$ coordinates into blocks of sizes $u=\lfloor q/2\rfloor$ and $v=q-u$. Let $Y$ consist of words with at most one 1 in each block. The quadratic equations $`z_i z_j=0`$ for distinct coordinates of the same block define $Y$, and $|Y|=(u+1)(v+1)\ge q^2/4$. For a block, the indicator of its $`i`$th unit vector on this domain is $`z_i`$ and that of the zero vector is $`1+\sum_i z_i`$. The product of a left and a right indicator singles out any prescribed row of $Y$. These quadratics interpolate **every** binary labeling of $Y$.

For each $z\in Y$ select one $w(z)$ with $z+w(z)\in B$. In any fixed basis of $W$, each coordinate of $w(z)$ on $Y$ is the restriction of a quadratic $`P_i(z)`$. The graph specified by
```math
z\in Y,\qquad w_i=P_i(z)\quad(1\le i\le\dim W)
```
is therefore a quadratic variety in $Q$, of size $|Y|$, and lies entirely in $B$. Pull its equations back under $`\mathbb F_2^n\to Q`$. Composition with a linear map preserves degree at most two. Its inverse image $V$ lies in $A$, since each selected coset is completely inside $A$, and $|V|=D|Y|$.

For $`x=D/n\in(1/4,1/2]`$ one has $x(1-x)^2\ge1/8$, by evaluating the endpoints and the single interior maximum. Hence the one-hot construction alone gives
```math
|V|\ \ge\ (1/32-o(1))n^3.
```
An improved constant follows by substituting the weight-at-most-two interpolation set in the companion *Explicit candidates for quadratic-variety dispersal* note. In $q$ coordinates its cardinality is $q^2/2-O(q\log q)$ and it has the same interpolation property. The displayed lower bound then improves to $(1/16-o(1))n^3$. The cubic order follows already from the elementary grid.

Finally, any nonempty quadratic variety on $n$ bits can be represented by **at most $n$ equations**. An outsider has a nonzero vector of original equation values. It survives $n$ independent random linear combinations with probability $2^{-n}$. There are fewer than $2^n$ outsiders, so a list with none exists. Deterministically choose one combination at a time that removes at least half of the remaining outsiders. A uniform combination removes exactly half in expectation, and the conditional expectation for each successive coefficient can be computed from the residual vectors. After $n$ rounds no outsiders remain. The graph above was nonempty, so the resulting presentation is legal for every $K\ge n$.

All operations in the proof can be performed in deterministic time polynomial in $N$. Quotient bases and linear substitution cost polynomial time in $n$. The shift search can scan all pairs of quotient points, or compute all overlaps with a fast Walsh-Hadamard transform. The selector polynomials have explicit quadratic interpolation formulas. The output has at most $n$ quadratics, each described by $1+n+\binom n2$ bits.


<a id="quad-cubicthreshold--matching-upper-bound-and-the-extractor-threshold"></a>

#### Matching upper bound and the extractor threshold

Let $`D_2=1+n+\binom n2`$. There are $`2^{D_2}`$ scalar quadratic functions, and at most $`2^{nD_2}`$ quadratic varieties since equations can be compressed to $n$ and padded with zeros. In a uniformly random independent two-coloring, the chance that a fixed variety of $m$ points is monochromatic is $2^{1-m}$. Thus $`s=nD_2+2`$ suffices whenever $s\le N$. Applying the construction to a majority color gives the matching lower bound and proves the $\Theta(n^3)$ threshold.

Define $`s_*(n,K,b)`$ as the smallest integer $1\le s\le N$ achievable with at least $b$ of each color on each allowed $|V|\ge s$. It exists for $b\le N/2$ by taking any balanced table and $s=N$. The preceding lower bound applies for every $b\ge1$. Moreover, a binary linear space of size $`2^{\lceil\log_2 s\rceil}`$ is allowed, so $`2b\le 2^{\lceil\log_2 s\rceil}\lt 2s`$ for $s\ge1$. In particular $s\ge b$.

For the upper bound, take $`s_0=\max(4b,16(nD_2+2))`$. If $`s_0\le N`$, a fixed variety of size $`m\ge s_0`$ has expected $m/2$ points of each color. The binomial lower-tail bound gives $`\Pr[\text{some color occurs fewer than }b]\le2e^{-m/16}`$. A union bound over the varieties gives probability below one. If $`s_0\gt N`$, the balanced coloring at $s=N$ already gives $N=O(n^3+b)$. Together these estimates prove
```math
s_*(n,K,b)=\Theta(n^3+b)
\qquad(K\ge n,\ 1\le b\le2^{n-1}).
```
This order concerns the best possible threshold among all colorings, without an efficiency requirement. The uniform finder constructs an obstruction below the threshold from a supplied truth table. It does not construct a table meeting the upper bound.


<a id="quad-cubicthreshold--finite-checks"></a>

#### Finite checks

Run **check_cubic_threshold.py** alongside **check_algebraic_candidates.py**. The script forms fixed colorings from SHA-256 so results can be reproduced. It uses exact integer autocorrelations for all shifts, checks that every bit of the constructed equation vector has Boolean degree at most two, compresses the equations, and enumerates all ambient truth-table rows to check that their common zeros have the right size and color. The checks use the elementary one-hot construction.

| $n$ | Complete-coset dimension $d$ | Complete cosets in the quotient | Cover dimension | Interpolation points | Monochromatic points | Equations after compression |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 2 | 30 / 256 | 4 | 9 | 36 | 6 |
| 12 | 2 | 100 / 1,024 | 5 | 12 | 48 | 7 |
| 14 | 2 | 339 / 4,096 | 5 | 20 | 80 | 8 |
| 16 | 3 | 71 / 8,192 | 8 | 12 | 96 | 10 |

The finite rows describe individual specified truth tables. The all-coloring result is proved by the shift and interpolation arguments above.

The finder also accepts a supplied truth table. From the directory containing
the scripts, run `python check_cubic_threshold.py --n 5 --table 0xe25ccf42`
or `python check_cubic_threshold.py --n 16 --packed table.bin`. Packed byte
number $j$ holds addresses $8j$ through $8j+7$ from least to most significant
bit. The JSON output lists the verified cardinality, color, and standard
square-free coefficient masks of the equations, in the same order as
quad_audit.py. Verification evaluates those equations over the whole cube.
This procedure finds one monochromatic variety. The exact search in
quad_audit.py separately determines the largest size at small arities.

For the one-hot grid algorithm the running time can be bounded by
$2^n\mathrm{poly}(n)$ bit operations. The Walsh–Hadamard transform
computes all shift overlaps in $O(M\log M)$ additions on $`O(n)`$-bit integers
on a quotient of size $M$. Each new quotient halves its size. The selector
interpolation and equation compression use polynomial work per ambient row,
and the Boolean zeta transform verifies the returned coefficient masks in
$O(n 2^n)$ polynomial-width bitwise operations.

<a id="quad-algebraicfrontier"></a>

### 6.18  Quadratic varieties at the gate-elimination threshold

For all sufficiently large input lengths $n$, a polynomial-time evaluator with $O(n^3)$ random bits chosen once gives, with high probability, a Boolean function with both colors on every qualifying quadratic variety. At the concrete threshold $s=\Theta(n^3)$, its Boolean algebraic degree can be at most $`1.5\log_2 n+O(1)`$, with each color occupying at least $1/16$ of every variety. Conversely, every such disperser has algebraic degree at least $`(0.18447-o(1))\log_2 n`$. These bounds narrow the algebraic search space. Finding a polynomial-time deterministic choice of the function at every length is open.


<a id="quad-algebraicfrontier--what-the-repository-would-certify"></a>

#### What the repository would certify

Let $V$ range over the common zeros in $`\mathbb F_2^n`$ of lists of at most $K$ binary quadratic polynomials, including affine polynomials. The predicate <code>QuadDisperser K s f</code> requires both colors on every $V$ of cardinality at least $s$. The stronger <code>QuadExtractor K s b f</code> requires at least $b$ points of each color. Set

```math
K=\left\lceil(102n+50)/50\right\rceil,\qquad t=\left\lceil\log_2(4s)\right\rceil.
```

The checked implication is $61n\le20g+102t$ for every full-binary-basis circuit of $g$ gates computing a disperser. It gives $g\ge3.05n-5.1t$. Polynomial $s$ yields a logarithmic loss. Subexponential $s=2^{o(n)}$ yields a sublinear loss. The displayed real-valued bound exceeds $3n$ precisely when $102t\lt n$. In particular, an entropy threshold of $0.01n$ by itself does not give $3n$ from these constants. The original weighted-elimination paper and this particular Lean implication have different numerical parameters. The linked Revision 5 monograph develops partial-to-total reductions and synthesis benchmarks. The relevant extractor definitions and constants are in the Lean module. [WeightedQuadElim.lean](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/main/McspLean/WeightedQuadElim.lean) · [Golovnev and Kulikov](https://golovnev.org/papers/weighted.pdf)

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 5 · [Page 4 →](page-4.md)

<!-- navigation:end -->
