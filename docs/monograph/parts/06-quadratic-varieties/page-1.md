<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Alternative questions about hardness and exact synthesis, page 3](../05-alternative-questions/page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 5 · [Page 2 →](page-2.md)

<!-- navigation:end -->

<a id="quad"></a>

# Part 6. Quadratic varieties, finite witnesses and explicit extraction

The central distinction is between the size of a zero set and the entropy of a distribution presented by a sampler. Ordinary gate elimination asks for both colors on actual solution sets. Each positive result below includes the structural hypothesis under which a polynomial-time bit attains that guarantee.

- [The quadratic restrictions used in weighted gate elimination](#quad-rank-two-gate-elimination)
- [Explicit extraction when few quadratic equations remain after solving linear directions](#quad-structured-extractors)
- [A large rank-two variety that every high-entropy quadratic source misses](#quad-varieties-versus-sources)
- [A minimal circuit with a large, high-rank-defect terminal region](#quad-reachable-leaves)
- [Explicit extraction on quadratic systems with small linear separators](#quad-linear-separators)
- [A sumset extractor can be constant on an exponentially large rank-two variety](page-2.md#quad-sumset-obstruction)
- [How much of a weighted gate-elimination tree needs an extractor guarantee?](page-2.md#quad-weighted-leaves)
- [Separator dimension of the remaining circuit on an actual gate-elimination state](page-2.md#quad-residual-circuit-width)
- [A uniform extractor on every rank-two variety above entropy 0.584963n](page-2.md#quad-ranktwoentropy)
- [A multiplicative-complexity obstruction to subexponential-support dispersal](page-2.md#quad-andinterpolation)
- [One polynomial-size key for all rank-two varieties at quadratic support](page-2.md#quad-implicitseed)
- [A uniform polynomial-support extractor under the record construction's H3](page-2.md#quad-postselection)
- [The sharp entropy rate for finding affine flats in bounded-rank quadratic varieties](page-2.md#quad-affinethreshold)
- [A uniform bit on field curves inside binary rank-two varieties](page-3.md#quad-fieldcurvecriterion)
- [One bit for sumsets and lifted field curves](page-3.md#quad-sidonpatch)
- [A limit on combining bits computed on separate input blocks](page-3.md#quad-blockcombiner)
- [The optimal threshold order for quadratic-variety dispersal](page-3.md#quad-cubicthreshold)
- [Quadratic varieties at the gate-elimination threshold](page-3.md#quad-algebraicfrontier)
- [Explicit candidates for quadratic-variety dispersal](page-4.md#quad-candidateattack)
- [Artin–Schreier point-fiber labels on quadratic varieties](page-4.md#quad-curvefibertests)
- [Quadratic varieties can avoid every high-entropy quadratic image](page-4.md#quad-imagebridge)
- [A polynomial-length seed for the exact Lean extractor parameters](page-4.md#quad-shortseed)
- [Monochromatic partitions for fixed-exponent trace polynomials](page-4.md#quad-tracesubspace)
- [Exact finite testing of binary quadratic varieties](page-5.md#quad-exactfiniteaudit)
- [Exact five-input optimum for quadratic varieties](page-5.md#quad-fivebitsearch)
- [Independent five-input symmetry and optimum count](page-5.md#quad-fivebitsymmetry)
- [From quadratic dispersal to multiplicity, and the limits of fixed test suites](page-5.md#quad-quadraticfrontier)
- [Exact quadratic extractor thresholds for a six-bit cubic](page-5.md#quad-six-bit-example)
- [Independent certificates from affine cubes](page-5.md#quad-cubecertificates)

<a id="quad-rank-two-gate-elimination"></a>

### 6.1  The quadratic restrictions used in weighted gate elimination

The original repository predicate ranges over *all* lists of up to $K$ quadratics. The branch construction in the pinned proof chooses a smaller class of individual equations. Each is an affine polynomial plus the product of two affine polynomials, equivalently a quadratic of polar rank at most two. At $K=\lceil(102n+50)/50\rceil$, the smallest possible dispersal threshold for **this restricted list class** has order $\Theta(n^2)$. Explicit uniform extraction at polynomial support is possible when the factor planes satisfy the additional intersection condition below.


<a id="quad-rank-two-gate-elimination--from-gate-splits-to-rank-two"></a>

#### From gate splits to rank two

All current input wires of a semicircuit represent affine forms on the original inputs. A two-input Boolean gate has squarefree polynomial $d+au+bv+cuv$. The proof splits either on a wire, on a gate applied to two of these wires, or on such a gate plus a third wire and a constant. Output complementation only changes the constant. The affine split appears at lines 9833, 14804, 14893 and 14995. The gate split appears at lines 12394, 15083, 15145, 15175 and 15196. The gate-plus-wire case is explicit at lines 11539–11541. The no-twin helper returns its signed gate at lines 15145–15155. All paths begin with an empty list. [Gate-plus-wire construction](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L11539-L11545) · [Dispatcher and witness](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L15079-L15155) · [Master branching and induction](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L15224-L15233)

For a nonlinear product the polar form is $u\otimes v+v\otimes u$, where $u,v$ are the homogeneous parts of its factors. This has rank two. Conversely, the radical of any rank-two alternating form has codimension two. On its two-dimensional quotient the unique nonzero alternating form is the displayed expression in a suitable basis. The remaining polynomial, having zero polar form, is affine.

The companion patch has been kernel-checked with Lean 4.36.0. It proves $61n\le20g+102t$ when the function disperses all lists of at most $K$ one-product-plus-affine equations, $102n+50\le50K$, $s\ge1$ and $4s\le2^t$. Its Hamming-ball theorem permits fewer than $b$ changes to a function having $b$ points of each color on each such variety of size at least $s$. The patch also preserves the original theorem for arbitrary quadratics. The new theorems in the namespace `McspLean.RankTwo` track the semantic one-product-plus-affine representation at each branch. The correspondence between this semantic definition and polar rank at most two is the elementary algebra above. [Checked patch and Lean audit](../../sources/rank-two-lean.md#src-ranklean-rank-two-patch) · [Original branch interface](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L5783-L5790) · [Golovnev and Kulikov weighted elimination](https://golovnev.org/papers/weighted.pdf)


<a id="quad-rank-two-gate-elimination--sharp-order-of-the-restricted-threshold"></a>

#### Sharp order of the restricted threshold

There are exactly

```math
Q_n=2^{n+1}\left(1+\frac{(2^n-1)(2^n-2)}{6}\right)
```

different Boolean quadratics of polar rank at most two. Each two-dimensional subspace of the dual supplies exactly one nonzero rank-two polar form, and the zero polar form supplies one more choice. A two-dimensional space has six ordered bases. The linear and constant coefficients are free. Padding a list by the zero polynomial gives at most $`Q_n^K`$ systems. For a uniform random truth table a given set with at least $s$ points is monochromatic with probability at most $2^{1-s}$. If $`2^{1-s}Q_n^K\lt 1`$, a disperser exists. For absolute multiplicity $b$, replace $2^{1-s}$ by $`2^{1-s}\sum_{j=0}^{b-1}\binom{s}{j}`$ by testing any fixed $s$ distinct points. These are counting statements. In particular for $K=(2.04+o(1))n$ the disperser upper bound on $s$ is $(6.12+o(1))n^2$.

For the converse take $n=v+g$ variables, with $g=\lfloor\sqrt n\rfloor$ for sufficiently large $n$. Partition the first $v$ positions into $g$ groups of nearly equal size. We construct an input set $Y$ with one uniquely lifted word for each pair of positions in *different* groups. Every subset $T\subseteq Y$ is a common zero set of at most $2n$ quadratics of polar rank at most two.

Within each group impose $`x_i(\sum_{j\lt i,\ j\text{ in the group}}x_j)=0`$ on every coordinate after the first. The second active position, if it existed, would violate its equation. Let $`u_j`$ be the parity of group $j$ and let $`p_j=\sum_{\ell\le j}u_\ell`$. Using the last $g$ variables $`d_1,\ldots,d_g`$, set $`p_0=d_0=0`$ and impose

```math
d_j+d_{j-1}=u_jp_{j-1},\qquad d_{j-1}u_j=0,\qquad d_g=1,\qquad p_g=0.
```

The first two equations apply at every group. Up to two active groups the pair $`(p_j,d_j)`$ records their count in binary. A third active group violates $`d_{j-1}u_j=0`$. The terminal conditions select exactly two groups. The values of all $`d_j`$ are uniquely determined.

To select $T$, order all positions. For each $i$ impose $`x_i\sum_{j\gt i:\{i,j\}\text{ unwanted}}x_j=0`$, omitting the final position which has no later partner. The earlier endpoint of each disallowed pair rejects it, and an allowed pair satisfies every test. The number of equations is at most

```math
(v-g)+2g+2+(v-1)=2v+g+1\le2n.
```

Writing $`v_j`$ for the group sizes, $`|Y|=(v^2-\sum_jv_j^2)/2=(1/2-o(1))n^2`$. Every coloring has a monochromatic subset of $Y$ of size at least $|Y|/2$, and that subset itself is an allowed variety, even at $K=2n$. Thus some monochromatic allowed variety has size $(1/4-o(1))n^2$ for every coloring. This lower bound concerns the entire rank-two list class. It does not require, or establish, that every constructed list is a path followed by the gate proof.


<a id="quad-rank-two-gate-elimination--a-uniform-polynomial-threshold-case"></a>

#### A uniform polynomial-threshold case

For each nonlinear equation let $`P_i=\langle u_i,v_i\rangle`$ be its two-dimensional factor space in the dual. Suppose a linear subspace $H$ of dimension $h$ has nonzero intersection with every $`P_i`$. The same analysis may be applied after solving affine equations in a smaller affine ambient space. On each fiber of $H$, a nonzero form in every $`P_i`$ is fixed. The two restricted factors then have dependent homogeneous parts. Their product is affine over $`\mathbb F_2`$, since $t^2=t$. Hence the common zero set is a disjoint union of at most $2^h$ affine flats.

Use Xin Li's explicit one-bit affine extractor for dimension $`k=\lceil C\log_2 n\rceil`$ and error at most $0.1$. When $|V|\ge2^{h+k}$, all flats smaller than $2^k$ together contain at most $2^h2^{k-1}\le |V|/2$ points. Each remaining flat contributes at least $0.4$ of each color. Thus each color has at least $|V|/5$ points on the whole variety. In particular a single uniform bit works at polynomial size when $h=O(\log n)$. For the equations $`x_{2j-1}x_{2j}=0`$ with disjoint pairs, each factor plane must independently contribute a nonzero vector to $H$, which requires $h\ge n/2$. A general bound of logarithmic order on this parameter fails for such presentations. [Li, FOCS 2023, Theorem 1.7](https://arxiv.org/abs/2303.06802)

The companion result *Explicit extraction when few quadratic equations remain after solving linear directions* uses a different construction that covers some large sets without any affine plane. Neither result supplies the missing uniform extractor for all rank-two lists at subexponential support.

Run `python -B check_quadratic_graphs.py` in this directory to verify the exact rank-two polynomial count through four variables and all 256 selectors on the eight-point lifted grid. The script also checks the companion residual-equation constructions. [Finite checks](../12-replay-and-sources.md#verification)

<a id="quad-structured-extractors"></a>

### 6.2  Explicit extraction when few quadratic equations remain after solving linear directions

Let $V$ be a nonempty common zero set of Boolean quadratics on $`\mathbb F_2^n`$. From a supplied system one can compute an integer $e$ by binary linear algebra. There is a single explicit family of Boolean functions working simultaneously on all such presentations with

```math
\log_2 |V| \ \ge\ (e+1)k+2e,\qquad k=\lceil(\log_2 n)^C\rceil .
```

For large enough $n$, each color occurs on at least $`(1/2-\epsilon_n)2^k`$ points of $V$, where $`\epsilon_n=n^{-\Omega(1)}`$. Under the stronger size condition $`\log_2 |V|\ge(e+1)(k+e)`$, each color occupies at least a $`(1/2-\epsilon_n)`$ fraction of $V$. The first bound permits subexponential size thresholds whenever $e=o(n/(\log n)^C)$. These guarantees apply even to systems with a linear number of equations and to exponentially large sets with no affine plane.

Gautam Chandrasekaran, Jesse Goodman and David Zuckerman's **Theorem 1.3**, proved as **Theorem 9.4**, gives a universal constant $C$ such that for every $`k\ge(\log_2 n)^C`$ there is an explicit extractor, common to all $`n`$-bit quadratic sources of min-entropy at least $k$, with $k^{\Omega(1)}$ output bits and statistical error $n^{-\Omega(1)}$. A quadratic source is a quadratic map evaluated on uniform binary inputs. Fix the minimum $k$ above for each $n$ and take the first output coordinate. Passing to one coordinate cannot increase statistical distance. The argument below constructs the required sources inside sets presented by equations. [Quadratic Extractors, November 5, 2026, Theorems 1.3 and 9.4](https://arxiv.org/html/2611.07266v1)


<a id="quad-structured-extractors--computing-the-remaining-equations"></a>

#### Computing the remaining equations

Cohen and Tal's Theorem 19 already gives simultaneous flats for multiple low-degree polynomials, with dimension of order $r/e$ for quadratics. The construction here first eliminates an arbitrary number of independent linear output coordinates and then applies a quadratic-source extractor to the resulting quadratic graphs. This order of operations includes the plane-free example below. [Cohen and Tal, Section 3.4 and Theorem 19](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2015.680)

Write $`Q=(q_1,\ldots,q_p)`$. One may first solve affine constraints and substitute coordinates on their affine solution space. This only composes the final maps with an affine embedding into the original $n$ bits. In the following argument write $m$ for the working dimension. For each coordinate define its polar form

```math
B_i(x,y)=q_i(x+y)+q_i(x)+q_i(y)+q_i(0).
```

Let $W$ be the intersection of their radicals. For $w\in W$, the increment $A(w)=Q(x+w)+Q(x)=Q(w)+Q(0)$ is independent of $x$, and $`A:W\to\mathbb F_2^p`$ is linear. Put $\rho=\mathrm{rank}A$, $a=\dim\ker A$, and choose a complement $Z$ of $W$ of dimension $r=m-\dim W$. Project $Q(z)$ to the quotient $`\mathbb F_2^p/\mathrm{im}\,A`$. Let $e$ be the rank of its coordinate polynomials, as vectors of squarefree monomial coefficients on $Z$. The quotient equations reduce to $e$ linearly independent scalar equations $`q'_1(z)=\cdots=q'_e(z)=0`$. In particular $e\le p-\rho$. Nullspaces, affine substitutions, and this final coefficient rank can all be computed in polynomial time from the original coefficients.

Choose a linear projection $`\pi:\mathbb F_2^p\to\mathrm{im}\,A`$ identical on its image and a linear section $\sigma$ of $A$. The map

```math
F(z,y)=z+\sigma(\pi Q(z))+y,\qquad z\in Z,\quad y\in\ker A,
```

is injective and quadratic. Projection onto $Z$ recovers $z$, after which $y$ is uniquely determined. For every $z$ satisfying all residual equations, $Q(z)$ belongs to $`\mathrm{im}\,A`$ and $F(z,\ker A)$ gives precisely the solutions above $z$. For any other $z$ there are none. Thus $|V|\le2^{r+a}$, and each affine flat of dimension $t$ among the residual solutions gives a uniform injective quadratic image of entropy $a+t$ inside $V$.


<a id="quad-structured-extractors--a-quadratic-source-through-every-point"></a>

#### A quadratic source through every point

Fix a residual solution $z$. Suppose $z+U$ consists of solutions and $\dim U=i$. Impose polar orthogonality to $U$ for all $e$ residual quadratics. The resulting linear space $S$ has dimension at least $r-ei$, and contains $U$ because the quadratics vanish on $z+U$. Each function $`q'_j(z+h)`$ on $h\in S$ descends to the quotient $S/U$: its increment by $u\in U$ is $`q'_j(z+u)+q'_j(z)+B'_j(h,u)=0`$.

If $`r-(e+1)i\gt 2e`$, the quotient has dimension greater than $2e$. There is a common zero other than the origin. Indeed, over $`\mathbb F_2`$ the parity of the zero count is the sum of $`\prod_j(1+q'_j(z+h))`$ over the quotient. Every monomial in its multilinear expansion omits at least one coordinate and therefore contributes an even number. As the origin is a zero, another zero exists. Adding a lift of that point as a new direction extends the entire solution flat. This is the elementary parity proof of the binary Chevalley–Warning bound.

Iteration through $z$ gives a flat of dimension

```math
t\ \ge\ \max\!\left(0,\left\lceil\frac{r-2e}{e+1}\right\rceil\right).
```

Consequently the lifted source has entropy $`a+t\ge(\log_2|V|-2e)/(e+1)`$. Applying the cited extractor at entropy $k$ gives at least $`(1/2-\epsilon_n)2^k`$ points of each color in $V$. Given $z$, one can actually find the directions by testing a $`(2e+1)`$-dimensional subspace of each quotient, when an extension is needed. This costs $2^{O(e)}\mathrm{poly}(n,p)$ and is independent of the uniform running time of the extractor.


<a id="quad-structured-extractors--relative-counts-on-the-whole-variety"></a>

#### Relative counts on the whole variety

For a partition into flat components, first construct one common totally isotropic subspace $U\subseteq Z$ of dimension at least $\lceil r/(e+1)\rceil$. At dimension $i$ the common orthogonal space has dimension at least $r-ei$ and contains $U$. It admits another direction whenever $`r-ei\gt i`$. Alternation of polar forms gives self-orthogonality automatically.

On each coset of $U$ the residual equations are affine. A nonempty solution cell therefore has dimension at least $\max(0,\lceil r/(e+1)\rceil-e)$. After adding the $a$ free directions and applying $F$, the uniform law on $V$ is a convex mixture of uniform quadratic images with entropy at least $`\log_2|V|/(e+1)-e`$. If this is at least $k$, the extractor works on each component. Taking the mixture gives the relative-count conclusion.


<a id="quad-structured-extractors--a-uniformly-constructible-large-example-without-an-affine-plane"></a>

#### A uniformly constructible large example without an affine plane

For each $m\ge4$, construct $`R\le9m+3\lceil\log_2(3m+1)\rceil`$ pairs of binary linear forms $`(L_i,M_i)`$ so that every independent $`a,b\in\mathbb F_2^m`$ satisfies

```math
L_i(a)M_i(b)+L_i(b)M_i(a)=1 \quad\hbox{for at least one }i.
```

Take $`d=\lceil\log_2(3m+1)\rceil`$, $`k_0=\lceil m/d\rceil`$, and encode $x$ by its consecutive $`d`$-bit blocks as the coefficients of $`P_x(T)\in\mathbb F_{2^d}[T]`$ of degree less than $`k_0`$, padding the last block with zeroes. At any fixed $`3(k_0-1)+1`$ distinct evaluation points, two independent inputs $a,b$ have at least one evaluation where $`P_a,P_b`$ are nonzero and distinct. Their product with $`P_a+P_b`$ is a nonzero polynomial of degree at most $`3(k_0-1)`$.

In the inner $`d`$-bit space choose pairs of binary linear forms greedily. For any independent $u,v$, a uniformly random pair of forms gives an invertible $2\times2$ evaluation matrix with probability $6/16$. Thus some pair detects at least $3/8$ of all currently undetected independent pairs. Three times $d$ rounds suffice, since $(5/8)^{3d}2^{2d}\lt 1$. Enumerating all pairs of forms and of vectors, with lexicographic tie-breaking, is polynomial in $2^d=O(m)$. A field basis can be chosen by testing monic polynomials of degree $d$ for irreducibility by trial division, also in polynomial time in $m$. Compose these inner tests with the outer evaluations. This gives at most $`3d(3(k_0-1)+1)\le9m+3d`$ products.

In $n=m+R$ variables impose the $R$ equations $`y_i=L_i(x)M_i(x)`$. Each equation has polar rank at most two. The $y$ directions lie in the common radical and their derivatives span all $R$ equations, so $e=0$. The graph contains $2^m$ points, with $m\ge n/(10+o(1))$ along these lengths. An affine plane in the graph would project injectively to a plane on the $x$ coordinates. Its two independent directions $a,b$ would give zero second derivative for every $`L_i M_i`$, contradicting the detecting property. The extractor therefore applies to these sets and their invertible affine images at linear entropy, even though the largest affine subset of each contains two points.

As a simple large-$`e`$ comparison, the presentation $`x_{2j-1}x_{2j}=0`$ for $1\le j\le p$ has $n=2p$, $|V|=3^p$, common radical zero and $e=p$. The above estimate on that presentation does not reach logarithmic entropy. It would take a further structural theorem about elimination paths or a different method to prove the repository's unrestricted extractor hypothesis. The formal gate theorem concerns every allowed system. The present results prove extraction only under their specified algebraic conditions. [Repository extractor and gate conclusion](https://github.com/nameonething/mcsp-circuit-bounds-lean/blame/add7a5a1e0fdc75fa4f6e5c463748f44db574db5/McspLean/WeightedQuadElim.lean#L15948-L15962)

Run `python -B check_quadratic_graphs.py` in this directory. It verifies the graph parametrization, whole-variety partition and local flat dimensions on 7,818 nonempty finite systems. It constructs three plane-free graphs, with $(m,n)=(4,8),(7,35),(9,37)$, and checks every pair sum in each graph for collisions. The asymptotic coloring uses the cited extractor theorem. [Finite checks](../12-replay-and-sources.md#verification)

<a id="quad-varieties-versus-sources"></a>

### 6.3  A large rank-two variety that every high-entropy quadratic source misses

For every fixed positive integer $k$ and every payload length $m\ge1$, there is a deterministic polynomial-time construction of $`n=O_k(m)`$ variables and $n-m$ Boolean quadratic equations, each of the form “one bit equals an affine bit or the product of two affine bits.” Their common zero set $`V\subseteq\mathbb F_2^n`$ has size $2^m$. If $Q$ is **any** vector of degree-at-most-$`k`$ polynomials evaluated on a uniform binary string of arbitrary length, put $s=2^{k+1}$ and $`h=H_\infty(Q)`$. Then

```math
\Pr[Q\in V]\ \le\ \min\{1,((s-1)\,2^{-h})^{1/(s-k-1)}\}.
```

If the support of $Q$ lies inside $V$, it has at most $2^k$ distinct outputs. When $m\ge k$ this maximum is attained. In particular the variety for $k=2$ has exponentially many points but contains no quadratic source supported on five or more points. Its uniform distribution has statistical distance at least $1-(7\cdot2^{-h})^{1/5}$ from every mixture of quadratic sources of min-entropy at least $h$. The conclusion concerns the use of a polynomial *image source* inside a polynomial *zero set*, including approximate containment. A specific extractor could still have balanced values on these varieties.


<a id="quad-varieties-versus-sources--an-elementary-construction-with-linear-overhead"></a>

#### An elementary construction with linear overhead

We give a systematic binary map $J$ whose image has no nonempty set of at most $s$ distinct points with bitwise sum zero. All coordinates needed to check the computation will be part of the ambient word. Choose $d$ with $2^d\ge\binom s2(\lceil m/d\rceil-1)+1$ and $`d=O_k(\log(m+1))`$. For fixed $k$, use the smallest positive $d$ satisfying the inequality. Regard an $`m`$-bit payload as the coefficients of a polynomial of degree at most $b-1$, where $b=\lceil m/d\rceil$, over $`\mathbb F_{2^d}`$, padding the last coefficient with zeros. Evaluate at $\binom s2(b-1)+1$ distinct public field points. For any $t\le s$ distinct payloads, some evaluation separates them all. A given pair collides at at most $b-1$ field points. These evaluations are binary linear maps in the payload bits. A defining irreducible polynomial and the coefficient maps can be constructed by exhaustive arithmetic in $2^{O(d)}\mathrm{poly}(m)$ time.

On $d$ bits construct $`O_k(d)`$ tests, each a product of at most $k+1$ affine bits. For every nonempty set $A$ of at most $s$ distinct vectors, at least one test must have odd sum on $A$. To see that suitable tests are plentiful, iteratively cut $A$ with a nonconstant affine bit and keep the smaller nonempty side. In at most $k+1$ cuts one point remains. Multiplying the indicators of the selected sides isolates that point. Pad the tuple of forms with constant ones. For a tuple of $k+1$ arbitrary affine forms, the sum of the corresponding product on $A$ is consequently a nonzero multilinear polynomial of degree at most $k+1$ in the tuple's coefficients. A nonzero Boolean polynomial of degree $j$ has weight at least $2^{-j}$ under the uniform distribution. One proof chooses a variable in a degree-$`j`$ monomial. Its derivative has degree $j-1$, and wherever the derivative is one at least one of the two endpoints is one. Induction proves the claim, including constant polynomials.

Thus a random tuple detects each remaining $A$ with probability at least $1/s$. There are at most $`s\,2^{sd}`$ candidate sets. Greedily select a tuple detecting at least a $1/s$ fraction of those still uncovered. Within $`O_k(d)`$ rounds all sets are detected. Enumerating all sets and all tuples takes $`2^{O_k(d)}`$ time, polynomial in $m$ at each fixed $k$. This proof gives uniform explicitness with a running-time exponent depending on $k$.

For every outer evaluation, append the inner tests of its result, including the intermediate bits of each product chain. A product of $k+1$ bits uses at most $k$ named binary multiplications. If needed append an affine output as a bit defined with one affine equation. Every new bit is uniquely specified by one equation with an affine term plus at most one product of two affine terms in earlier coordinates. Its polar rank is at most two. The number of new bits is $`O_k((m/d+1)d)=O_k(m)`$ (adjust constants at small lengths). Each payload has exactly one extension satisfying all equations. Any nonempty set of at most $s$ payloads has a collision-free outer evaluation and a detecting inner test there. The corresponding output coordinate has odd sum on its lifted points, proving the required independence property. Extra gate coordinates preserve it.


<a id="quad-varieties-versus-sources--what-happens-to-a-polynomial-source"></a>

#### What happens to a polynomial source

Write $Q=Q(x)$ for the map on the source's uniform seed. On the vertices $`x+\sum_{j\in A}v_j`$ of any parameterized $`(k+1)`$-cube the XOR of $Q$ is zero, coordinate by coordinate, since each polynomial has degree at most $k$. If every vertex maps into $V$, each distinct image value must occur an even number of times. Otherwise the odd-multiplicity outputs give a forbidden subset of at most $s$ distinct points. This includes degenerate parameterized cubes.

If the entire image is in $V$, for each output word $w$ the Boolean indicator $`[Q(x)=w]`$ has zero parity on every coordinate $`(k+1)`$-cube. It therefore has algebraic degree at most $k$. Indeed a monomial of higher degree would survive a derivative in $k+1$ of its coordinates, contradicting those parities. Each nonempty fiber has mass at least $2^{-k}$ by the minimum-weight argument above, hence there are at most $2^k$ fibers. Conversely *any* injection of $k$ input bits into $2^k$ arbitrarily selected variety points is a coordinatewise polynomial map of degree at most $k$.

For approximate containment let $`f(x)=[Q(x)\in V]`$ and $p=\mathbb E f$. For independent uniform $`x,v_1,\ldots,v_j`$, write $`M_j`$ for the probability all vertices of the resulting $`j`$-cube obey $f=1$. Conditional on the first $j-1$ directions, its last two parallel faces have independent uniform starting points $`x,x+v_j`$. Therefore $`M_j\ge M_{j-1}^2`$ by Jensen, with $`M_0=p`$. Thus the probability that all $s$ images on a random $`(k+1)`$-cube are in $V$ is at least $p^s$.

On this event the value at vertex index zero has even multiplicity, so it agrees with the value at some other index $b$. For each fixed $b\ne0$, complete $0,b$ by $k$ further indices to an affine basis of the index cube. The $k+2$ seeds at these indices are jointly independent and uniform, because the affine coefficient matrix acting on $`(x,v_1,\ldots,v_{k+1})`$ is invertible. Write $`\mu_w=\Pr[Q=w]`$. The probability that the first two agree at a value in $V$ and the other $k$ outputs are in $V$ is $`p^k\sum_{w\in V}\mu_w^2\le p^{k+1}2^{-h}`$. Summing over the $s-1$ possible partners gives $p^s\le(s-1)p^{k+1}2^{-h}$. Division for $`p\gt 0`$ proves the stated estimate.

Chandrasekaran, Goodman and Zuckerman's explicit construction extracts from degree-two images of uniform bits at polylogarithmic min-entropy. The varieties above defeat a proposed application based solely on containing, or closely approximating a mixture of, such sources. Their descriptions fit the rank-two syntactic constraint and the equation budget of weighted gate elimination. Whether these particular lists can occur along actual minimum-circuit branches is a separate question. [Quadratic Extractors, Theorem 1.3](https://arxiv.org/html/2611.07266v1#S1.Thmtheorem3) · [Repository's gate splits](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L15079-L15155)

**Finite checks.** The companion Python program builds concrete rank-two equations, evaluates the lifts, checks the absence of small zero sums by independent subset enumeration and exhausts the eight-value multisets on the smallest example. The outer test count is tailored to the number of collisions, and the inner algorithm uses all coordinate monomials whenever that is within the proved linear bound.

<a id="quad-reachable-leaves"></a>

### 6.4  A minimal circuit with a large, high-rank-defect terminal region

For every $p\ge1$, the pinned weighted gate proof admits a path from an ordinary $`2p`$-input circuit to the terminal region

```math
T^p,\qquad T=\{00,01,10\}.
```

It has $3^p$ points. In **every** quadratic presentation of this region the residual parameter from *ResidualQuadraticGraphs* equals $p$. In **every** presentation using quadratics of polar rank at most two the least factor-hitting dimension from *RankTwoLeaves* also equals $p$. Thus linear values of both parameters occur on a large reachable leaf, including after changing its presentation. This same leaf still admits explicit extraction by a different argument: its uniform distribution is a mixture of uniform $`p`$-dimensional affine flats.


<a id="quad-reachable-leaves--minimality-at-every-stage"></a>

#### Minimality at every stage

Take $`f_p(a,b)=\bigvee_{i=1}^p(a_i\wedge b_i)`$. Its circuit has one AND per pair and a binary OR tree over those gates. After following $p-j$ branches with observed product zero, the full current domain is the product of $p-j$ triangular sets $T$ and a cube of $2j$ free inputs. Use only the $2j$ previously unprocessed coordinate wires and the residual $`j`$-pair tree. For $j\ge1$ its parameters are $M=2j$, $`g_L=0`$, $`g_A=2j-1`$, and $`M_{\le1}=2j`$. Every wire has one essential successor and is not the output. Its potential is $102j-20$.

This tree is globally lexicographically minimal for the exact pair $`(\Phi,g_A)`$ used in the proof. To compare any competing valid semicircuit, fix all processed input pairs to $00$ and vary the remaining $2j$ inputs. The function restricted to this affine cube has trivial translation stabilizer: every nonzero direction changes at least one block, and in that block it translates one of the three allowed values to $11$. Choose allowed values in every other block. This gives an input where the function changes.

It follows that the homogeneous parts of **all** affine wires in the competing circuit must have rank at least $2j$ on the subcube. Otherwise a nonzero vector in their joint kernel would preserve the function. Since the $`g_L`$ independent wire-incidence equations hold identically on the subcube, the rank is at most $`M-g_L`$. The wires in the output's own input cone must likewise have rank at least $2j$. A connected output cone with $u$ binary gates and $t$ distinct input wires has $u+t-1\le 2u$, by counting edges in its underlying connected graph. A direct wire output sees only one input. Therefore $`g_A\ge2j-1`$. The repository's $`M_{\le1}\le M-g_L`$ gives

```math
\Phi\ge20(g_L+g_A)+31(M-g_L)\ge20(2j-1)+31(2j)=102j-20.
```

The displayed tree attains this lower bound and the independent lower bound on $`g_A`$. This proves both clauses of `MinimalSC` for every nonterminal stage. [Semicircuit validity and potential](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/WeightedQuadElim.lean#L1000-L1062) · [Exact minimality conditions](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/WeightedQuadElim.lean#L5105-L5120)


<a id="quad-reachable-leaves--the-chosen-branches-are-available-in-the-source-proof"></a>

#### The chosen branches are available in the source proof

Choose any remaining bottom AND. Its two inputs are distinct, both are $`M_{\le1}`$, and neither is the output. For $j\ge2$ its only successor is an OR whose other operand is a gate output. Thus the source's consumer classifier takes its “good” case, since that other operand is outside the primary wire layer. The no-twin helper returns the bottom gate as the splitting polynomial, up to output sign. For AND the three-value, canalizing-output fiber is $`a_i b_i=0`$. Case 1 of the main branch proof applies the $(102,102)$ certificate. On that zero fiber the AND disappears, its OR consumer bypasses it and the $j-1$ tree is valid. The potential falls by exactly $102$ when $j\ge2$. On the other fiber $`f_p`$ is already constant one. At $j=1$ the chosen AND is the output, and fixing its value makes both successors constant immediately. Selecting zero leaves $T^p$, where $`f_p`$ is constant zero. All variables refer to the original input coordinates throughout.

These are admissible choices of the existential minima and split witnesses in the actual argument. The proof does not prescribe a deterministic way to choose among all minima. Existence of this path rules out the assertion that *every* reachable large leaf has low residual defect or low factor-hitting dimension. Another strategy for the gate bound may choose different witnesses. [Consumer classifier](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L12390-L12470) · [No-twin split](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L15134-L15155) · [Case 1 certificate](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L15268-L15306)


<a id="quad-reachable-leaves--why-changing-the-equations-cannot-lower-either-parameter"></a>

#### Why changing the equations cannot lower either parameter

Write each quadratic in squarefree algebraic normal form. The origin, every unit vector and every sum of two units in different blocks belong to $T^p$. Evaluating any vanishing quadratic on these points forces its constant, linear and cross-block coefficients to vanish. Exactly the $p$ block products $`a_i b_i`$ can remain. Conversely they all vanish on $T^p$.

Every list defining $T^p$ is consequently a linear transformation of the vector $`(a_i b_i)_i`$. Every binary value of this vector occurs, by setting precisely the desired violating blocks to $11$ and the others to $00$. To cut out exactly the zero syndrome the transformation must be injective. Its rows span all $p$ block products. The common polar radical is therefore zero, the quotient removes no equations, and the residual coefficient rank equals $p$. These conclusions include every re-presentation by arbitrary binary quadratics. The affine hull of $T^p$ is the full ambient cube.

The sum of $s$ distinct block products has a block-diagonal polar matrix of rank $2s$. Every rank-two presentation must contain all $p$ individual products. Their factor planes are independent two-dimensional coordinate planes. Taking a nonzero vector from each forces hitting dimension at least $p$, and choosing one coordinate form per pair attains $p$.


<a id="quad-reachable-leaves--a-criterion-using-multiplicities-of-affine-covers"></a>

#### A criterion using multiplicities of affine covers

Any rank-two split can be written as an affine equation, a singleton or three-point fiber on two independent affine forms, or a graph $c=ab$ on three independent affine forms. Constants can be removed on a nonempty leaf. In two variables, completing the product absorbs arbitrary linear terms inside the factor plane. An independent remaining affine term supplies $c$.

* A triple fiber can be put in the form $ab=0$. Pointwise,
  $`\displaystyle \mathbf1[ab=0]=\tfrac12\bigl(\mathbf1[a=0]+\mathbf1[b=0]+\mathbf1[a+b=1]\bigr).`$
  Each allowed pair lies on exactly two of the three lines. Each term costs one affine condition and the coefficients sum to $3/2$.
* A singleton fiber is one affine flat cut out by two conditions, with coefficient one. An affine equation costs one condition and has coefficient one.
* $c=ab$ is the disjoint union of the cases $(a=0,c=0)$ and $(a=1,c=b)$. Each costs two affine conditions, and the coefficients sum to two.

Suppose a nonempty leaf has $A$ affine, $`T_3`$ triple, $S$ singleton, and $G$ independent-tail graph constraints. Multiplying these nonnegative expansions writes $`\mathbf1_V`$ as a weighted sum of affine-flat indicators. Empty intersections contribute zero. Every nonempty flat has dimension at least

```math
n-A-T_3-2S-2G.
```

The total coefficient of the surviving terms is at most $`W=(3/2)^{T_3}2^G`$. For any explicit affine extractor with error $\epsilon\lt 1/2$ on dimension $k\ge1$, both color counts on the *whole* leaf are at least

```math
(1/2-\epsilon)\bigl(|V|-2^{k-1}W\bigr).
```

Indeed, affine flats smaller than $2^k$ have at most $2^{k-1}$ points, so their total weighted contribution is at most $2^{k-1}W$. If the dimension bound itself is at least $k$, the full relative guarantee $1/2-\epsilon$ follows. If $|V|\ge 2^kW$, the weaker relative guarantee $(1/2-\epsilon)/2$ follows. Xin Li's extractor takes $k=O(\log n)$ and $\epsilon=0.1$. The one-bit quadratic-source extractor in the companion note also works here at its polylogarithmic entropy requirement, since affine sources are quadratic sources. Thus **the same bit** satisfies either its residual-equation guarantee or this volume criterion at the corresponding $k$. [Li, Theorem 1.7](https://arxiv.org/abs/2303.06802) · [Quadratic-source extractor, Theorems 1.3 and 9.4](https://arxiv.org/html/2611.07266v1)

For the actual leaf $T^p$ one obtains an exact mixture of $`p`$-flats by taking one of the three affine lines uniformly in each block. Each allowed point lies in $2^p$ of the $3^p$ resulting flats. This gives extraction on the reachable example despite its intrinsic high values of both earlier parameters. The proof above does not establish the volume or dimension criterion on every large leaf.

Run `python -B check_reachable_leaf.py` in this directory. The checker traces every zero stage through $p=5$, verifies restricted truth tables, primary fanouts, affine periods, vanishing-polynomial ranks and the affine cover. It also checks 340 signed systems of up to four constraints, 267 of them nonempty. Global minimality for arbitrary competitors follows from the rank and graph argument above. [Finite path checks](../12-replay-and-sources.md#verification)

<a id="quad-linear-separators"></a>

### 6.5  Explicit extraction on quadratic systems with small linear separators

Each rank-two quadratic equation $ab+c=0$ tests at most three affine bits. For any fixed ordering of $q$ such tests, look at the subspace of homogeneous linear forms shared by the preceding and following tests. Let $w$ be its largest dimension at a cut. **One explicit bit gives at least $`30\%`$ of each color on the entire solution set** whenever

```math
|V|\ \ge\ 64 q^2\,2^{w+2d}\,2^{2k},\qquad d\le3,\quad k=\lceil C\log_2 n\rceil .
```

Here $q$ includes any free directions appended as neutral tests, and $d$ bounds the dimension of one local test. In particular $w=O(\log n)$ gives a polynomial support threshold at the gate proof's $q=O(n)$, while $w=o(n)$ gives a $2^{o(n)}$ threshold. The evaluator does not depend on the order, the separator spaces, or the variety. It is Xin Li's sumset extractor: for error $0.1$, Theorem 1.7 gives a universal $C$ and an explicit one-bit function working on the XOR of two independent $`n`$-bit sources, each of min-entropy at least $`C\log_2 n`$. [Li, FOCS 2023, Theorem 1.7](https://arxiv.org/pdf/2303.06802)

Binary linear-code trellis representations already use dimensions of intersections at cuts. Chattopadhyay and Liao's Lemmas 4.1–4.2 decompose small-space sources by splitting a generated word into independent parts. Our calculation below uses **uniform solutions of tests on binary linear projections**. A local assignment determines the next separator state, which yields $w$ rather than $2w$ in the sufficient entropy bound for this setting. Free linear changes of the original $n$ input coordinates preserve all conclusions. [Kashyap on matroid pathwidth and code trellises](https://arxiv.org/abs/0705.1384) · [Chattopadhyay and Liao, Section 4](https://eccc.weizmann.ac.il/report/2021/147/revision/1/download/)


<a id="quad-linear-separators--exact-counting-at-a-cut"></a>

#### Exact counting at a cut

Work in the dual of $`\mathbb F_2^n`$. Test $i$ depends only on the restriction of the unknown point to a subspace $`H_i`$ of dimension at most $d$. Its accepted restrictions may be arbitrary. Constants of affine forms can be absorbed into this local predicate. If the $`H_i`$ do not span the full dual, append a basis of complementary directions as single-form tests accepting both values. Such appends do not increase the old width and introduce at most $n$ further tests.

Write $`L_i=\sum_{j\le i}H_j`$, $`R_i=\sum_{j\gt i}H_j`$, $`S_i=L_i\cap R_i`$. Conditioning on a separator value $`s=x|_{S_i}`$ makes the solutions a Cartesian product: any allowed restriction on $`L_i`$ with this value extends uniquely with any allowed restriction on $`R_i`$ with this value. Write their counts as $`a_i(s),b_i(s)`$. In the original coordinates this product has the form $`x_0+A+B`$, with unique representations. Indeed, linear gluing on compatible pairs restricts to an affine map on the product and is injective in each coordinate and jointly. Uniform points on the product therefore give the sum of independent uniform sources of sizes $`a_i,b_i`$. The shift can be included in the first source.

At transition $i$, specify the previous separator value and the entire local restriction to $`H_i`$. This fixes the next separator value, since

```math
S_i\ \subseteq\ S_{i-1}+H_i.
```

To verify inclusion, express $`v\in S_i`$ as $v=u+h$ with $`u\in L_{i-1}`$ and $`h\in H_i`$. Then $`u=v+h\in R_i+H_i=R_{i-1}`$. There are at most $2^{w+d}$ transitions at one position and at most $2^d$ from each previous state. Each realized transition fixes a rectangle of size $`a_{i-1}(s)b_i(t)`$, with $t$ the new state. Its uniform law is again an independent sum, with the fixed local values included in the shift. For each realized previous state, the previous suffix restrictions are in bijection with the disjoint union of all accepted transition suffixes. Hence

```math
b_{i-1}(s)=\sum_{\tau\text{ from }s} b_i(t(\tau)).
```

In particular the suffix counts are nonincreasing on every satisfying input. The counts start at $|V|$ and end at one.


<a id="quad-linear-separators--relative-extraction-via-the-first-small-suffix"></a>

#### Relative extraction via the first small suffix

Write $M=2^k$ and select $1\le B\lt |V|$. Stop at the unique transition where $`b_{i-1}\gt B`$ and $`b_i\le B`$. The stopping event depends only on that transition, because the counts are nonincreasing. These crossing rectangles give a disjoint partition of $V$. A rectangle is good if its two counts $`a_{i-1},b_i`$ are both at least $M$. The fraction of $V$ outside good rectangles is at most

```math
\frac{q2^{w+d}MB}{|V|}+\frac{q2^d M}{B}.
```

For the first term, a crossing with $`a_{i-1}\lt M`$ contributes at most $MB$ points and there are at most $q2^{w+d}$ transitions. For the second, fix any position and a state with $`b_{i-1}\gt B`$. Conditional on this state, the suffix is uniform over these $`b_{i-1}`$ restrictions. At most $2^d M$ can follow a transition with $`b_i\lt M`$. Sum over all positions. Taking $B=\sqrt{|V|/2^w}$ gives a bad fraction at most $`2q\,2^{d+w/2}M/\sqrt{|V|}`$. The threshold in the opening statement makes this at most $1/4$ and ensures $1\le B\lt |V|$. On each good rectangle Li's bit has both probabilities at least $0.4$. Averaging gives the claimed whole-variety fraction $0.3$.


<a id="quad-linear-separators--a-sharper-bound-for-a-monochromatic-variety"></a>

#### A sharper bound for a monochromatic variety

If the same bit is constant on $V$, no rectangle at any cut can have both sides of size at least $M$. If $|V|\ge M$, the first crossing from $`b_{i-1}\ge M`$ to $`b_i\lt M`$ partitions $V$ into rectangles with **both** $`a_{i-1}\lt M`$ and $`b_i\lt M`$. Their number is at most $q2^{w+d}$. When $|V|\lt M$ the same upper bound is automatic for $q\ge1$, $M\ge2$. Thus

```math
|V|\ \le\ q\,2^{w+d}(M-1)^2 .
```

If $V$ contains no affine plane, every injective Cartesian rectangle has a side of size at most one: two points from each side would give four distinct points with XOR zero. The identical proof with $M=2$ gives the intrinsic lower bound $`w\ge\log_2|V|-\log_2 q-d`$ in every such presentation. As an example, a single rank-two cap of exponential size and $O(n)$ tests necessarily has linear separator dimension in *every* ordering.


<a id="quad-linear-separators--tree-orderings"></a>

#### Tree orderings

The dispersal argument also works for any unrooted binary tree with $q\ge2$ test leaves. Give an edge the dimension of the intersection of the dual spans on its two sides, and let $w$ be the maximum. For $M\ge2$, suppose no edge and compatible separator value has at least $M$ completions on each side. For each input in $V$, orient an edge toward its large side if there is one; break ties arbitrarily when both are small. A finite oriented tree has a sink. Every component adjacent to this sink has fewer than $M$ completions at that input's boundary value.

At a degree-three sink let the component spans be $`U_1,U_2,U_3`$ and write $`S_j=U_j\cap\sum_{i\ne j}U_i`$. The three separator values together need at most $2w$ bits: writing $`s_3=u_1+u_2`$ proves $`u_i\in S_i`$ for $i=1,2$. After fixing the values, at most $(M-1)^3$ global assignments have those three small sides. At a leaf sink its local assignment needs at most $d$ bits, fixes its boundary and has fewer than $M$ possible exterior completions. Summing yields

```math
|V|\ \le\ (q-2)\,2^{2w}(M-1)^3 + q\,2^d(M-1).
```

For Li's bit this bounds every monochromatic variety. It applies as well to the subset of inputs for which no cut has two large sides. The other inputs belong to good rectangles. Each input belongs to at most $2q-3$ such rectangles, one per edge. If $D$ is the displayed upper bound, the minority count on $V$ is at least $0.4(|V|-D)/(2q-3)$.

**Constant relative balance also holds on trees** at

```math
|V|\ \ge\ 64q^2 2^{4w}M^3
```

for $d\le3$, $q,M\ge2$. To see this, root the tree by subdividing an edge. For any node $v$ and value of its separator, let $`c_v`$ be the number of accepted restrictions inside $v$ with that boundary value. At the root the count is $|V|$. Follow a child with count greater than $B=\sqrt{M|V|}$ if there is one, breaking ties to the left. Stop when both child counts are at most $B$. Since $2^d\le B\lt |V|$ in the stated regime, the stop is internal and has $`c_v\gt B`$.

Whether the walk reaches $v$ depends only on the input restricted to the exterior of $v$. This follows inductively. At its parent, the state of $v$ is known from its exterior, the state of its sibling lies in that sibling's own scope, and the parent's previous route depends only on the exterior of the parent. Once a stop and the joint separator values of its two children and exterior are fixed, the solutions form a product of three independent restrictions. All cross-component linear relations involve only their boundary values. Reaching $v$ restricts only the exterior, and the stopping test depends only on the boundary values. Thus the three independent sets glue by an injective affine map and their embedded sum is uniform on the stop cell. At the subdividing root the exterior is a singleton.

Given the exterior at a reached $v$, its inside is uniform among $`c_v\gt B`$ choices. Child states with both counts below $M$ account for at most $2^{2w}M^2$ choices, because there are at most $2^{2w}$ joint boundary values. Summed over fewer than $q$ internal vertices, the probability of such a stop is at most $q2^{2w}M^2/B$. At any other stop one child has size between $M$ and $B$. If the other child times the exterior has at least $M$ choices, group them to get a sum of two independent sources meeting Li's entropy requirement. If their product has fewer than $M$ choices, the whole cell has size at most $BM$. There are at most $q2^{2w}$ cells to consider, so this second bad probability is at most $q2^{2w}BM/|V|$. The two bounds sum to $2q2^{2w}M^{3/2}/\sqrt{|V|}\le1/4$. It follows that both colors occupy at least $0.3|V|$. This gives polynomial support for $w=O(\log n)$ without a path ordering.


<a id="quad-linear-separators--separation-from-quadratic-image-methods"></a>

#### Separation from quadratic-image methods

Fix the explicitly constructible rank-two set $`S_m`$ from the preceding round using its degree-two version. Write its ambient dimension as $`N_m\le c_0m`$ for a constant $`c_0`$. Its size is $2^m$. Every quadratic map of any number of uniform bits supported in $`S_m`$ has at most four distinct outputs. This follows because the XOR on an affine three-cube is zero for every coordinate; the construction forbids any nonempty even zero sum on at most eight distinct outputs. Consequently each fiber indicator has degree at most two, and each nonempty fiber has measure at least $1/4$. [Construction and proof](#quad-varieties-versus-sources)

For a large ambient $n$, take $`m=\lceil\log_2 n\rceil`$ and a fixed integer $`D\gt c_0+2C+5`$. Put $D$ disjoint copies of $`S_m`$ into the first $`D N_m`$ coordinates and fix the remaining bits to zero. There are at most $n$ rank-two or affine equations. Ordering one copy at a time gives $`w\le c_0m`$; padding contributes zero width. Its volume $2^{Dm}$ meets the relative threshold for all sufficiently large $n$. Yet **every** quadratic image inside this set has at most $4^D$ outputs, by projecting onto each block. In particular no quadratic source contained in it can have min-entropy tending to infinity. Thus the new positive guarantee already applies at polynomial size to explicit sets beyond the earlier quadratic-image and affine-flat reductions. The product itself is also a sum of two independent block sources, providing a direct check on this example. The width and reconstruction results above additionally allow constraints to overlap between blocks. Reachability of these product examples along a minimizing gate-elimination path is not assumed.


<a id="quad-linear-separators--reproducible-finite-checks"></a>

#### Reproducible finite checks

Run the companion script with standard-library Python 3.10 or later. It checks 900 separator thresholds on 300 systems, the Cartesian cardinalities and affine gluing of the actual points, the first-crossing partitions, and the exterior dependence of the tree traversal. The finite block fixture has all nonconstant monomials on three input bits as its seven coordinates. On one, two, and three copies the sets have 8, 64 and 512 points. At the test factor minimum $M=2$, none of the eight points in one copy belongs to a good path component. All 64 and all 512 are covered in the two products, for both tested decompositions. The asymptotic extractor guarantee uses Li's theorem; the checker tests the decomposition itself. [Finite verification and replay](../12-replay-and-sources.md#verification)

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Alternative questions about hardness and exact synthesis, page 3](../05-alternative-questions/page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 5 · [Page 2 →](page-2.md)

<!-- navigation:end -->
