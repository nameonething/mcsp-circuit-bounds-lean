# Equation budgets for binary quadratic dispersers

This note gives the exact minority count of majority for bounded lists of quadratics, identifies the role of affine extractors for rank-two lists with few equations, and gives certificates for individual gate-elimination leaves at the full equation budget. All logarithms are base two.

## 1. The exact majority count for unrestricted quadratics

Fix $`n\ge1`$, $`K\ge0`$, $`r=\lfloor(n-1)/2\rfloor`$, and $`h(x)=1[|x|\gt r]`$, with $`|x|`$ the Hamming weight. For $`0\le e\le n`$ put

```math
B_n(e)=\sum_{j=0}^{r-e}\binom{n-e}{j}.
```

An empty sum equals zero. Among all nonempty common zero sets $`V`$ of at most $`K`$ arbitrary binary quadratics, the minimum of $`\min(|V\cap h^{-1}(0)|,|V\cap h^{-1}(1)|)`$ is exactly

```math
\boxed{B_n(\min(2K,n)).}
```

The same formula holds if every equation must have polar rank at most two.

**Proof.** Write $`P=1_V`$ in squarefree algebraic normal form and let $`e=\deg P`$. The identity $`P=\prod_i(1+q_i)`$ gives $`e\le\min(2K,n)`$. Choose an $`e`$-variable monomial with nonzero coefficient and denote its variable set by $`S`$. On each coordinate $`S`$-cube obtained by fixing the other variables, the parity of $`P`$ is one. Summing over $`S`$ kills terms missing a variable of $`S`$, and the monomial $`x^S`$ is the only surviving term by maximality of its degree. In particular every such cube meets $`V`$, also when $`e=0`$.

If the fixed variables have at most $`r-e`$ ones, the whole cube receives color zero. If they have at most $`r-e`$ zeros, every point has weight at least $`n-r\gt r`$, giving color one. These two counts give $`B_n(e)`$ witnesses of each color. The function $`B_n(e)`$ decreases weakly with $`e`$, as is seen by comparing the all-one face on the first $`e`$ coordinates with its subface on the first $`e+1`$.

To attain the result fix the first $`d=\min(2K,n)`$ coordinates to one. Its number of points of color zero is $`B_n(d)`$. Enforce each pair of fixed bits by $`x_ix_j+1=0`$, and a last unpaired bit by $`x_i+1=0`$. This uses $`\lceil d/2\rceil\le K`$ rank-two-or-affine equations. The zero count and the two-sided lower bound give equality. $`\square`$

Consequently majority disperses all nonempty varieties exactly for $`K\le\lfloor(n-1)/4\rfloor`$. For fixed $`0\lt \delta\lt 1/4`$ and $`K\le(1/4-\delta)n`$, the count is $`2^{\Omega_\delta(n)}`$, since $`r-2K`$ grows linearly. At the first failing budget, $`\lceil n/4\rceil`$, fixing $`\lceil n/2\rceil`$ ones gives a monochromatic face of size $`2^{\lfloor n/2\rfloor}`$. At $`K=0`$ the formula counts the smaller half-ball. For $`d=n`$ it gives zero, attained by a singleton.

The proof also applies to any set whose nonzero indicator has degree $`e`$, including sets given by a long redundant equation list. The algebraic-immunity property of majority provides context for the threshold at which the count becomes positive. The formula above includes the exact multiplicity at every degree. [Carlet, Joyner, Stănică and Tang, *Cryptographic properties of monotone Boolean functions*](https://faculty.nps.edu/pstanica/research/2016JMC_MonBent.pdf)

## 2. Exactly what affine extraction proves at low equation budgets

Call an equation rank-two if it can be written $`ab+c=0`$, with $`a,b,c`$ affine over $`\mathbb F_2`$. This includes affine and constant equations. Set $`d=\max(0,n-2K)`$. Fix an arbitrary coloring $`H`$, write $`C=H^{-1}(i)`$ for either color, and let $`\mathcal V_K`$ be the nonempty zero sets of lists of at most $`K`$ rank-two equations.

**Equivalence.** Two extremal identities hold.

```math
\begin{aligned}
\min_{V\in\mathcal V_K}|V\cap C| &=\min_{\dim A=d}|A\cap C|,\cr
\min_{V\in\mathcal V_K}\frac{|V\cap C|}{|V|} &=\min_{\dim A=d}\frac{|A\cap C|}{2^d}.
\end{aligned}
```

Here $`A`$ runs through affine flats. Every nonempty $`V`$ in the minima has size at least $`2^d`$, so any support threshold $`1\le s\le2^d`$ gives the same identities.

**Proof.** For a fixed presentation $`a_ib_i+c_i=0`$, partition according to $`a_i=\sigma_i`$ for every $`i`$. Each cell has at most $`2K`$ affine constraints, consisting of those fixed first factors and the equations $`c_i+\sigma_i b_i=0`$. Each nonempty cell has dimension at least $`d`$ and partitions into $`d`$-flats. Absolute counts sum and fractions average over these flats.

Conversely a $`d`$-flat has $`n-d\le2K`$ independent affine defining constraints. For a pair of desired constraints $`u=v=0`$, the single equation $`uv+u+v=0`$ enforces their conjunction. Leave a last constraint affine when needed. This represents every $`d`$-flat using at most $`K`$ allowed equations. $`\square`$

In particular Section 1 also gives the exact worst **relative** minority for majority on a nonempty rank-two list. With $`e=\min(2K,n)`$ it equals $`B_n(e)/2^{n-e}`$, attained by fixing $`e`$ coordinates to one. For every $`d`$-flat the denominator is $`2^d=2^{n-e}`$, and its minority count is bounded by Section 1.

Arbitrary quadratic equations can give a smaller relative minority even when the absolute formula agrees. At $`n=5,K=1`$, the rank-two minimum fraction is $`1/8`$. The single unrestricted equation $`\sum_i x_i+\sum_{i\lt j}x_ix_j=0`$ accepts precisely the weight layers $`0,3,4`$. Its minority fraction is $`1/(1+10+5)=1/16`$.

With error $`\epsilon=1/10`$, Li's Theorem 1.7 gives a single uniform polynomial-time bit and a constant $`c\gt 1`$. Whenever $`n-2K\ge\lceil c\log n\rceil`$, each color occupies at least $`2/5`$ of every nonempty rank-two variety. The absolute count is at least $`\lceil (2/5)2^{n-2K}\rceil`$. More generally the fraction is $`1/2-\epsilon`$ at the corresponding threshold $`c(\epsilon)\log n`$. [Li, Theorem 1.7](https://arxiv.org/html/2303.06802v2#S1.SS1)

The boundaries matter. If $`K\ge\lceil n/2\rceil`$, then $`d=0`$ and singletons are possible. At support $`s\gt 2^d`$ there is still the lower bound $`\lceil s/2^d\rceil\min_{\dim A=d}|A\cap C|`$ from the partition, but the extremal $`d`$-flats themselves can be ineligible. For $`n=2,K=1,s=3`$, any evenly balanced bit disperses every eligible set, while every zero-dimensional flat is monochromatic. For unrestricted quadratic equations, $`x_1x_2+x_3x_4=1`$ already gives six points in four variables, an impossible size for a disjoint union of planes. In binary-mask notation these are $`3,7,11,12,13,14`$. The fifteen pairwise XORs give $`1,\ldots,15`$ exactly once, excluding any four points of a plane.

## 3. The all-nonempty threshold for arbitrary colorings

For either model let $`K^*(n)`$ be the largest integer $`K`$ for which some bit disperses every nonempty variety of at most $`K`$ equations. For all sufficiently large $`n`$, both models satisfy

```math
K^*(n)=\tfrac n2-\Theta(\log n).
```

The bits witnessing the unrestricted lower bound below are selected nonuniformly. The preceding application of Li gives a uniform bit attaining this order for rank-two equations.

**Finite existence bound.** Let $`D=1+n+\binom n2`$. For $`2K\le n`$, a nonempty zero set of $`K`$ ordinary quadratics has at least $`2^{n-2K}`$ points. The top-monomial argument in Section 1 puts a point in each of $`2^{n-e}`$ fibers. The same proof includes constant indicators. A uniformly random table is monochromatic on a fixed $`v`$-point set with probability $`2^{1-v}`$. Padding shorter lists with the zero equation yields at most $`2^{KD}`$ lists. Thus a suitable coloring exists if

```math
2^{n-2K}\gt KD+1.
```

For rank-two lists one can replace $`KD`$ by $`3(n+1)K`$, by describing three affine forms for every equation. For example, at $`n\ge4`$ with the displayed budgets nonnegative, one may take $`K=\lfloor(n-3\log n)/2\rfloor`$ in the unrestricted model and $`K=\lfloor(n-2\log n-2)/2\rfloor`$ in the rank-two model. These choices are sufficient values.

**Finite obstruction.** Every bit has a monochromatic affine flat of dimension $`t`$ as soon as

```math
2^{-2^t}\gt (2^t-1)2^{-n},\qquad 0\le t\le n .
```

To see this, take the color $`A`$ of density $`\rho\ge1/2`$, and sample a uniformly random base $`x`$ and independent uniform directions $`h_1,\ldots,h_j`$, allowing dependencies. Let $`P_j`$ be the probability that all vertices are in $`A`$. At fixed $`h_1,\ldots,h_j`$ let $`G(x)`$ indicate the corresponding full cube. Extending by an independent $`h_{j+1}`$ yields conditional probability $`(\mathbb E_xG(x))^2`$, since $`x,x+h_{j+1}`$ are independent. Averaging and squaring gives $`P_{j+1}\ge P_j^2`$, whence $`P_t\ge\rho^{2^t}`$. Dependence of the directions has probability at most $`\sum_{j=0}^{t-1}2^{j-n}=(2^t-1)2^{-n}`$. The strict inequality guarantees a full-dimension monochromatic flat. The argument is a cube-counting proof. The monograph's Section 6.17 proves a stronger complete-coset density bound by a different iteration.

Pairing the $`n-t`$ defining affine constraints of the flat produces a monochromatic example with $`\lceil(n-t)/2\rceil`$ rank-two equations. In particular, for $`n\ge8`$ one may take $`t=\lfloor\log(n/2)\rfloor`$, which satisfies the strict inequality. This gives $`K^*(n)\le\lceil(n-t)/2\rceil-1`$ in both models and proves the asymptotic claim together with the finite existence bounds.

**Sharper rank-two threshold.** Let $`d_{\rm aff}(n)`$ be the least dimension for which some coloring disperses every affine flat of that dimension. A coloring that works in dimension $`d`$ also works in every higher dimension by partition into $`d`$-flats. Section 2 therefore gives the exact integer identity

```math
K^*_{\rm rank\,2}(n)=\left\lfloor\frac{n-d_{\rm aff}(n)}2\right\rfloor .
```

The identity yields $`K^*_{\rm rank\,2}(n)=(n-\log n)/2+O(\log\log n)`$. Indeed there are at most $`2^{n(d+1)}`$ affine $`d`$-flats by recording a base and an ordered basis. A random coloring disperses all of them if $`2^d\gt n(d+1)+1`$. For all large $`n`$, taking $`d=\lceil\log n+\log\log n+2\rceil`$ satisfies this strict inequality. The finite monochromatic-flat bound gives $`d_{\rm aff}(n)\gt \lfloor\log(n/2)\rfloor`$. The leading coefficient of the logarithmic correction follows for nonuniform colorings. Li's cited explicitness theorem does not specify this coefficient.

## 4. Verifiable tests on gate-elimination paths

The weighted result in the supplied monograph takes $`K_w=\lceil(102n+50)/50\rceil`$, permits $`s\ge1`$ with $`4s\le2^t`$, and gives $`61n\le20g+102t`$ from the stated universal dispersal hypothesis. Its rank-two specialization uses the same budget. At $`K_w`$ the $`d`$ in Section 2 is zero. Universal dispersal at polynomial support, or even support $`2^{o(n)}`$, therefore still needs an argument for large varieties at this larger budget. The following tests apply to individual reachable leaves. [Weighted disperser bound](https://github.com/nameonething/mcsp-circuit-bounds-lean/blame/add7a5a1e0fdc75fa4f6e5c463748f44db574db5/McspLean/WeightedQuadElim.lean#L15701-L15715) · [Rank-two specialization](https://github.com/nameonething/mcsp-circuit-bounds-lean/blame/add7a5a1e0fdc75fa4f6e5c463748f44db574db5/McspLean/WeightedQuadElim.lean#L19012-L19026)

### Indicator degree

Given the branch equations with their constants chosen for the actual outcomes, the polynomial $`P_L=\prod_i(1+q_i)`$ is exactly the terminal-leaf indicator. The coefficient of $`x^S`$ is $`\bigoplus_{T\subseteq S}P_L(1_T)`$. Evaluating the list at every point, then applying the Boolean Möbius transform, gives the exact degree using $`O(n2^n)`$ operations after evaluation. The identically zero table describes an empty leaf.

A polynomial-time upper bound can remove redundancies before forming the product. Gaussian-eliminate the vectors of quadratic, linear, and constant coefficients. The full row span gives the same zero set. Choose a basis with $`u`$ rows whose pure quadratic parts are independent and the remainder affine. An inconsistent constant row proves emptiness. Otherwise solve the affine equations, substitute affine coordinates on their solution subspace, and repeat until no independent affine constraint remains. There are at most $`n`$ nontrivial restrictions. If $`a`$ is the total affine codimension removed and $`u`$ independent quadratic equations remain, a nonempty leaf satisfies

```math
\deg P_L\le a+\min(n-a,2u).
```

In affine coordinates $`(z,y)`$ putting the constraints at $`z=0`$, the indicator is $`\prod_{j=1}^a(1+z_j)P_{\rm res}(y)`$. Its degree equals $`a+\deg P_{\rm res}`$, since the factors use disjoint variables and $`P_{\rm res}\ne0`$. Invertible affine coordinate changes preserve Boolean degree by applying the same upper bound in both directions. Any certified $`e_0\le r`$ bounding $`\deg P_L`$ guarantees $`B_n(e_0)`$ points of each majority color on that leaf.

The actual reachable leaf $`T^p`$ of monograph Section 6.4 has $`n=2p`$ and $`T=\{00,01,10\}`$. Its indicator $`\prod_{j=1}^p(1+a_jb_j)`$ has degree $`2p`$, despite its volume $`3^p`$. Its minority count for tie-to-one majority is exactly $`2^p`$ for $`p\ge2`$. Precisely the $`2^p`$ words with one nonzero bit in every pair reach weight $`p`$, and $`3^p-2^p\ge2^p`$. For $`p=1`$ the minority is one.

### Exact affine-flat candidates from three orientations per test

Write each rank-two branch as $`a_ib_i+c_i=0`$. For any contained affine flat $`F=x+U`$, the restriction of the equation's polar form to $`U`$ vanishes. That restriction is $`\bar a_i\otimes\bar b_i+\bar b_i\otimes\bar a_i`$, where the bars denote slopes restricted to $`U`$. If the two slopes were independent, suitable $`u,v\in U`$ mapping to $`(1,0),(0,1)`$ would give value one. Thus at least one of $`a_i,b_i,a_i+b_i`$ is constant on $`F`$.

All three can serve as the first factor. The three rewritten triples are $`(a_i,b_i,c_i)`$, $`(b_i,a_i,c_i)`$, and $`(a_i+b_i,a_i,c_i+a_i)`$, using $`a_i^2=a_i`$. For each equation choose one triple $`(A_i,B_i,C_i)`$ and one bit $`\sigma_i`$. Define the affine cell by $`A_i=\sigma_i,\ C_i+\sigma_i B_i=0`$ for every $`i`$. Each nonempty cell lies in the leaf, and every contained flat lies in some cell. In particular every inclusion-maximal contained flat occurs as a set among these candidates, possibly several times. This proves an exact test for the largest contained affine dimension, namely the maximum of $`n-\mathrm{rank}M`$ over the consistent systems. An exhaustive search takes $`6^K\mathrm{poly}(n,K)`$ time. A positive witness needs only one trit and one bit per equation and has a polynomial-time Gaussian-elimination verifier.

Fix one set of orientations before examining the input point. Then the different feasible $`\sigma`$ partition the leaf. For a leaf $`L(x)`$ reached by a uniform input $`x`$, choose orientations as a function of the leaf alone, and write $`d(x)`$ for the dimension of its cell. This dimension is computable from the list, its orientations and $`x`$ by evaluating the first factors and calculating one matrix rank. If $`f`$ is constant on each terminal leaf and $`H`$ has an $`\epsilon`$-balanced bit on each affine flat of dimension at least $`k`$, then

```math
\Pr[f(x)\ne H(x)]\ \ge\ (1/2-\epsilon)\Pr[d(x)\ge k].
```

The proof sums the error count over the disjoint good cells. An orientation chosen separately for each point can certify existence of a good flat, but its cells may overlap and summing their sizes would overcount. On $`T^p`$ with first factors $`a_i`$, exactly $`\binom pj2^j`$ rows occupy cells of dimension $`j`$. Indeed the $`p-j`$ pairs with $`a_i=1`$ are forced, while the other pairs have $`a_i=0`$ and two admissible choices of $`b_i`$. Thus $`d(x)`$ on the uniform leaf has the binomial distribution with parameters $`p,2/3`$.

### Quadratic graph certificates

A polynomial-time verifier can certify a high-entropy quadratic image inside a specified leaf. Supply a degree-at-most-two map $`\phi:\mathbb F_2^m\to\mathbb F_2^n`$ in algebraic normal form and an affine map $`R:\mathbb F_2^n\to\mathbb F_2^m`$. Check $`R\phi(u)=u`$ and $`q_i(\phi(u))=0`$ for every $`i`$. The polynomials in the first check have degree at most two, and the latter at most four. For a Boolean polynomial of degree at most $`j`$, its values on all inputs of weight $`\le j`$ determine every coefficient by the Möbius formula. Both checks are therefore polynomial in $`n,m,K`$, with $`m\le n`$ on any valid certificate. The affine left inverse proves injectivity. Uniform inputs to $`\phi`$ give the uniform distribution on $`2^m`$ points in the leaf.

Choose the first output bit of the explicit quadratic-source extractor of Chandrasekaran, Goodman and Zuckerman at the threshold $`k=\lceil(\log n)^C\rceil`$ supplied by their Theorem 1.3. At $`m\ge k`$, the certificate gives at least $`(1/2-\epsilon)2^m`$ leaf points of each color, where $`\epsilon=n^{-\Omega(1)}`$. Disjoint such images add their guaranteed counts. More generally any witnessed nonnegative fractional packing of such supports with pointwise coverage at most one contributes $`(1/2-\epsilon)\sum_j w_j2^{m_j}`$ witnesses per color.

For instance, the graph $`u\mapsto (u,(u_i u_j)_{i\lt j})`$ has $`m`$ input coordinates, $`n=m+\binom m2`$, and one rank-two equation per product coordinate. Projection gives $`R`$. It contains no affine plane. Projecting a hypothesized plane gives two independent directions $`v,w`$, while the second derivative of every product coordinate would force all $`v_iw_j+v_jw_i`$ to vanish. This contradicts independence. Thus the certificate handles plane-free sets at a budget of $`n-m`$ tests. The monograph already analyzes this Veronese map and gives stronger image-avoidance examples in Sections 6.3 and 6.21. Arbitrary common zero sets can exclude every high-entropy quadratic image. Its quadratic graph results in Section 6.2 exploit additional structure. The certificate here gives a directly checkable condition on the equations of one path. [Chandrasekaran, Goodman and Zuckerman, Theorems 1.3 and 9.4](https://arxiv.org/html/2611.07266v1#S1)

## Verification

Run **python -B quadratics/check_equation_budget.py** from the workspace root. The independent finite calculations enumerate all one-equation unrestricted systems through five bits and all two-equation systems on three and four bits. They compare the exact minimum to the majority formula. They verify the disjoint-flat partition and converse for every single rank-two test through five bits. The three-orientation description recovers every maximal flat on all 8,256 unordered pairs of three-variable single-test sets, including repeated tests, and all 1,152 four-variable single-test sets. The checker also tests the rank-four counterexample and the cell-size distribution on the $`6,561`$ rows of $`T^8`$. The general theorems follow from the proofs above.
