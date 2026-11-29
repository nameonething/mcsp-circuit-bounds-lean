# Address lower bounds for bounded-degree selector replacements

Let $`G=(V,E_G)`$ be a finite simple graph. A single forward map $`E:2^V\to [M]`$ is shared by a family of Boolean functions $`F_a=d_a\circ E`$. Each $`F_a`$ is zero on the empty set and one on every graph edge. A physical coordinate $v$ is ignored by $`F_a`$ if toggling its membership leaves the function unchanged on every input. Write $`J_a`$ for the ignored set. Adjacent vertices cannot both be ignored. A normalized function takes value one at every essential singleton.

The hidden parameter ranges over the **whole Cartesian product** $`a\in\prod_{i=1}^q[L_i]`$. For each block $i$ there are distinct designated vertices $`v_{i,t}`$, one for every $`t\in[L_i]`$, and

```math
v_{i,t}\in J_a \quad\Longleftrightarrow\quad a_i=t.
```

Assume every designated port has degree at most $\Delta\ge1$. Write $`U_i=\bigcup_t N(v_{i,t})`$. Neighborhoods may overlap across blocks. Assume that for every $a$ each essential port has at least one neighbor in $`J_a`$, and each essential vertex in $`\bigcup_i U_i`$ has positive singleton value under $`F_a`$. Both conditions follow if all $`J_a`$ are maximal independent sets. Indeed every essential vertex then has an ignored neighbor, so removing that neighbor from their edge preserves its value one. This applies to fitting functions whose supports are minimum graph covers.

## The local bound

Suppose membership of each $`w\in U_i`$ in $`J_a`$ depends only on $`a_i`$. Then

```math
\log_2 M\ \ge\ \frac1\Delta\sum_{i=1}^q\log_2 L_i .
```

Fix $i$ and fix all the other parameter values. The profile of $`w\in U_i`$ along this line is $`C_w=\{t:w\in J_{(a_{-i},t)}\}\subseteq[L_i]`$. Any $`w\in U_i`$ is adjacent to some $`v_{i,t}`$, which is ignored when $`a_i=t`$. Hence $`C_w\ne[L_i]`$. For each $t$, form two sets of distinct profiles

```math
X_t=\{C_w:t\in C_w,\ w\in U_i\},\qquad
Y_t=\{C_w:w\in N(v_{i,t})\}.
```

Here $`X_t\cap Y_t=\varnothing`$, $`|Y_t|\le\Delta`$, and $`X_s\cap Y_t\ne\varnothing`$ whenever $s\ne t$. The last property uses the ignored neighbor of the essential port $`v_{i,t}`$ at $`a_i=s`$.

In a uniform permutation of the union of the profile sets, the event that all elements of $`X_t`$ precede all elements of $`Y_t`$ has probability $`1/\binom{|X_t|+|Y_t|}{|Y_t|}`$. Two different events are incompatible. Elements of $`X_s\cap Y_t`$ and $`X_t\cap Y_s`$ would have to occur in both relative orders. This is the set-pairs inequality. [Bollobás, *On generalized graphs* (1965)](https://doi.org/10.1007/BF01904851)

Writing $`D_t=|X_t|`$, the product formula gives $`\binom{D_t+\Delta}{\Delta}=\prod_{h=1}^\Delta(1+D_t/h)\le(1+D_t)^\Delta`$. Therefore

```math
\sum_{t=1}^{L_i}(1+D_t)^{-\Delta}\le1,\qquad
\frac1{L_i}\sum_t\log_2(1+D_t)\ge \frac{\log_2 L_i}{\Delta}.
```

The second inequality applies Jensen's inequality to $2^{-\Delta x}$. Independently in each block, choose a baseline symbol $`t_i`$ maximizing $`D_t`$. Among the neighbors ignored at this baseline choose one physical representative for every distinct profile in $`X_{t_i}`$. A local probe chooses one of these singletons or the empty set. Its full status trace is zero on the empty probe and is the complement indicator of $`C_w`$ on a singleton. All $`1+D_{t_i}`$ traces are distinct, since every $`C_w`$ is proper.

Take the union of one probe from each block. Every chosen singleton has a nonconstant status along its own coordinate, since its profile is proper and contains the baseline symbol. A vertex used in block $i$ therefore cannot also be used in another block whose selected representatives are insensitive to $i$. Two different tuples differ in some block $i$. Vary just $`a_i`$ from baseline to a symbol distinguishing their local traces. Every vertex used in the other blocks remains ignored. After deleting those vertices the two decoded values are zero and one. Therefore the physical unions must have distinct addresses. The resulting lower bound is $`M\ge\prod_i(1+\max_t D_t)`$, which implies the displayed bound.

The exact one-block inequality also gives $`D_{\max}\ge\min\{d\ge0:\binom{d+\Delta}{\Delta}\ge L_i\}`$. For all $`L_i\ge2`$, the original designated ports alone give the elementary bound $M\ge2^q$ even without the degree or locality assumptions. In each block choose either the baseline ignored port or the empty probe, then change one parameter coordinate. Here essential ports have positive singleton values because they have ignored neighbors. Blocks with $`L_i=1`$ contribute no factor.

## Conditional extension to a bounded number of other parameters

For each $`w\in U_i`$, suppose its ignored membership is determined by the coordinates in some fixed $`T_w\subseteq[q]`$ with $`|T_w\setminus\{i\}|\le k`$. Dependencies may vary from one physical neighbor to the next. For any $0\lt \theta\le1$ and $k\ge1$,

```math
\log_2 M \ \ge
   \frac{\theta(1-\theta)^k}{\Delta}\sum_i\log_2 L_i .
```

At $k\ge1$, choose $\theta=1/(k+1)$ for the factor $`k^k/(k+1)^{k+1}\ge1/[e(k+1)]`$. The fully local result uses $\theta=1$ and factor one at $k=0$.

For an arbitrary baseline $a$, let $`D_i(a)`$ count the profiles of baseline-ignored neighbors along the coordinate line through $a$. On every line the set-pairs and Jensen bounds still apply. Averaging first over $`a_i`$, then over the other coordinates, gives at least one common baseline with

```math
\sum_i\log_2(1+D_i(a))\ge\frac1\Delta\sum_i\log_2 L_i .
```

Choose one representative of every counted profile at this baseline. Form $`R\subseteq[q]`$ by including each block independently with probability $\theta$. In every chosen block $i$ retain those representatives satisfying $`T_w\cap(R\setminus\{i\})=\varnothing`$. If $`D'_i`$ survive, then conditional on $i\in R$ their expected number is at least $`(1-\theta)^kD_i`$. For $`0\le s\le D_i`$, concavity gives the lower chord bound $`\log_2(1+s)\ge(s/D_i)\log_2(1+D_i)`$ when $`D_i\gt 0`$. The zero case contributes nothing. Consequently

```math
\mathbb E_R \sum_{i\in R}\log_2(1+D'_i)
    \ \ge\ \theta(1-\theta)^k\sum_i\log_2(1+D_i).
```

For every realized $R$, the product test in the local proof distinguishes all $`\prod_{i\in R}(1+D'_i)`$ probe tuples. Changing one retained block leaves every representative in a different retained block at its baseline ignored status. A representative cannot be retained twice, since its membership changes on the line of either block using it. Taking a set $R$ attaining at least the expectation proves the bound.

## A necessary sensitivity bound without a locality promise

At each baseline $a$, choose one physical representative for every distinct profile in $`X_{a_i}`$ for every block $i$. Write $`\mathcal R_i(a)`$ for this set and $`D_i(a)=|\mathcal R_i(a)|`$. For $`w\in\mathcal R_i(a)`$, let $`s_i(w,a)`$ count the other coordinates $j\ne i$ for which some change of $`a_j`$ alone, from this baseline, changes whether $w$ is ignored. This count uses actual one-coordinate changes. Write $`Q=\sum_i\log_2 L_i`$ and assume $`Q\gt 0`$. Under a uniform independent choice of $a$, put

```math
W=\mathbb E_a\sum_i\log_2(1+D_i(a)), \qquad
\bar s=\frac1W\,\mathbb E_a\sum_{i:D_i(a)\gt 0}
 \frac{\log_2(1+D_i(a))}{D_i(a)}
 \sum_{w\in\mathcal R_i(a)}s_i(w,a).
```

The one-block inequalities give $`W\ge Q/\Delta\gt 0`$. For any fixed choice of representatives and any $0\lt \theta\lt 1$,

```math
\log_2 M\ \ge\ \theta(1-\theta)^{\bar s}W
\ \ge\ \frac{\theta(1-\theta)^{\bar s}}{\Delta}\,Q .
```

To prove it, draw $a$ and then the same random set $R$. Within each selected block retain a representative if none of its other sensitive directions lies in $R$. Its conditional survival probability is exactly $`(1-\theta)^{s_i(w,a)}`$. All off-block ignored statuses remain unchanged on every single tested coordinate line. Thus the previous injectivity proof, including the exclusion of a twice-retained physical vertex, still applies. The lower chord bound gives the average of $`(1-\theta)^{s_i(w,a)}`$ with the weights defining $\bar s$. Jensen's inequality for the convex function $s\mapsto(1-\theta)^s$ yields the assertion.

If $`\bar s\gt 0`$, optimizing $\theta$ gives $\theta=1/(1+\bar s)$. Since $(1+1/\bar s)^{\bar s}\le e$, every such full-product realization satisfies

```math
1+\bar s\ \ge\ \frac{Q}{e\Delta\log_2 M}.
```

When $\bar s=0$, letting $\theta$ tend to one yields the stronger $`\log_2 M\ge Q/\Delta`$. Thus a bounded-degree, strongly compressed full-product representation requires high average cross-block sensitivity at actual baselines. This conclusion assumes the designated-port, domination and singleton promises but makes no global locality or neighborhood disjointness assumption.

## Consequence and scope

For a common alphabet $L=2^b$, fixed $\Delta$ and fixed $k$, any such replacement needs $M=2^{\Omega(qb)}$ distinguishable addresses. In particular a reduction that stores $n=qb$ independent source choice bits this way cannot combine a polynomial address range in the produced graph order $N$ with $\log N=o(n)$. This is a restriction on replacements satisfying the full-product, graph and locality assumptions. A particular instance may require only some parameter vectors or allow each neighboring status to depend on many other choices. The theorem leaves the complexity of recovering one cover in that setting open.

Degree-one matchings nearly attain the exponent. For $q$ disjoint edges, one ignored endpoint per edge can be chosen independently, giving $2^q$ maximum independent sets. With physical bits $`x_{i,0},x_{i,1}`$, store all $q$ differences $`x_{i,0}\oplus x_{i,1}`$ and the offset $`\bigoplus_i x_{i,0}`$. Each decoder computes the parity of its chosen essential endpoints. It is zero at the empty input, one on every edge, normalized, and ignores precisely the complementary endpoints. This encoder has $2^{q+1}$ reachable addresses while the theorem requires at least $2^q$.

## Finite checks

Run `python check_selector_product.py` with Python 3.10 or later. The replay constructs finite graphs with maximal ignored sets, checks the exact set-pairs sum, verifies profile dependence and tests the forced zero or singleton-positive values on every reported product input. The normalized disjunction on each complement realizes these values. It covers private neighbor profiles with and without one other block dependency, including equality in the set-pairs sum. An additional 60-vertex graph has overlapping port neighborhoods and guarded shared-neighbor choices. On 81 baselines the checker finds 144 duplicates among the initially selected physical witnesses and verifies that each of 1,296 thinnings eliminates all cross-block repetitions in the retained list. A matching test evaluates the explicit parity encoder and every decoder on all physical inputs. The file `checks.txt` contains the resulting counts.
