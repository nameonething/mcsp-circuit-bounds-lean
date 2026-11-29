# The sharp rate for avoiding every fixed-degree polynomial source

For every fixed positive integer $`D`$ and fixed rational $`0\lt \delta\le1`$, there are constants $`k=k(D,\delta)`$ and $`n_0`$ with the following property. In $`2^{O_{D,\delta}(n)}`$ deterministic time, for every $`n\ge n_0`$ construct $`t=\lceil(1+\delta)n\rceil`$ affine product equations $`a_i(x)b_i(x)=0`$ in $`n`$ variables. Their common zero set has

```math
|V|\gt \tfrac12\,2^n(3/4)^t,\qquad
\Pr[F(U_m)\in V]\le
\min\left(1,\left[\binom{2^k}{2}2^{-h}\right]^{1/2^k}\right) . \tag{1}
```

The capture bound holds for any input length $`m`$ and any binary polynomial map $`F`$ of degree at most $`D`$ with output min-entropy $`h`$. It also holds for convex mixtures when every component satisfies that entropy threshold. The constant in the exponent of $`h`$ can be extremely small. There is no promise about arbitrary polynomial degree growing with $`n`$. For $`D=2`$, the adjacent quadratic proof gives much smaller constants without using Ramsey numbers.

The supplied monograph's affine-cover argument in §6.13 shows that a rank-two variety with more than $`(3/2)^n(4/3)^{b-1}`$ points contains an affine $`b`$-flat. Its uniform distribution is itself a polynomial source of degree one. Hence the largest possible asymptotic support exponent for avoiding fixed-degree polynomial sources of any prescribed entropy threshold $`h(n)\to\infty,\ h(n)=o(n)`$ is **exactly $`\log_2(3/2)`$**. Above this rate some such source lies wholly inside, while (1) gives capture tending to zero at every smaller fixed rate arbitrarily close to it. The construction fits the full weighted budget, since $`t\le2n`$.

## A finite Ramsey dichotomy for a vector-valued alternating tensor

Fix $`e\ge2`$, $`s\ge e`$ and $`l\ge e`$. There exists a finite $`N(e,s,l)`$ with the following property. For every alternating $`e`$-linear map $`T:(\mathbb F_2^N)^e\to W`$, with *arbitrary* finite-dimensional output space, one of two conclusions holds.

* An $`s`$-space has $`\binom se`$ independent tensor values on the $`e`$-subsets of a basis.
* An $`l`$-space has identically zero tensor.

Take a fixed ordered basis. Color its $`s`$-subsets by the entire subspace of binary linear relations on their $`\binom se`$ tensor values, in the order inherited from the subset. The finite number of colors depends on $`e,s`$ only; for example $`2^{2^{\binom se}}`$ is an upper bound. The finite hypergraph Ramsey theorem gives a homogeneous set of at least $`M=(s+2)(l+1)`$ ordered basis vectors when $`N`$ is sufficiently large. The relevant finite hypergraph Ramsey number gives one admissible $`N(e,s,l)`$. [Ramsey, On a Problem of Formal Logic](https://doi.org/10.1112/plms/s2-30.1.264)

If the common relation space is zero, any $`s`$ of these axes gives the first conclusion. Otherwise choose a fixed nonzero relation and a particular $`e`$-subset of its formal positions where the coefficient is one. From the homogeneous block choose $`l`$ ordered, disjoint pairs of basis axes, leaving at least $`s`$ spare axes before, after and between successive pairs. This fits in $`M`$. Use the sum of each pair as a new basis vector. For any $`e`$ of these pairs, put one axis from each into the chosen formal positions. Fill every other position with a single fixed spare axis, respecting order. All $`2^e`$ choices of one axis per pair give the same relation. Sum those relations in $`\mathbb F_2`$. Any term omitting one of the varied positions is repeated twice and cancels. The only surviving formal term uses all $`e`$ varied positions. By multilinearity, its sum is exactly $`T`$ on the $`e`$ pair-sums. This vanishes for every such choice of pairs, so alternation and multilinearity make $`T`$ zero on their entire $`l`$-dimensional span.

For a degree-$`e`$ polynomial map the $`e`$-fold additive derivative is constant as a function of its basepoint, is alternating and multilinear in its directions, and recovers the degree-$`e`$ squarefree coefficients on a basis. This follows by expanding each monomial, or by polarization. The zero-tensor alternative therefore decreases the degree of the restriction by at least one. If the original generating map was injective, so is every restriction.

## Finite witnesses and their hitting probabilities

Choose $`\ell=\lceil4(1+\delta)/\delta\rceil`$. For each $`2\le e\le D`$, take an odd integer $`J_e\ge36(e+2)+1`$ and an integer $`s_e\ge e`$ large enough that, writing $`H_e=\binom{s_e}e`$, $`B_e=\sum_{i\lt e}\binom{s_e}i`$, we have

```math
\delta H_e\ \ge\ (1+(1+\delta)J_e)B_e+3(1+\delta)+1.
```

This is possible because $`H_e/B_e`$ tends to infinity with $`s_e`$. The forbidden finite images are the affine $`\ell`$-flats and the degree-at-most-$`e`$ maps on $`s_e`$ parameters with $`H_e`$ independent top derivatives, for each $`e`$. Set $`k_1=\ell`$ and recursively $`k_e=N(e,s_e,\max(k_{e-1},e))`$, taking a nondecreasing choice of the bound $`N`$. Every injective degree-at-most-$`D`$ map on $`k=k_D`$ parameters has one of the forbidden images inside its image. Apply the tensor dichotomy and iterate each time the degree drops. If the degree is already smaller, restrict to the required number of inputs first. At degree one injectivity gives the forbidden affine flat.

We need a count for scalar polynomials with absolute signed bias at least $`1/3`$. On $`s_e`$ bits there are at most

```math
2^{\,1+J_e B_e} \tag{2}
```

such polynomials of degree through $`e`$. For its sign function $`g=(-1)^p`$, let $`\sigma`$ be the sign of $`\mathbb E g`$. At each fixed $`x`$ the random sign $`\sigma g(x)g(x+y)`$, for uniform $`y`$, has mean $`g(x)|\mathbb E g|`$. Each such signed derivative comes from a polynomial of degree at most $`e-1`$ and the common sign $`\sigma`$. The majority of $`J_e`$ independent derivatives disagrees at any fixed point with probability at most $`\exp(-J_e/18)\lt 2^{-e-1}`$ by the Bernoulli tail bound. Some chosen list therefore has relative error strictly below $`2^{-e-1}`$. Two distinct degree-at-most-$`e`$ polynomials have relative distance at least $`2^{-e}`$: fix the coordinates outside a highest-degree monomial of their difference, and at least one assignment of that monomial's coordinates gives value one. A given signed majority list approximates at most one such polynomial to the required accuracy. Counting its common sign and its $`J_e`$ lower-degree polynomials proves (2).

Now fix a degree-$`e`$ witness. Pullbacks of all ambient affine functions form a linear space of dimension $`w\ge H_e`$, because their top coefficients include every possible $`H_e`$-bit pattern. Independent uniform affine factors pull back to independent uniform members $`p,q`$ of that space. If $`pq=0`$ identically, then

```math
1=\mathbb E(-1)^p+\mathbb E(-1)^q-\mathbb E(-1)^{p+q}.
```

So one of $`p,q,p+q`$ has absolute bias at least $`1/3`$. Each is marginally uniform. By (2), the probability of accepting the entire witness is at most $`2^{3+J_e B_e-H_e}`$ for a single random equation. There are at most $`2^{n(H_e+B_e)}`$ such parametrizations in total. The parameter inequality makes the expected number surviving all $`t`$ tests at most $`2^{-n}`$ for each $`e`$. For affine flats the same bound follows from the single-equation acceptance probability at most $`3\cdot2^{-(\ell+1)}`$ and the count $`2^{n(\ell+1)}`$.

## From avoided maps to distributional capture

The random surviving volume $`X`$ has mean $`\mu=2^n(3/4)^t`$ and variance at most $`\mu`$ by pairwise independence. With $`Z`$ the total number of surviving forbidden maps, $`\mathbb E[Z+4(X-\mu)^2/\mu^2]\le D2^{-n}+4/\mu\lt 1`$ for large $`n`$. Fix the affine test pairs by exact conditional expectation. Every candidate witness has only a constant-size parameter cube. Enumerating its maps, the possible affine factors of one test, and the first two volume moments costs $`2^{O_{D,\delta}(n)}`$ overall as in the adjacent quadratic note. At the resulting $`V`$, $`Z=0`$ and $`X\gt \mu/2`$.

Finally, if $`F^{-1}(V)`$ has density $`p`$, a random $`k`$-cube of input positions lies entirely in it with probability at least $`p^{2^k}`$, by iterated Jensen. Two different positions have equal $`F`$-outputs with probability at most $`2^{-h}`$. If $`p^{2^k}\gt \binom{2^k}{2}2^{-h}`$, the variety contains an injective affine-domain restriction of $`F`$ on $`k`$ bits. It must contain one of the forbidden images. This contradiction proves (1).

The adjacent finite checker tests 802 formal polarization cancellations through degree five, all 65,536 pairs of scalar functions on three bits, including the 6,561 pairs with identically zero product, and 2,048 pointwise signed-derivative identities.
