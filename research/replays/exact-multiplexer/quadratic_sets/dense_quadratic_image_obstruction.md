# Large rank-two varieties that capture exponentially little of every quadratic source

For every fixed rational $`0\lt \delta\le1`$ and sufficiently large $`n`$, one can deterministically construct $`t=\lceil(1+\delta)n\rceil`$ equations $`a_i(x)b_i(x)=0`$, where $`a_i,b_i`$ are binary affine forms, with the following properties. Their common zero set $`V\subseteq\mathbb F_2^n`$ has

```math
|V|\gt \tfrac12\,2^n(3/4)^t.
```

Put $`s=\lceil16(1+\delta)/\delta\rceil+1`$, $`\ell=\lceil4(1+\delta)/\delta\rceil`$, $`R=\binom{s}{2}+1`$, and $`k=R\ell`$. For **every** quadratic map $`F:\mathbb F_2^m\to\mathbb F_2^n`$, with arbitrarily many uniform input bits $`U_m`$ and output min-entropy $`h`$,

```math
\Pr[F(U_m)\in V]\ \le
   \min\left\{1,\left[\binom{2^k}{2}\,2^{-h}\right]^{1/2^k}\right\}. \tag{1}
```

The construction takes $`2^{O_\delta(n)}`$ deterministic time. For any desired fixed $`\epsilon\gt 0`$, one may choose $`\delta`$ small enough to obtain $`\log_2 |V|\ge(\log_2(3/2)-\epsilon)n`$. The original budget $`K=\lceil(102n+50)/50\rceil`$ includes all $`t`$ equations. Formula (1) applies to a convex mixture whose individual sources all have min-entropy at least $`h`$. It gives statistical distance at least one minus its right-hand side between that mixture and the uniform distribution on $`V`$.

Section 6.3 of the supplied monograph gives a different uniform polynomial-time explicit family using bounded-degree maps, with a smaller guaranteed exponential support rate. Section 6.13 gives the rate approaching $`\log_2(3/2)`$ for excluding affine flats and large sumsets. The result here reaches the latter rate for approximate containment of *arbitrary quadratic images*. It establishes an obstruction to a structural reduction from zero sets to polynomial-image sources. A particular bit can be balanced on $`V`$ without such a reduction.

## 1. Quadratic annihilators

If a Boolean quadratic $`p`$ on $`s`$ bits has alternating polar rank at least six, the only Boolean quadratics $`q`$ for which $`pq`$ vanishes identically are $`0`$ and $`1+p`$.

Make an invertible linear input change to put the homogeneous degree-two part of $`p`$ in the form $`\sum_{j=1}^r x_{2j-1}x_{2j}`$, $`r\ge3`$; all lower-degree terms remain affine. Let $`q_{ab}`$ be a coefficient in the quadratic part of $`q`$ outside these designated disjoint pairs. Choose a designated pair disjoint from the designated pairs containing $`a,b`$. This is possible since at most two pairs are used. The coefficient of the degree-four monomial on those four coordinates in $`pq`$ is precisely $`q_{ab}`$: only the chosen designated pair lies completely in that four-set. Hence all such $`q_{ab}=0`$. The coefficient on the union of two designated pairs is the sum of the corresponding two coefficients of $`q`$. All designated-pair coefficients of $`q`$ are therefore equal, so $`q=c p+L`$ with $`c\in\mathbb F_2`$ and $`L`$ affine. The relation $`pq=0`$ says $`p(c+L)=0`$. A nonzero nonconstant affine function cannot vanish on the support of $`p`$. Indeed, after a change making it a coordinate, $`p`$ would vanish on a hyperplane and factor as an affine function times its affine defining indicator, giving polar rank at most two. A constant one cannot vanish there either. Thus $`q=c(p+1)`$, proving the claim.

There are at most $`2^{5s+1}`$ quadratics of polar rank at most four on $`s`$ bits. Each is a sum of at most two products of homogeneous linear forms and one affine function. Parameter counting gives the bound.

## 2. Two types of finite witnesses

We forbid an affine $`\ell`$-flat and the following quadratic images. For a map $`f:\mathbb F_2^s\to\mathbb F_2^n`$ write $`B_f(u,v)=f(u+v)+f(u)+f(v)+f(0)`$. Forbid $`f(\mathbb F_2^s)`$ if the $`\binom{s}{2}`$ vectors $`B_f(e_i,e_j)`$, $`i\lt j`$, are linearly independent. No assumption on the linear or constant coefficients is needed.

One independent pair of uniformly random ambient affine forms gives a random test $`ab=0`$. On an affine $`\ell`$-flat the pullbacks are independent uniform affine functions on $`\ell`$ variables. If both are nonzero and have disjoint supports, they are complements. The chance of accepting the whole flat is at most $`3\cdot2^{-(\ell+1)}`$. Counting all affine parametrizations by $`2^{n(\ell+1)}`$, the expected number surviving $`t`$ independent tests is at most

```math
2^{n(\ell+1)}(3\cdot2^{-(\ell+1)})^t\le 2^{-n}
```

at the chosen constants.

For the quadratic witness put $`H=\binom{s}{2}`$. Ambient affine forms pulled back through $`f`$ form a binary linear space $`W`$ of scalar quadratics. The independence condition gives $`\dim W\ge H`$, since all $`H`$ quadratic coefficients can be prescribed. The two pullbacks of $`a,b`$ are independent uniform elements of $`W`$, of dimension $`w`$. Among the first pullbacks of rank at least six, each has at most two annihilators in $`W`$, by section 1. There are at most $`2^{5s+1}`$ other possible first pullbacks, each with at most $`2^w`$ partners. Thus one test accepts the whole image with probability at most $`2^{5s+2-H}`$. Counting every quadratic map on $`s`$ input bits by its $`1+s+H`$ vector coefficients, the expected number of surviving witnesses is at most

```math
2^{n(1+s+H)}\bigl(2^{5s+2-H}\bigr)^t\le2^{-n}.
```

Indeed $`\delta H\ge8(1+\delta)s`$ and the exponent divided by $`n`$ is at most $`1+s+(1+\delta)(5s+2)-\delta H`$. The parameters $`s,\ell`$ are constant at fixed $`\delta`$, even when the source entropy later tends to infinity.

## 3. Why high-entropy quadratic images force a witness

Consider any injective quadratic map $`f:\mathbb F_2^k\to\mathbb F_2^n`$. Its image contains one of the two witnesses from section 2. We include the argument. The first step is the derivative-linearization principle for quadratic sources used by Chandrasekaran, Goodman and Zuckerman. [Quadratic Extractors, Theorem 3.7](https://arxiv.org/html/2611.07266v1#S3.SS4)

Maintain an affine restriction of the inputs on which the map has form $`g(z)+L(u)`$, where $`u`$ has $`i`$ bits, $`L`$ is injective and $`z`$ has at least $`k-iR`$ bits. Initially $`i=0`$. If $`i=\ell`$, fixing $`z`$ gives an $`\ell`$-flat in the image. If instead some nonzero direction $`a`$ has $`\mathrm{rank}\,B_g(a,\cdot)\lt R`$, restrict $`z`$ to the kernel of $`B_g(a,\cdot)`$. This loses at most $`R-1`$ dimensions and retains $`a`$ by alternation. Write the restricted parameter as $`z=z'+ba`$ on a complement of $`a`$. The increment $`g(z'+a)+g(z')`$ is constant on the kernel. It supplies another linear output direction, independent of the previous $`L`$-directions by the original injectivity. Moving $`b`$ to the linear parameters restores the invariant with $`i+1`$. The residual dimension is positive for $`i\lt \ell`$ since $`k=R\ell`$.

It remains to treat a quadratic submap $`g`$ with $`\mathrm{rank}B_g(a,\cdot)\ge R`$ in every nonzero input direction. Choose a nonzero first axis. Suppose $`i\lt s`$ axes span $`U`$, with their $`\binom i2`$ polar values independent, spanning $`D`$. For a uniform candidate $`v`$, failure of the $`i`$ new vectors $`B_g(u_j,v)`$ to be independent modulo $`D`$ requires $`B_g(a,v)\in D`$ for some $`0\ne a\in U`$. Its probability is less than $`2^{i+\binom i2-R}\lt 1`$ by the union bound. Every $`v\in U`$ is among the failures. We can therefore extend the axes, giving $`s`$ independent directions with independent pairwise polar values. Restrict $`g`$ to their span and fix the linear parameters to obtain the second forbidden witness.

To deduce (1), put $`p=\Pr[F(U_m)\in V]`$. Take independent uniform $`z,h_1,\ldots,h_k\in\mathbb F_2^m`$ and the $`2^k`$ positions $`z+\sum_i b_ih_i`$. The probability all positions lie in $`F^{-1}(V)`$ is at least $`p^{2^k}`$. Indeed let $`C_j`$ be the probability that a random $`j`$-cube lies in this set. Conditional on its first $`j`$ directions, the two basepoints $`z,z+h_{j+1}`$ are independent uniform points, so Jensen gives $`C_{j+1}\ge C_j^2`$ starting from $`C_0=p`$. Distinct positions in the random cube are pairwise independent and uniform. Therefore any pair has equal $`F`$-outputs with probability at most $`2^{-h}`$. If $`p^{2^k}\gt \binom{2^k}{2}2^{-h}`$, there is a cube contained in the preimage with all $`2^k`$ outputs distinct. Restricting $`F`$ to it gives a contained injective quadratic map on $`k`$ parameters, which we just proved impossible. This establishes (1), irrespective of possible collapsed directions in other random cubes.

## 4. Volume and deterministic construction

Let $`X`$ be the number of points satisfying the random tests and let $`Z`$ count the forbidden parametrizations. Every point survives with probability $`(3/4)^t`$, and survival indicators at distinct points are pairwise independent because affine form evaluations at two distinct points are independent. Thus $`\mu=\mathbb E X=2^n(3/4)^t`$ and $`\mathrm{Var}\,X\le\mu`$. The preceding union bounds give $`\mathbb E Z\le 2^{1-n}`$. For $`0\lt \delta\le1`$, $`\mu=2^{\Omega_\delta(n)}`$. It follows that

```math
\mathbb E\left[Z+4(X-\mu)^2/\mu^2\right]\lt 1
```

for sufficiently large $`n`$. Choose the $`t`$ pairs successively to minimize the conditional mean of this quantity. With the entire system fixed, $`Z=0`$ and $`X\gt \mu/2`$.

All means can be evaluated exactly in $`2^{O_\delta(n)}`$ time overall. Enumerate all candidate affine pairs and all fixed-size witness parametrizations, testing independence and containment on their constant-size domains. For a surviving witness the expectation of its indicator is the fraction of single pairs accepting it, raised to the number of still-unfixed independent pairs. For the second-moment term evaluate single-point and ordered distinct-point survival on the surviving fixed-prefix rows, using respectively $`(3/4)^{t-i}`$ and $`(3/4)^{2(t-i)}`$ with $`i`$ fixed tests. The probabilities have polynomial bit length for fixed $`\delta`$. This provides explicit equations by exponential preprocessing. It leaves the unconditional uniform polynomial-time bit for all weighted varieties open.

The standard-library checker verifies the annihilator dimension on both fibers of all 13,888 nondegenerate six-variable homogeneous quadratics, covering all 1,777,664 rank-six quadratics by translation. It tests the polar extension step on the injective field maps $`x\mapsto x^3`$ over $`\mathbb F_{2^5}`$ and $`\mathbb F_{2^9}`$, and checks 131,072 affine-square and event combinations for the cube inequality. The asymptotic sizes and uniform capture bound follow from the proof.
