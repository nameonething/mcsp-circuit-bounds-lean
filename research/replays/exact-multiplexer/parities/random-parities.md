# Randomized parity sketches at the quadratic ordinary circuit cutoff

Write $`E_s`$ for the tables on $`n`$ inputs of full-binary-basis circuit size at most $`s=n^2`$. A linear sketch chooses a list of parity measurements, possibly at random, before observing any values. Its decoder and construction can take unbounded computation time. Allow both false positives and false negatives, subject to any fixed worst-case error below $`1/2`$.

The best worst-case number of measurements is **$`(1+o(1))s\log_2 s`$**. The upper bound follows from the one-field-point fingerprint in the affine-specification proof. The following distribution on small circuits proves the lower bound for nonadaptive randomized sketches with two-sided error. The larger-field version also supplies the residual-dimension construction used in adaptive-parities.md, which proves the same sharp leading constant for fully adaptive queries.

## A distribution on small circuits

Fix a small constant $`\xi\gt 0`$ and a measurement dimension $`d=\Theta(s\log s)`$. The random circuit distribution below depends on $`n,d,\xi`$ alone. It has two versions. Every sample has size at most $`(1+o(1))d/\log d`$ in the first version and $`(2+o(1))d/\log d`$ in the second.

Take $`r=\lceil\log(d^2/\xi)\rceil+1`$ and $`K=\mathbb F_{2^m}`$ with $`m=\lceil\log(2nd/\xi)\rceil`$. Choose a random originally $`n`$-bit field multiplier followed by projection to $`r`$ bits, and independent uniform $`t_i\in K`$. Set $`y=h(x)`$ and $`u(x)=\prod_{i:x_i=1}t_i`$. For any fixed rank-$`d`$ binary system $`A`$, the greedy pivots are separated with probability $`1-\xi`$ or higher, by the pair bound. Conditional on that event, the folded columns $`C_{\cdot y}=\sum_{h(x)=y}A_{\cdot x}u(x)`$ have rank $`d`$ over $`K`$ with probability at least $`1-\xi`$, by the nonzero minor from the first proof. These properties serve only in the analysis.

Choose a power of two $`b`$ with $`k=d/b`$ between $`(\log d)^4`$ and $`2(\log d)^4`$. Put $`\eta=(\log d)^{-1/4}`$, $`K_0=\lceil(1+\eta)k\rceil`$. Hash each $`r`$-bit $`y`$ into $`b`$ bins using the low $`\log b`$ bits of a random polynomial of degree $`t-1`$ over $`\mathbb F_{2^r}`$, with $`t=\lceil10\log_2(d/\xi)/\eta\rceil`$. The bin assignments of any $`t`$ different cells are independent and uniform by interpolation.

Expand $`C`$ in a binary basis of $`K`$. On success of the first stage select any $`d`$ independent binary columns, using $`w_y\le m`$ columns at cell $`y`$. The probability that any bin receives more than $`K_0`$ selected pivot bits is at most $`\xi`$ for large $`n`$. For a fixed bin write $`u_y=(w_y/m)1_{\{y\text{ hits bin}\}}`$ and $`S=\sum_yu_y`$, of mean $`\mu=k/m`$. The sum of all ordered products of $`t`$ distinct $`u_y`$'s has expectation at most $`\mu^t`$. For $`S\gt t`$ it is at least $`S(S-1)\cdots(S-t+1)`$, since each item weighs at most one. Therefore the probability $`S\ge(1+\eta)\mu`$ is at most $`(\mu/((1+\eta)\mu-t))^t`$. We have $`t\le\eta\mu/2`$ for large $`n`$, and the displayed probability is less than $`\xi/b`$. Use the union bound. Write “good” for the three success events. Their probability is at least $`1-3\xi`$ for each fixed system. The circuit never queries the system.

Let $`L/K`$ have binary degree $`\ell`$, a multiple of $`m`$. Independently for each bin $`g`$, choose a pair $`a_g,b_g`$ uniformly in $`L^2`$. Store these $`2b\ell`$ bits as one multi-output lookup. The table is

```math
T(x)=\lambda\big(u(x)b_{g(y)} a_{g(y)}^{\,y}\big),
```

with $`y`$ interpreted as the nonnegative integer represented by its $`r`$ bits. Use $`a^0=1`$, also when $`a=0`$, and a fixed nonzero binary functional $`\lambda`$ on $`L`$. The first hash and weight cost $`O(n\log^2 n)`$, the $`t`$-wise independent bin function costs $`\mathrm{polylog}(n)`$, and binary powering uses $`O(r)`$ multiplications in a field of polylogarithmic degree. The pooled memory has the leading gate cost established in the first proof. Fields with any required multiple degree exist. A basis over $`K`$ and structure constants can be fixed in the circuit and found by exhaustive search in $`\exp(\mathrm{polylog}\,n)`$ time.

## Measure the output bias

Conditional on good initial parameters fix any nonzero binary row-combination $`v`$ of the original measurements. Its $`d`$ binary inner products with the chosen pivot columns form a nonzero word, and these words are distinct across $`v`$. In every bin $`g`$ containing a nonzero bit of this word, the polynomial

```math
P_{v,g}(Z)=\sum_{y:g(y)=g}(v^\mathsf T C_{\cdot y})Z^y
```

has a nonzero coefficient. Its degree is less than $`2^r`$. The field pairing makes the average sign over $`b_g`$ zero unless $`P_{v,g}(a_g)=0`$. It follows from independence across bins that the absolute Fourier bias of the $`v`$-parity of the syndrome is at most $`2^{j(r-\ell)}`$ when the word occupies $`j`$ nonempty bins. At most $`\binom bj2^{K_0j}`$ combinations have that support size.

For the nonadaptive result choose the smallest allowed $`\ell`$ at least $`K_0/2+r+\tfrac12\log b+\log(1/\xi)+3`$. The sum of squared biases of all nonzero syndrome parities is bounded by

```math
(1+2^{K_0+2r-2\ell})^b-1 \lt \xi^2 .
```

Parseval and Cauchy–Schwarz give total variation distance at most $`\xi/2`$ between the syndrome and the uniform $`d`$-bit word on this conditioning. Averaging and including the exceptional initial choices gives distance at most $`4\xi`$ for every fixed rank-$`d`$ system. It holds for lower-rank systems by extending and projecting. Here $`2b\ell=(1+o(1))d`$ because $`r,m=O(\log n)`$, so every table in the distribution has the first claimed size bound.

Fix any constant $`c\lt 1`$ and take $`d=\lfloor c s\log s\rfloor`$. Every sample is easy for large $`n`$. A uniformly random table is hard with probability $`1-o(1)`$ by the compact circuit count. For any fixed choices of the coins of a nonadaptive algorithm the two distributions induce answers within $`4\xi`$ in total variation. Averaging preserves the inequality. A decision procedure with a fixed positive worst-case acceptance gap would separate these two input distributions, a contradiction for sufficiently small fixed $`\xi`$. Let $`c`$ approach one.

For pointwise domination choose the smallest $`\ell`$ at least $`K_0+r+\log(b/\xi)+3`$. The sum of *absolute* biases is now at most $`(1+2^{K_0+r-\ell})^b-1\lt \xi`$. Fourier inversion implies that each good syndrome probability is at least $`(1-\xi)2^{-d}`$. The unconditional probability is at least $`(1-4\xi)2^{-d}`$, uniformly over all fixed flats of codimension $`d`$. Equivalently, the character bias is the probability over the independent $`a_g`$'s that the character annihilates the entire linear map on the $`b_g`$'s. A union bound over characters gives a surjective memory map with probability at least $`1-4\xi`$. Extension gives the same conclusion for smaller ranks. The memory at this point has $`(2+o(1))d`$ bits. In adaptive-parities.md only a vanishing fraction of the original dimension uses this construction, giving the optimal leading constant one for randomized adaptive parity queries.
