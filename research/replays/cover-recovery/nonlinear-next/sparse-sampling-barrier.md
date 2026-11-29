# What the leave-one-out bound alone can derandomize

The randomized nonlinear recovery argument samples $`m=\Theta(\log M)`$ training coordinates at fixed error and degree. Its local orientation proof bounds the number of mistaken held-out coordinates on every $`(m+1)`$-set by $`d=O(\log M)`$. A natural derandomization would list polynomially many training sets in advance and use this local error bound to prove one of them has small error on all $`N`$ coordinates. The counting result below rules out that inference. It even allows the sparse family to be chosen by any method before the error table is specified.

Fix $`1\le m\lt N`$, $`d\ge1`$, and a nonempty family $`\mathcal H`$ of $`K`$ distinct $`m`$-subsets of $`[N]`$. An error table assigns to every $`(m+1)`$-set $`B`$ at most $`d`$ marked elements of $`B`$. A training set $`T`$ predicts $`v\notin T`$ incorrectly if $`v`$ is marked in $`T\cup\{v\}`$.

**Theorem.** A single error table can force every $`T\in\mathcal H`$ to make at least
```math
L=\max\!\left\{0,\left\lfloor (N-m)
\left(1-\frac{\ln K+\ln(m!)}{d\ln(N-m+1)}\right)\right\rfloor\right\}
```
mistakes. The construction is a finite integral flow. In particular, with $`m,d=\Theta(\log N)`$ and $`K=N^{O(1)}`$, each training set can be wrong on a $`1-O(\log\log N/\log N)`$ fraction of its untrained coordinates. Obtaining any fixed error fraction below one from this local guarantee alone requires $`\ln K=\Omega((\log N)^2)`$ in that regime.

### Entropy bound for one-coordinate swaps

Take any nonempty $`\mathcal A\subseteq\mathcal H`$. Choose $`T`$ uniformly from $`\mathcal A`$, then uniformly order its points as $`X_1,\ldots,X_m`$. Given all coordinates except $`i`$, the remaining $`X_i`$ is uniform on $`c_i`$ possible completions, with $`1\le c_i\le N-m+1`$. All orders of all sets in the family have the same probability. For $`v`$ uniform outside $`T`$, a swap replacing $`X_i`$ by $`v`$ stays in $`\mathcal A`$ with conditional probability $`(c_i-1)/(N-m)`$. Concavity of the logarithm gives
```math
\frac{c_i-1}{N-m}\le\frac{\ln c_i}{\ln(N-m+1)}.
```
The chain rule and monotonicity of conditional entropy imply
```math
\sum_i{\mathbb E}\ln c_i=\sum_i H(X_i\mid X_{-i})
\le H(X_1,\ldots,X_m)=\ln|\mathcal A|+\ln(m!).
```

For $`B=T\cup\{v\}`$, let $`k_B(\mathcal A)`$ count its $`m`$-faces lying in $`\mathcal A`$. The expected number of internal swaps for this choice of $`T,v`$ is $`\mathbb E[k_B(\mathcal A)-1]`$, bounded above by
```math
b(\mathcal A)=(\ln|\mathcal A|+\ln(m!))/\ln(N-m+1).
```
In this expectation the probability of a given $`B`$ is proportional to $`k_B(\mathcal A)`$. This weighting is needed to pass to the flow bound.

### One table harms the whole family

The number of incidences between $`\mathcal A`$ and its upper neighbors is $`T_0=|\mathcal A|(N-m)`$. Block $`B`$ can accept $`\min(d,k_B(\mathcal A))`$ incidences. The fraction lost to the capacity cap is at most the probability of $`k_B(\mathcal A)\gt d`$, hence at most $`b(\mathcal A)/d`$ by the swap bound and Markov's inequality. Therefore
```math
\sum_B\min(d,k_B(\mathcal A))
\ge T_0(1-b(\mathcal A)/d)\ge L|\mathcal A|
```
when the displayed floor defining $`L`$ is positive. For $`L=0`$ the conclusion holds directly.

Create a source edge of capacity $`L`$ to each training set, a unit edge from $`T`$ to every $`B\supset T`$ of size $`m+1`$, and a sink edge of capacity $`d`$ from each $`B`$. For a fixed set $`\mathcal A`$ of left vertices on the source side the cheapest cut has capacity $`L(K-|\mathcal A|)+\sum_B\min(d,k_B(\mathcal A))`$. The inequality just proved gives flow $`LK`$. An integral flow marks $`B\setminus T`$ for each used incidence. Each training set receives its promised number of mistakes and every block respects the local limit. The proof also supplies the exact optimal common demand as the floor of the minimum normalized capacitated-neighborhood size over nonempty subfamilies.

### Scope and replay

The error table is adversarial. It need not arise from an address encoder, a particular public orientation, or truthful partial labels. The theorem identifies the extra property that a sparse-sampling proof would have to exploit. An evaluator-dependent argument can use consistency of an address across overlapping subcubes, the structure of the candidate labels, or the graph. The deterministic polynomial-time recovery question for arbitrary nonlinear encoders remains open.

Run **python -B check_sampler_barrier.py**. It exhausts all 1,023 nonempty families of two-element training sets on five coordinates, checks the swap inequality, computes the exact Hall bound on every subfamily and verifies maximality by two integral flow tests. A second example uses every set at one swap from a common center as well as the center. Among 426 training sets of size five on 90 coordinates, one flow marks 81 of the 85 untrained coordinates for each set while using at most four marks per six-element block. The analytic theorem guarantees 33 marks per training set in this finite example.
