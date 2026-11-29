# A polylogarithmic additive loss for abelian encoders of bounded exponent

This continuation uses the exact search for a subgroup-defined independent set proved in nonbinary-signed-spans.md. Assume the public encoder sums Boolean input columns in an explicitly represented finite abelian group $`G`$ of order $`M`$ and exponent $`e`$, with an arbitrary hidden decoder fitting the edge examples of a graph of maximum degree $`\Delta`$. Let $`S`$ be its essential support and $`J`$ its ignored input coordinates. For a positive integer $`m`$, write $`c(m)`$ for its number of prime factors with multiplicity, including $`c(1)=0`$.

**Theorem.** Suppose $`M\ge2`$ and put $`k=\lfloor 2e\ln(\log_2 M)\rfloor+1`$. On every such input a deterministic algorithm returns a verified cover of size at most
```math
|S|+\left\lfloor\frac{k\,c(M)-1}{2}\right\rfloor
```
in time $`M^{O((\Delta+1)^3)}\mathrm{poly}(N,M)`$. For fixed degree and exponent and $`M\le N^{O(1)}`$, the additive loss is $`O(\log N\log\log N)`$. The theorem permits arbitrary input multiplicities. A trivial group can fit only an edgeless graph.

### Aperiodic subset sums

Let $`A`$ be a finite multiset without zero in a nontrivial finite abelian group $`Q`$, and let $`\Sigma(A)`$ consist of its Boolean subset sums, including zero. Suppose its translation stabilizer is trivial. When $`k\gt 2\exp(Q)\ln(\log_2|Q|)`$, we claim
```math
|A|\lt k\,c(|Q|).
```
Here and below $`k`$ is an integer. Suppose the reverse inequality holds. Choose a subgroup $`F\le Q`$ maximizing
```math
|A\cap F|-k\,c(|F|).
```
A nontrivial maximizer exists. The trivial subgroup gives zero, while $`Q`$ gives a nonnegative value. Put $`D=A\cap F`$, treating repeated entries as distinct positions. For every subgroup $`Y\le F`$, maximality gives
```math
|D\setminus Y|\ge k\,c([F:Y]).
```

For every prime $`\ell`$ dividing $`|F|`$, project $`F`$ to the vector space $`F/\ell F`$. Let $`r_\ell`$ denote its dimension, and $`r_\ell(X)`$ the dimension spanned by the projected positions of $`X\subseteq D`$. Intersect the inverse images of all their projected spans, calling the resulting subgroup $`Y`$. The map $`F\to\prod_{\ell\mid |F|} F/\ell F`$ is onto by the Sylow decomposition. Therefore
```math
[F:Y]=\prod_{\ell\mid |F|}\ell^{r_\ell-r_\ell(X)},\qquad
|D\setminus X|\ge k\sum_{\ell\mid|F|}(r_\ell-r_\ell(X)).
```

Take $`k`$ copies of every prime's linear matroid on the position set $`D`$. The rank formula for the matroid union is the minimum over $`X\subseteq D`$ of $`|D\setminus X|+k\sum_\ell r_\ell(X)`$. The displayed inequality bounds this below by $`k\sum_\ell r_\ell`$, the largest possible value. Consequently there are disjoint bases $`B_{i,\ell}`$ spanning $`F/\ell F`$, one for each $`1\le i\le k`$ and prime $`\ell`$. [Edmonds and Fulkerson, *Transversals and Matroid Partition*](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf)

For each $`i`$, the union of $`B_{i,\ell}`$ over primes generates $`F`$. Indeed any proper subgroup of a finite abelian group lies in a maximal subgroup of prime index, and a subgroup with full projection onto every $`F/\ell F`$ lies in none. The $`k`$ resulting generating families use disjoint positions. Repeated values within one family may be discarded before invoking the additive-basis theorem. Lev, Muzychuk and Pinchasi prove that $`k`$ generating sets of $`F`$ have all of $`F`$ among their Boolean subset sums when $`k\gt 2\exp(F)\ln(\log_2 |F|)`$. Our choice of $`k`$ satisfies this inequality. The union of the chosen positions lies in $`F`$, so its subset sums are exactly $`F`$. Adding all other positions leaves a sumset invariant under $`F`$, contradicting the trivial stabilizer. This proves the aperiodic bound. [Lev, Muzychuk and Pinchasi, *Additive Bases in Abelian Groups*](https://arxiv.org/abs/0812.2613)

### Application to incidence encoders

Let $`D_J=\Sigma(J)-\Sigma(J)`$, using the physical ignored labels with multiplicity, and let $`H=\{h\in G:D_J+h=D_J\}`$. Then $`H\subseteq D_J`$ since $`0\in D_J`$. Every vertex with label in $`D_J`$ is ignored. In fact, if a purportedly essential vertex $`v`$ had label $`g_v\in D_J`$, then $`g_v`$ would equal a difference of two ignored-only address sums. For every set of other essential inputs, these two ignored subsets would equalize the addresses before and after toggling $`v`$, forcing the outputs to agree. Hence the vertices labelled in $`H`$ are independent.

Let $`Q=G/H`$. If every ignored label lies in $`H`$, the independent target has size $`|J|`$. Otherwise $`Q`$ is nontrivial. Consider the multiset in $`Q`$ containing both $`\bar g_v`$ and $`-\bar g_v`$ for each nonzero projected ignored label. If $`\sigma`$ counts those ignored positions, this multiset has $`2\sigma`$ entries. Its subset-sum set is precisely the image of $`D_J`$, since each coefficient $`0,1,-1`$ can be chosen independently. This image has trivial stabilizer by the definition of $`H`$. The aperiodic bound gives
```math
2\sigma\lt k\,c(|Q|)\le k\,c(M).
```
Thus the labels in $`H`$ form an independent set of at least $`|J|-\lfloor(kc(M)-1)/2\rfloor`$ vertices. Running the deterministic subgroup search gives an independent set at least this large without computing $`J`$ or $`H`$. Its complement is the asserted cover.

The proof gives the sharper loss with $`k`$ and composition length evaluated on the quotient $`Q`$, even though the evaluator need not identify that quotient. Groups of exponent two or three already have the exact result in the preceding note.

### Finite check

Run **python -B check_aperiodic_stabilizer.py** beside check_signed_spans.py. It enumerated 8,079 signed multiset tests including 1,479 proper nontrivial stabilizers and 265 with positive exceptional count. It checked the ordinary aperiodic inequality on 889 sequences and independently constructed disjoint projected bases for 1,129 instances of the packing argument, including 301 involving two primes. The run is recorded in aperiodic-stabilizer-verification.md.
