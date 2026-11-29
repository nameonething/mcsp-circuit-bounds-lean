# Deterministic cover recovery through principal ideals

Let $`H`$ be any simple graph on $`N`$ vertices. A public encoder has the form
```math
E(X)=a_0\prod_{v\in X}a_v
```
in an explicit finite commutative monoid $`K`$ of order $`M`$. A hidden decoder makes $`F=d\circ E`$ zero on the empty input and one on each edge. Write $`S`$ for the essential coordinates, $`J=V\setminus S`$ and $`P=\{v:F(\{v\})=1\}`$. Then $`P\subseteq S`$, and each neighbor of an ignored vertex belongs to $`P`$. A public postprocessing map on the monoid value can be absorbed into the hidden decoder.

For $`a\in K`$, let $`I(a)=aK`$ be its principal ideal, and put
```math
H_a=\{x:I(x)=I(a)\},\qquad L_a=\{g:I(ag)=I(a)\}.
```
Define $`h`$ as the smallest size of $`B\subseteq J`$ such that, with $`a=E(B)`$, every $`a_j`$, $`j\in J\setminus B`$, lies in $`L_a`$. The choice $`B=J`$ always works. The algorithm does not receive $`B,J,S,d`$ or $`h`$.

**Theorem.** For every integer $`t\ge1`$, deterministic enumeration taking $`M^{t+O(1)}\mathrm{poly}(N,t)`$ time returns a verified cover of size at most
```math
|S|+h+4t\ln M+(2/3)^t|P|.
```
In particular, for polynomial $`M`$ the loss can be made at most $`\epsilon N`$ for every fixed $`\epsilon\gt 0`$ on any family with $`h=o(N)`$, uniformly in the vertex degrees. Choose $`t`$ to make $`(2/3)^t\lt \epsilon/2`$, and use exact graph search on the finite initial range if an all-length statement is wanted.

### Turning predicted negatives into a cover

Suppose a public test marks a subset $`C`$ and leaves the predicted negatives $`R=V\setminus C`$. There is a polynomial-time repair returning a cover of size at most
```math
|S|+|J\cap C|+|P\cap R|.
```
In the graph induced on $`R`$, the open neighborhood of $`J\cap R`$ consists entirely of vertices of $`P\cap R`$. Consequently the maximum over $`A\subseteq R`$ of the deficiency $`|A|-|N_{H[R]}(A)|`$ is at least $`|J\cap R|-|P\cap R|`$.

Compute a maximum matching in the bipartite graph with two copies of $`R`$, putting a left-to-right edge for each ordered adjacency in $`H[R]`$. Start at the unmatched left vertices and reach along alternating paths, taking unmatched edges to the right and matched edges to the left. Let $`A`$ be the reached left vertices. The reached right vertices are precisely their neighborhood. Each reached right vertex is matched, since an unmatched one would complete an augmenting path. Its partner lies in $`A`$. Thus the deficiency of $`A`$ equals the total number of unmatched left vertices. No other left set can exceed this value, since all its matched vertices have distinct partners in its right neighborhood. In $`H[R]`$ the set $`A\setminus N_{H[R]}(A)`$ is independent and its size is at least this maximum deficiency. Return its complement in $`V`$. The resulting cover satisfies the displayed bound because $`N-|J\cap R|=|S|+|J\cap C|`$.

### The translation group at an address

If $`g\in L_a`$, then $`agt=a`$ for some $`t\in K`$. Multiplication by $`g`$ on $`H_a`$ has inverse multiplication by $`t`$. Indeed $`xgt=x`$ whenever $`x=as`$ by commutativity, and the two inclusions of principal ideals keep $`xg,xt`$ in $`H_a`$. The action of the distinct resulting permutations on $`H_a`$ is abelian and transitive. Every $`x\in H_a`$ equals $`ag`$ for some $`g\in L_a`$. A transitive abelian permutation group acts freely, since a permutation fixing $`a`$ fixes each of its translates. Thus its order is $`|H_a|`$.

Identify this group $`G_a`$ with its orbit of $`a`$, using $`a`$ as identity. For each $`x\in H_a`$, store a lift $`u_x`$ satisfying $`a u_x=x`$. The group product at $`x,y`$ is $`x u_y`$. The construction uses the monoid table. It is the abelian translation action associated with Green's $`\mathcal H`$-class. For related use of these stabilizers, see Wang's treatment of irreducible sequences. [Wang, *Additively irreducible sequences in commutative semigroups*](https://arxiv.org/abs/1504.06818)

### Character tests

For each public address $`a`$ and each character $`\chi`$ of $`G_a`$, mark a vertex $`v`$ when $`a_v\notin L_a`$, or when $`a_v\in L_a`$ and $`\mathrm{Re}\chi(a a_v)\le1/2`$. Take the union of the marks for each $`t`$-tuple of characters at the same address. Apply the matching repair to its predicted negatives and retain the smallest verified cover. All tests are public.

For the promised witness $`a=E(B)`$, put independent fair bits on the residual ignored vertices $`J'=J\setminus B`$. The distribution $`\mu`$ of the resulting address lies in $`H_a`$, and in group coordinates it is the convolution of the fair two-point measures on the identity and the translation by $`a_j`$, $`j\in J'`$. For every $`p\in P`$ with $`a_p\in L_a`$, its support is disjoint from its translate by $`g_p=a a_p`$. The first addresses decode to zero, while the translated addresses decode to one. All inputs involved use each pinned ignored coordinate once.

For completeness, the finite abelian calculation gives a distribution on **one** public character test. Write $`g_j=a a_j`$ in the translation group, $`z_\chi=|\widehat\mu(\chi)|^2`$, $`Z=\sum_\chi z_\chi`$, and $`q_\chi=z_\chi/Z`$. Then
```math
z_\chi=\prod_{j\in J'}\frac{1+\mathrm{Re}\chi(g_j)}2,\qquad
{\mathbb E}_{q}\mathrm{Re}\chi(g_p)=0 .
```
The second identity follows from finite Fourier orthogonality applied to the disjoint translates. Values are between $`-1`$ and $`1`$, so $`\Pr_q[\mathrm{Re}\chi(g_p)\le1/2]\ge1/3`$. A positive vertex outside $`L_a`$ is always marked. For $`\chi`$ of positive weight, each marked $`j\in J'`$ contributes at least $`1/4`$ to $`-\ln z_\chi`$, by $`-\ln x\ge1-x`$. Averaging that logarithm gives $`H(q)-\ln Z\le\ln |H_a|`$, since the trivial character contributes one to $`Z`$.

The expected number of marked $`J'`$ coordinates in $`t`$ independent tests is therefore at most $`4t\ln |H_a|`$. All pinned false positives together cost at most $`h`$. Each positive $`p`$ is missed with probability at most $`(2/3)^t`$. The matching repair charges one per missed positive and one per marked ignored coordinate, so its expected cover size is at most the theorem's bound. Enumeration finds an equally small cover. This is the earlier abelian character argument applied after a new choice of principal ideal.

Characters can be enumerated in time polynomial in the explicit group order $`s=|H_a|`$. Represent $`\chi(x)`$ by its exponent modulo $`s`$. Adjoin generators one at a time to the current subgroup. For each partial character, enumerate the $`s`$ possible exponents for the new generator $`g`$ and retain those respecting $`g^k`$ in the old subgroup, where $`k`$ is its coset order. Extend over the $`k`$ cosets. Each stage has at most $`s`$ characters. The test on an exponent $`0\le b\lt s`$ is the integer comparison $`s\le 6b\le 5s`$.

## Structural bounds on the discarded coordinates

**Height.** Scan the ignored coordinates, starting at $`a_0`$, and keep a coordinate precisely when multiplying by its generator strictly shrinks the current principal ideal. A skipped generator stabilizes every subsequent state. Indeed $`xgu=x`$ implies $`(xy)gu=xy`$. This produces a valid $`B`$ of size bounded by the maximum number of strict principal-ideal inclusions in $`K`$.

**Breadth.** Equality of principal ideals is a congruence in a commutative monoid. If $`x=yu`$ and $`y=xv`$, these identities persist after multiplication by any element. Let $`Q`$ be the quotient by this congruence. It is aperiodic since the descending chain $`I(x^i)`$ stabilizes, and class multiplication by $`x`$ thereafter preserves that class. In $`Q`$, retain a shortest subword of the ignored generators having the same product as the full ignored word. Multiplication by $`a_0`$ preserves the class equality. Adding any sublist of the omitted letters gives an ideal between the equal endpoint ideals, hence every individual omission stabilizes the chosen address. Thus $`h\le\beta(Q)`$, the maximum length of a shortest product-preserving subword.

When $`Q`$ is idempotent, a shortest retained word of length $`b`$ has $`2^b`$ distinct subproducts. If two different subcollections have the same join, choose a retained letter present in just one. Joining all the other letters to both equal sides makes that letter redundant. Consequently $`h\le\log_2|Q|`$. This applies whenever $`K`$ is a finite commutative union of groups, also called a commutative Clifford monoid. Every element then generates the same ideal as its square. The groups at different idempotents may have different sizes and noninjective connecting maps.

More generally, if $`k`$ is the aperiodicity index of $`Q`$, a recent preprint of Lee and Santha proves $`\beta(Q)=O((k+1)(1+\log|Q|)\log(2+\log|Q|))`$, with $`\beta(Q)\le5\log_2|Q|`$ for $`k=2`$. Applied to the quotient, this gives deterministic $`\epsilon N`$ recovery whenever that bound is $`o(N)`$. The only result used from this preprint is its combinatorial breadth bound. [Lee–Santha, Theorems 23 and 25](https://arxiv.org/html/2609.39974v1#S5)

## Every polynomial-range product of cyclic monoids

Suppose $`K`$ is publicly given as a product of finite monogenic monoids, of total size $`M\le N^c`$ for a fixed $`c`$. This includes joint modular counts, saturating counts and presence flags, with arbitrary nonnegative weights encoded by the generators. There is a deterministic polynomial-time algorithm returning a cover of size at most $`|S|+\epsilon N`$ for every fixed $`\epsilon\gt 0`$, with no bound on the individual saturation thresholds.

A cyclic factor has states $`0,\ldots,m_i-1`$ indexed by powers of its generator, with preperiod $`k_i`$ and period $`p_i`$, where $`m_i=k_i+p_i`$. Sums beyond the preperiod are reduced modulo the period. Omit trivial factors. If $`k_i\gt \sqrt N`$, replace this factor in the public encoder by the cyclic **group** of order $`B_i=(N+1)(m_i-1)+1`$. Sum the integer exponents of the same input generators in that group. Including the offset, the largest possible sum is $`B_i-1`$, so there is no wrap. The original factor is recovered by its published power rule. The same hidden $`F`$ therefore factors through the lifted encoder.

At most $`2c`$ factors undergo this lift, since their sizes exceed $`\sqrt N`$. Every lifted size is at most $`(N+1)M`$, so the lifted product has polynomial size for fixed $`c`$. All remaining factors have height at most $`k_i\le\sqrt N`$. The height of their product is at most the sum of the heights, because each strict decrease changes at least one component. The newly added group factors contribute height zero. There are at most $`\log_2 M`$ nontrivial original factors. The theorem therefore applies to the lifted monoid with $`h\le\sqrt N\log_2 M=o(N)`$. This proof is elementary and independent of the preprint's general breadth estimate.

On the monograph's double-subdivided cubic graphs these deterministic classes have the same infimum additive wide-gate coefficient as a one-bit cover writer. In one direction recover a cover with arbitrarily small extra linear loss and take its OR. In the other, the existing one-bit extraction gives a cover from any one-bit fitting writer at its promised allowance, and the OR of that cover itself uses the two-element idempotent cyclic monoid. The general evaluator model need not provide any multiplication law.

## Finite replay

Run **python -B check_monoids.py**. The checker derives each translation group and its complete character table from the monoid operation. It verifies the hidden ignored-coordinate condition, disjoint translates, coverage of every positive by the test distribution, the entropy bound on false detections and the degree-free matching repair. It uses exact arithmetic for the algebra, support and character-threshold comparisons, and floating-point Fourier weights for the finite probability checks. It covers 4,864 fitting decoder/generator instances for a six-element Clifford monoid with unequal component groups, 348 for a monogenic monoid of preperiod two and period two, and 3,107 for a mixed sixteen-element product. A further 81,600 subset evaluations check the cyclic lift, including nonidentity offsets. It independently compares the matching deficiency with exhaustive optimization for all 1,024 labelled graphs on five vertices and all 32 predicted-negative subsets, and checks a star with 128 leaves.
