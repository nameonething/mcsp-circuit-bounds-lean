# All support slacks for subgroup-valued labels

Let each vertex $`v`$ of a degree-$`\Delta`$ graph have a public label $`L_v`$. In a binary vector space of rank $`r`$, the labels may be whole subspaces. Suppose some hidden subspace $`H`$ makes $`J=\{v:L_v\subseteq H\}`$ independent. A deterministic algorithm returns a verified independent set of size at least $`|J|`$ in $`2^{O(r/\rho^3)}\mathrm{poly}(n,2^r)`$ time, where $`\rho=1/(\Delta+1)`$. Complementation gives the desired cover. This holds for every such $`H`$ simultaneously, with no support deficit input. It includes the parent's original line-label theorem. The graph and the labels are the only inputs.

At state $`U`$, force $`I(U)=\{v:L_v\subseteq U\}`$. Prune if it is dependent. Remove $`I(U)`$ and its neighbors, leaving $`R`$. Record $`I(U)`$ together with a greedy maximal independent set of $`R`$. On a guided state $`U\subseteq H`$, all of $`J\setminus I(U)`$ remains in $`R`$. The greedy set has size at least $`\rho|R|`$. Unless this candidate already suffices, more than a $`\rho`$-fraction of $`R`$ belong to $`J`$.

For each residual $`v`$ choose any element of $`L_v\setminus U`$, and take its nonzero residue modulo $`U`$. A residual true vertex supplies a residue in $`H/U`$. Greedily remove a maximal linearly independent list from the multiset of residues, then repeat. Its span is the span of the whole remaining multiset. Successive spans are nested, so all removed bases of the same dimension $`d`$ have the same span $`F`$. Group them into one bag per $`d`$, preserving all occurrences. For its probability distribution $`\mu`$, every $`K\le F`$ obeys
```math
\mu(K)\le\frac{\dim K}{d}.
```
Each constituent basis has length $`d`$ and contains at most $`\dim K`$ members in $`K`$. The bags partition all residual occurrences. Thus some bag has $`\mu(F\cap(H/U))\gt \rho`$ whenever greedy completion is insufficient.

Choose one deterministic sample of $`O(d/\rho^2)`$ occurrences from each binary bag, with empirical distribution $`\nu`$ satisfying $`|\nu(K)-\mu(K)|\le\rho/4`$ simultaneously for all subspaces. Enumerate the spans of all its subsets, keeping only those of dimension at least $`\rho d/2`$. For a heavy bag, the span $`K`$ of the sample points in $`H/U`$ has the same empirical mass as $`F\cap(H/U)`$. Hence $`\mu(K)\gt \rho/2`$ and $`\dim K\gt \rho d/2`$. One child obtained by adjoining that span to $`U`$ therefore preserves guidance. No guessed sample membership needs verification.

At residual rank budget $`b`$, a bag of dimension $`d`$ has at most $`2^{c d/\rho^2}`$ children and each spends at least $`\rho d/2`$ dimensions. Substituting $`2^{C b/\rho^3}`$ into the tree recurrence leaves a geometric sum $`\sum_{d\ge1}2^{-(C/2-c)d/\rho^2}`$, strictly below one for a sufficiently large absolute $`C`$. The slack absorbs the root term. The preparation of every bag at a node costs polynomial work in the explicit ambient group size and the sample bound.

## Deterministic samples with rational arithmetic

In the binary case use the seed tests $`f_a(x)=a\cdot x\bmod2`$. If each test mean is approximated to $`\rho/8`$, each character mean $`\mathbb E(-1)^{f_a}`$ is approximated to $`\rho/4`$. The indicator of $`K`$ is the average of the characters vanishing additively on $`K`$: characters in the annihilator take value one throughout $`K`$, and cancel in pairs outside. This gives the claimed simultaneous subspace discrepancy.

Here is an explicit sampling bound for $`m\ge2`$ Boolean tests including their complements. Set $`\eta=\rho/8`$. For a test of true mean $`p`$, keep the positive rational weight $`(1+\eta)^s/(1+\eta p)^j`$ after $`j`$ sampled points with $`s`$ hits. Drawing the next point from $`\mu`$ preserves the expected weight of every test. Try each public point in the bag and choose one minimizing the sum of the next weights, keeping the sum at most its initial value $`m`$. At time $`j`$ every individual weight is at most $`m`$, so
```math
s/j-p\le \eta/2+(\log m)/(\eta j)
```
by $`\log(1+\eta)\ge\eta-\eta^2/2`$, $`\log(1+\eta p)\le\eta p`$, and $`s/j\le1`$. The complementary test controls the other direction. Thus $`j=O((1+\log m)/\rho^2)`$ suffices. Rational numbers here have polynomial bit length in $`j`$, the bag size and the denominator of $`\rho`$. One can stop as soon as all empirical errors pass the actual tests.

## Finite abelian groups, with no exponent restriction

The same conclusion holds for an arbitrary explicit finite abelian group $`G`$, with subgroup labels and an unknown subgroup $`H`$. Its running time is $`|G|^{O(1/\rho^3)}\mathrm{poly}(n)`$. Write $`M=|G|`$. At a guided state work in $`G/U`$. From each nonzero chosen residue $`x`$ of order $`m`$, select a prime divisor $`p\mid m`$ and keep $`y=(m/p)x`$, an element of order $`p`$. A true $`x`$ gives a $`y`$ in $`H/U`$. For each prime separately the new vectors lie in the elementary abelian group $`(G/U)[p]`$, a vector space over $`\mathbb F_p`$. The input subsets belonging to different primes are disjoint; some prime/dimension bag is heavy. Arithmetic, orders and coordinates on each generated elementary abelian span are obtainable in polynomial time from the group table.

In dimension $`d`$ over $`\mathbb F_p`$, a size $`O(d\log_2 p/\rho^2)`$ sample suffices. For each character indexed by $`a`$, its value at $`x`$ has phase $`j=a\cdot x\bmod p`$. For every integer threshold $`b`$ use the Boolean test $`\min(j,p-j)\le b`$, and its complement. There are at most $`2p^{d+1}`$ tests. Approximating all their means within $`\rho/8`$ approximates the mean real part of every character to $`\rho/4`$: the cosine decreases from $`1`$ towards $`-1`$ in the prescribed distance order, so summation by parts charges at most its total drop, bounded by two. The average of these real characters over the annihilator of a subspace is its indicator, by finite geometric summation. No trigonometric numbers enter the algorithm.

Each $`(p,d)`$-bag has at most $`p^{c d/\rho^2}`$ children and each spends at least $`(\rho d/2)\log_2p`$ bits of subgroup order. The new potential is $`\log_2[G:U]`$. For sufficiently large $`C`$ the recurrence now leaves
```math
\sum_{p\ {\rm prime}}\sum_{d\ge1}p^{-(C/2-c)d/\rho^2}\lt 1.
```
For instance bound the outer sum by all integers $`m\ge2`$, then sum the geometric series and compare the tail of $`\sum m^{-3}`$ with an integral. This charges the choice of prime as well as the choice of rank. Passing to a prime-order multiple can lose information about an individual label. Along a guided path it always gains index inside the hidden group; force a vertex only after its entire label enters $`U`$.

## A genuinely nonlinear encoder class

For a public encoder, let $`\pi_v`$ be the equivalence relation generated by the address pairs from toggling input $`v`$. The separate neighborhood note gives a polynomial paired-state computation for a polynomial-width branching program reading each variable once. Suppose a public transitive abelian permutation group preserves every $`\pi_v`$. Its faithful image on addresses is regular: an element fixing one point fixes its full orbit by commutativity. Identify the reachable addresses with the resulting group $`G`$. Its order equals the number of addresses, and one can enumerate the action from public generators.

Each $`\pi_v`$ now partitions $`G`$ into cosets of the subgroup $`L_v`$ given by the class of the identity. This follows by translating a related pair back to the identity and using equivalence to verify closure under differences. Let $`H`$ be the translation periods of the hidden decoder. Ignoring $`v`$ holds exactly when the decoder is constant on all $`\pi_v`$-blocks, equivalently when $`L_v\subseteq H`$. The all-slack theorem applies.

For example $`E(z,x)=z+h(x)`$ over a binary address group, with all address mask bits $`z`$ as independent input coordinates. For a payload coordinate $`v`$, the arbitrary mask makes $`\pi_v`$ the cosets of the span of the Boolean derivative values $`h(x)+h(x+e_v)`$. In the four-input example $`h(s,t)=(st,s(1-t))`$, the $`s`$-toggle relation has one four-element block. A single Boolean coordinate of an affine encoder, even after an injective address recoding, has toggle blocks of size at most two. The nonlinear class includes any such public $`h`$ with polynomial-time computable derivative spans.

## Normal subgroup labels in any explicit finite group

Let the ambient group $`G`$ now be arbitrary, and suppose every public $`L_v`$ is normal in $`G`$. The same all-slack bound $`|G|^{O(1/\rho^3)}\mathrm{poly}(n)`$ holds. The hidden subgroup can be arbitrary. Replace it in the proof by $`H^*=\langle L_v:v\in J\rangle`$: this subgroup is normal, lies in $`H`$, and contains precisely the same vertex labels as $`H`$.

Keep $`U`$ normal. From a residual label choose a minimal nonidentity normal subgroup $`B_v`$ of $`G/U`$ contained in the image of $`L_v`$. This is possible because that image is nontrivial and normal. Compute all normal closures of its individual nonidentity elements and take one of minimum order. Any proper nontrivial normal subgroup of the chosen closure would contain an element with an even smaller closure. The work is polynomial in the explicit group order. Every residual true vertex gives $`B_v\subseteq H^*/U`$.

For an abelian $`B_v`$, choose a prime $`p`$ dividing its order. Its elements killed by $`p`$ form a nontrivial characteristic subgroup, hence equal $`B_v`$ by minimality. Thus $`B_v`$ is elementary abelian. Distinct minimal normal subgroups commute: their commutator lies in their intersection, which is trivial. For each $`p`$, all abelian $`B_v`$ of exponent $`p`$ therefore generate an elementary abelian vector space. Keep any nonzero representative of each such $`B_v`$ in the $`p`$-bucket. In this bucket lift each retained sample span by adjoining its **normal closure** in $`G/U`$. This makes the new state normal and can only increase the charged index. The honest span lies in the normal group $`H^*/U`$, so its normal closure stays there.

For nonabelian $`B_v`$, the center is a proper characteristic subgroup, hence trivial. The distinct nonabelian minimal normal groups $`B_1,\ldots,B_s`$ generate a direct product: each $`B_i`$ commutes with the product of the others, and its intersection with that product lies in its center. Assign the unit vector $`e_i\in\mathbb F_2^s`$ to each vertex with $`B_v=B_i`$, in one extra binary bucket. Its hidden subspace is spanned by the units whose groups lie in $`H^*/U`$. All sample spans here are coordinate subspaces. Lift a retained span to the product of its indicated $`B_i`$'s. This is normal, its order is at least $`2^{\dim K}`$, and the honest product is contained in $`H^*/U`$. There are at most $`\log_2|G|`$ such units, so they are public vectors of polynomial description size.

The heavy-bag proof and the index-charge recurrence now apply to the elementary abelian prime buckets plus one extra binary bucket. The additional geometric series is absorbed by increasing the same absolute constant. Arbitrary subgroup labels without the normality hypothesis do not satisfy this argument. For example, the quaternion encoder in the neighborhood note satisfies it because both of its toggle subgroups are normal. Its bounded-degree conclusion therefore extends to all support deficits. The final reflection of the dihedral family has a nonnormal toggle subgroup, so that family uses the earlier bounded-slack conclusion.

## Finite replay

Run **python -B check_all_slack.py** next to **check_neighborhood.py**. On small graphs the checker compares one public answer against every eligible hidden subgroup, including subgroup-valued columns. It computes true support on the full nonlinear example, checks a star family where the root greedy result is too small, and constructs the binary Fourier sample using exact rational weights. Its rank-five test independently inspects every subspace for both mass discrepancy and honest rank gain.

Run **python -B check_group_slack.py** in the same directory for mixed-prime abelian groups and normal labels in nonabelian groups. This compares 112 public graph/labeling outputs with 633 eligible hidden subgroups on $`\mathbb Z_{12}`$, $`\mathbb Z_4\times\mathbb Z_6`$, $`Q_8`$ and $`A_5\times C_2`$, including a nonabelian minimal normal subgroup. The separate odd-character sampling control uses only rational threshold frequencies. It compresses 7,000 occurrences in $`\mathbb F_5^2`$ to 12 points and checks the discrepancy of all eight subspaces.
