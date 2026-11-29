# Exact bounded-degree cover recovery for ternary additions on Boolean inputs

Let $`G`$ be an explicitly tabulated finite abelian group, written additively, with $`M=|G|`$. The $`N`$ inputs are Boolean, and their public encoder is $`e(X)=a_0+\sum_{v\in X}g_v`$. A hidden decoder gives a function $`F`$ that is zero at the origin and one on the pairs of a graph of maximum degree $`\Delta`$. Thus its ignored variables $`J`$ form an independent set. Its essential support is $`S=V\setminus J`$. The target is a verified cover of size at most $`|S|`$.

**Theorem.** The exact deterministic bounded-degree XOR recovery algorithm extends to every elementary ternary group $`G=\mathbb F_3^r`$ on Boolean inputs. More generally, in any finite abelian group, count the physical appearances $`b_g`$ of either $`g`$ or $`-g`$, counting each coordinate once. It suffices that $`2b_g+1\ge\mathrm{ord}(g)`$ for each nonzero label that occurs. The running time is $`M^{O((\Delta+1)^3)}\mathrm{poly}(N,M)`$. In particular the result includes mixtures of labels of orders two and three, and has no condition on the gap between $`|S|`$ and the minimum cover size.

### From Boolean inputs to a subgroup

For the multiset of ignored columns let $`\Sigma_J=\{\sum_{v\in X}g_v:X\subseteq J\}`$ and let $`H=\langle g_v:v\in J\rangle`$. The sufficient promise needed below is
```math
\Sigma_J-\Sigma_J=H.
```
For any $`A,B\subseteq S`$ with address sums equal modulo $`H`$, choose $`X,Y\subseteq J`$ so that $`e(A\cup X)=e(B\cup Y)`$. Ignorance then gives $`F(A)=F(B)`$. Adding the ignored part of an arbitrary input changes neither the output nor its address coset. Consequently $`F`$ is constant on the intersection of each coset with the reachable addresses. In particular a physical label in $`H`$ is ignored, since toggling it preserves that coset. Conversely all ignored labels lie in $`H`$ by definition. The vertices labelled in $`H`$ are therefore an independent set of size $`|J|`$.

For $`G=\mathbb F_3^r`$, every field coefficient is $`0`$, $`1`$ or $`-1`$, establishing the equality for every list of ignored columns. For the general multiplicity criterion, coordinates with equal labels have the same essential status by symmetry. If two labels are $`g,-g`$, the map $`(x_i,x_j)\mapsto(1-x_j,1-x_i)`$ fixes their address contribution, so they also have the same essential status. A wholly ignored inverse pair with $`b`$ physical appearances contributes every multiple $`kg`$, $`-b\le k\le b`$, to the difference of its subset sums. The stated count gives every element of its cyclic subgroup. Different inverse classes use disjoint coordinates, so their contributions can be chosen independently. This proves the signed-sum promise.

If $`a`$ public inverse classes fail the multiplicity test, an additional $`2^a`$ factor suffices. Guess the essential status of each such class. Discard branches whose proposed ignored vertices contain an edge. Include the proposed ignored vertices in the independent set, delete them and their neighbors, and exclude the proposed essential vertices. On the honest branch, let $`J_0`$ consist of all original ignored coordinates in the classes that pass the test. Their signed sums fill $`H_0=\langle g_v:v\in J_0\rangle`$. An original input with physical label in $`H_0`$ is ignored: compare active-only supports differing at that coordinate and use a signed difference of $`J_0`$ to equalize their addresses. Every residual original ignored vertex belongs to $`J_0`$, and no ignored vertex was deleted as a neighbor on the honest branch. The remaining independent target is therefore the set of residual labels in $`H_0`$. This extension stays polynomial for $`a=O(\log N)`$.

An order-four example distinguishes the signed-sum claim from ordinary subgroup generation. In $`\mathbb Z/4`$, take one label 1 and one label 2. Let the decoder be zero on 0 and 1 and one on 2 and 3. The coordinate labelled 1 is ignored, the one labelled 2 is essential, and their edge is positive. The ignored label generates the whole group, whereas its two subset sums have differences $`0,1,3`$.

### Recovering an independent subgroup

The following algorithm needs only an unknown subgroup $`H\le G`$ whose set of physical labels forms an independent set $`I`$. It returns an independent set of size at least $`|I|`$, without knowing $`I,H`$, or the target size. The signed-sum lemma supplies such an $`I`$ for the application.

At any node the algorithm has proposed a subgroup $`U`$. Work in $`G/U`$ on the unprocessed induced graph. Collect all remaining vertices of zero label. If they are dependent in the graph, discard the branch. Otherwise add them to the independent set and delete them and their neighbors. On a branch with $`U\le H`$, all these vertices belong to $`I`$, and none of their neighbors do. Compute and save the solution given by also taking a greedy maximal independent set of the residual graph. Its size there is at least $`n/(\Delta+1)`$, where $`n`$ is the residual vertex count. If this incumbent is too small on an honest path, the fraction of residual physical labels in $`H/U`$ exceeds $`p=1/(\Delta+1)`$. It suffices to generate nontrivial subgroups of $`G/U`$ so that one lies inside any such heavy $`H/U`$.

For every nonzero residual label $`x`$, choose a prime $`\ell`$ dividing its order $`a`$ and replace it by the nonzero order-$`\ell`$ element $`(a/\ell)x`$. Whenever $`x\in H/U`$, the replacement also belongs to $`H/U`$. Group by $`\ell`$; the replacements in each group belong to the elementary vector space $`(G/U)[\ell]`$ over $`\mathbb F_\ell`$. Some group still has heavy fraction at least $`p`$.

In each prime group, repeatedly remove a basis of the span of the remaining multiset. The spans are nested. All bases of any fixed size $`d`$ therefore span the same $`d`$-space $`V_d`$. Combine them into a bag with uniform measure $`\mu_d`$. For any subspace $`W`$, each basis has at most $`\dim(W\cap V_d)`$ members in $`W`$, so $`\mu_d(W)\le\dim(W\cap V_d)/d`$. For some prime and some size the heavy subgroup has bag measure at least $`p`$.

Set $`\delta=p/4`$. A deterministic sample of at most
```math
m=\left\lceil 2(d\ln\ell+2)/\delta^2\right\rceil
```
draws from a bag approximates every subspace's measure to $`\delta`$. To see this, first approximate the mass of the zero set of every linear form within $`\delta/2`$. For independent bag draws the expected number of failures is bounded by $`2\ell^d\exp(-m\delta^2/2)\lt 1`$. Fix each draw by minimizing the conditional expected number. For each form its remaining zero count is binomial with rational parameter equal to its zero frequency in the bag. The two failure tails can be evaluated exactly with $`O(m\log N)`$-bit probability numerators and denominators; testing every label and every form is polynomial in $`N,M`$ for fixed $`\Delta`$. For an integer-only choice of length one may replace $`\ln\ell`$ by $`\lceil\log_2\ell\rceil`$. Finally, average zero-set indicators over all forms annihilating a subspace $`W`$. The average is 1 on $`W`$ and $`1/\ell`$ off $`W`$, so the subspace-mass error is at most $`\ell\delta/[2(\ell-1)]\le\delta`$.

Branch on the spans of sample subsets of rank at least $`pd/2`$. In a heavy bag, the span $`W`$ of the sample members inside the hidden subgroup lies inside that subgroup. Its sample mass is the full empirical heavy mass. Hence $`\mu_d(W)\ge p-2\delta=p/2`$, certifying rank at least $`pd/2`$. Each branch adds its span to $`U`$ by inverse image under the quotient.

For constants valid with the integer sample length, $`m\le129d\log_2(\ell)/p^2`$ for all $`d\ge1,\ell\ge2`$. Thus each $`(\ell,d)`$ contributes at most $`\ell^{129d/p^2}`$ children. Charge child $`W`$ weight $`|W|^{-272/p^3}`$. The total weight over all primes and dimensions is bounded by
```math
\sum_{\ell\ge2}\sum_{d\ge1}\ell^{-7d}
\le (1-2^{-7})^{-1}\left(2^{-7}+\int_2^\infty x^{-7}\,dx\right)\lt \tfrac12,
```
where the outer sum on the right includes all integers. The budget $`2|G/U|^{272/p^3}`$ pays for the whole tree by induction. The bag construction, exact frequency calculation, subset enumeration and graph operations have polynomial cost at each node, with exponent depending on $`\Delta`$. Brute-force vector-space coordinates in an explicit prime-torsion subgroup and explicit quotient tables suffice. The independent set from a successful path yields the promised cover by complementation.

### Finite check

Run **python -B check_signed_spans.py**. The checker verifies the difference set and actual decoded cosets on all 186,624 normalized three-input instances over the ternary plane and on 18,192 qualifying cyclic and mixed-group instances. It separately verifies the exceptional-class argument on 21,888 cases and the prime-torsion and heavy-bag implications in 1,504 quotient tests. An exact-integer run fixes 192 successive draws for a nonuniform bag on the ternary plane, verifies the conditional-expectation identity at each choice, and compares every final subspace frequency with its true mass. The largest error is $`1/8`$ against a prescribed tolerance of $`1/4`$. The order-four counterexample is also checked. The recorded run is in signed-span-verification.md.
