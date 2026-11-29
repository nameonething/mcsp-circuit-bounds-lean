# Exact recovery by branching on closed neighborhoods

Let $`H=(V,E_H)`$ be a simple graph on $`N`$ vertices with maximum degree $`\Delta`$, and let $`e:2^V\to\mathcal A`$ be a public address evaluator with image size $`M`$. A hidden decoder gives $`F=d\circ e`$ such that $`F(\varnothing)=0`$ and $`F(\{u,v\})=1`$ on every edge. Write $`S`$ for the essential variables of $`F`$, $`J=V\setminus S`$, and $`P=\{v:F(\{v\})=1\}`$. Then $`J`$ is independent, $`P\subseteq S`$, and every neighbor of a vertex in $`J`$ belongs to $`P`$.

For $`T\subseteq V`$, write $`Q_T`$ for the vertices $`v\notin T`$ for which the following two sets of addresses are disjoint:
```math
e(2^T),\qquad \{e(X\cup\{v\}):X\subseteq T\}.
```
When $`T\subseteq J`$, the first set always decodes to zero and the second always decodes to one for $`v\in P`$. Thus $`P\subseteq Q_T`$. Let $`L_J`$ be the maximum length of a sequence $`w_1,\ldots,w_\ell\in J`$ with $`w_i\in Q_{\{w_1,\ldots,w_{i-1}\}}`$ at every step. Put $`k_J=\alpha(H)-|J|=|S|-\tau(H)`$, where $`\alpha`$ is the independence number and $`\tau`$ the minimum cover size.

**Theorem.** Given public upper bounds $`L\ge L_J`$ and $`k\ge k_J`$, a deterministic algorithm returns a verified cover of size at most $`|S|`$ in time
```math
(\Delta+2)^{L+k}\,2^{O(L)}\,\mathrm{poly}(N)
```
times the cost of evaluating $`e`$. When $`|S|=\tau(H)`$, one may set $`k=0`$.

**Algorithm.** At a node keep a training set $`T`$, a committed vertex set $`A`$, and the number of commitment steps. Initially all are empty or zero. Compute $`Q_T`$. Save as a candidate the cover obtained from $`Q_T\cup A`$ by adding both ends of each uncovered edge. If there is a vertex $`v\notin A`$ with closed neighborhood $`N[v]\subseteq Q_T`$, choose the least one in a fixed public order. In one child for each $`w\in N[v]`$, add $`w`$ to $`T`$. In one further child commit the whole of $`N[v]`$ to $`A`$ and increase the commitment count. Omit additions that would exceed either $`|T|\le L`$ or the commitment cap $`k`$. Return the smallest saved cover.

**Proof.** Follow a path for which $`T\subseteq J`$ and $`A\subseteq S`$. Whenever $`N[v]`$ meets $`J`$, pick such a $`w`$. Disjointness gives $`w\in Q_T`$, so it is new and the trained sequence has length at most $`L_J`$. In the other case commit $`N[v]\subseteq S`$. Each such pivot $`v`$ has no neighbor in $`J`$. All commitment pivots are mutually nonadjacent because their closed neighborhoods are committed and future pivots lie outside $`A`$. Their union with $`J`$ is independent, bounding their total number by $`k_J`$. These two arguments also apply to the prospective next step, so a cap can never prune every honest continuation.

At a terminal honest node, a hypothetical $`j\in J\cap Q_T`$ lies outside $`A`$ and all its neighbors belong to $`P\subseteq Q_T`$. It would be an eligible pivot. Hence $`Q_T\cup A\subseteq S`$. An uncovered edge cannot meet $`J`$, because the opposite endpoint would lie in $`P\subseteq Q_T`$. Repair therefore stays within $`S`$. Each addition branch increases the size of $`T`$ by one, and each remaining branch consumes one commitment. The tree has branching factor at most $`\Delta+2`$, depth at most $`L+k`$, and each $`Q_T`$ costs $`O(N2^{|T|})`$ evaluations plus polynomial address-set operations. This proves the bound, also when either cap is zero.

**A sufficient condition for logarithmic depth.** Suppose that for every $`T\subseteq J`$ and every $`w\in J\cap Q_T`$, the translated face has at least $`\gamma |e(2^T)|`$ addresses, for some fixed $`\gamma\gt 0`$. Disjointness multiplies the current address count by at least $`1+\gamma`$ whenever an ignored vertex is added. Consequently
```math
L_J\le\left\lfloor\frac{\log M}{\log(1+\gamma)}\right\rfloor.
```
For polynomial $`M`$, bounded $`\Delta`$, and $`k_J=O(\log N)`$ with a supplied upper bound, this yields deterministic polynomial-time recovery at the exact promised size. The promise concerns the hidden ignored face. It need only hold on the training sequences reached by an honest path in the specified pivot order if that weaker property is the one certified.

**A linear-depth example.** On the matching $`p_ij_i`$, $`1\le i\le r`$, let the decoded function be the OR of all $`p_i`$. The evaluator outputs a distinguished positive address whenever a $`p_i`$ is present. Otherwise it outputs the largest index of a selected $`j_i`$, with zero for the empty input. This is a polynomial-time evaluator with $`r+2`$ addresses, and $`|S|=\tau(H)=r`$. Along $`j_1,\ldots,j_r`$, the old address set before step $`i`$ is $`\{0,\ldots,i-1\}`$, and the new face is $`\{i\}`$. Hence $`L_J=r`$ and the increasing pair order permits exactly this long honest path. The largest ignored subcube on which $`e`$ is injective has dimension one. This example limits the depth calculation based only on image size or simultaneous injectivity; the matching itself has an easily computed optimum.

**Finite replay.** Run the companion Python script check_neighborhood.py from this directory or its parent. It imports check_one_sided.py from the same directory. It checks the public capped search, an independently traced honest path, exact independence deficits and the half-balance implication on all normalized ternary encoders and decoders on three inputs for which at least one pair decodes to one. It also verifies the 128-step matching example directly from its face images.
