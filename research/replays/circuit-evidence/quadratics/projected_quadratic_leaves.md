# Affine projections of quadratic gate-elimination leaves

Let $`H_n:\mathbb F_2^n\to\{0,1\}`$ be Li's explicit one-bit sumset extractor at a fixed error $`0\lt \epsilon\lt 1/2`$. Take $`k=\lceil c_\epsilon\log_2 n\rceil`$, $`M=2^k`$, and $`\gamma=1/2-\epsilon`$. If two independent distributions on $`\mathbb F_2^n`$ have min-entropy at least $`k`$, either color of their sum has probability at least $`\gamma`$. Translations can always be absorbed in one summand. The same bit below evaluates in polynomial time without knowing the input equations, projection, transition probabilities or representation. [Li, Theorem 1.7](https://arxiv.org/html/2303.06802v2#S1.SS1)

## 1. Counting distinct images even when fibers are arbitrary

Consider a finite acyclic layered directed graph with one source and sink. Each edge has a label in $`\mathbb F_2^n`$. Write $`V`$ for the set of distinct sums of the labels of all accepting paths from source to sink. Trim edges lying on no accepting path, and let $`E\ge1`$ be the remaining number of edges. Parallel edges are allowed. This representation permits both many paths with the same label sum and arbitrary linear relations between the contributions of different layers.

Let $`b`$ be the smaller color count of $`H_n`$ on $`V`$, and suppose $`M\ge2`$. Then

```math
|V|\le E(M-1)\max\{M-1,\lfloor b/\gamma\rfloor\}. \tag{1}
```

Thus every projected support of size $`\gt E(M-1)^2`$ is dispersed, and both colors occur at least $`\gamma|V|/[E(M-1)]`$ times there.

**Proof.** At a vertex $`v`$, let $`A_v`$ and $`B_v`$ denote the distinct prefix and suffix sums, respectively. Every element of $`A_v+B_v`$ belongs to $`V`$. If both sets have size at least $`M`$, apply Li to independent uniform samples from them. The largest atom of their sum is at most $`1/\max(|A_v|,|B_v|)`$, since each sum has at most $`\min(|A_v|,|B_v|)`$ representations. Each color therefore has at least $`\gamma\max(|A_v|,|B_v|)`$ distinct representatives in $`V`$.

Set $`T=\max\{M,\lfloor b/\gamma\rfloor+1\}`$. Every vertex with $`|B_v|\ge T`$ has $`|A_v|\lt M`$. The suffix sizes are nonincreasing on each accepting path, because an edge from $`v`$ to $`w`$ embeds a translate of $`B_w`$ into $`B_v`$. If $`|V|\ge T`$, select the first edge that leaves a vertex of suffix size at least $`T`$ for one of size below $`T`$. Each selected edge, over all possible paths, contributes at most $`(M-1)(T-1)`$ distinct sums. Summing over the $`E`$ edges proves (1). If $`|V|\lt T`$, the same inequality follows from $`E(M-1)\ge1`$. $`\square`$

## 2. Constant relative balance for projected probability laws

Give the same graph arbitrary Markov transition probabilities on its outgoing edges, with a path terminating at the sink with probability one. The sum $`X`$ of the random path labels can have unequal atom probabilities. Let $`p=\max_z\Pr[X=z]`$. Set $`D=\sum_i\max_{v\text{ in layer }i}\deg^+(v)`$, counting only positive-probability edges. Take $`E`$ over the reachable positive-probability graph. If

```math
p\le \frac1{64 E D M^2}, \tag{2}
```

then each color has probability at least $`3\gamma/4`$. More precisely, in this range it has probability at least

```math
\gamma\bigl(1-2M\sqrt{EDp}\bigr). \tag{3}
```

In particular $`\epsilon=1/10`$ gives at least $`30\%`$ of the mass for each color. Under (2) each color also has at least $`3\gamma/(4p)`$ **distinct** output values, by the definition of $`p`$.

**Proof.** For each vertex $`v`$, define $`m(v)`$ as the peak probability of the projected suffix sum, conditional on starting at $`v`$. Thus $`m(\mathrm{source})=p`$, $`m(\mathrm{sink})=1`$, and

```math
m(v)\ \ge\ P(e\mid v)\,m(w)
```

for each edge $`e:v\to w`$, since a translated suffix of $`w`$ occurs in the suffix distribution at $`v`$ with that mixing weight. Individual peaks need not be monotone along a path.

Choose $`t=\sqrt{Ep/D}`$, so $`p\lt t\lt 1`$ under (2). Stop at the first edge $`e:v\to w`$ with $`m(w)\ge t`$. Its parent has $`m(v)\lt t`$. The stopping event depends only on the path through this edge. Conditional on the stopping edge, the prefix sum including the edge and the suffix sum from $`w`$ are independent. Write $`a_e`$ for the conditional prefix peak, and $`P_e`$ for the probability of this stopping event. The sum of the most probable prefix and most probable suffix gives

```math
p\ \ge\ P_e\,a_e m(w).
```

Consequently events with $`a_e\gt 1/M`$ have total mass at most $`EMp/t`$. An edge with $`m(w)\gt 1/M`$ from a parent with $`m(v)\lt t`$ has transition probability below $`Mt`$. At any given layer the probability of stopping on one of them is at most that layer's maximal outdegree times $`Mt`$, by conditioning on the current vertex and its preceding history. Summing the layers gives at most $`DMt`$. Outside these two classes, both independent summands have peak at most $`1/M`$. The failure mass is at most $`M(Ep/t+Dt)=2M\sqrt{EDp}`$, which proves (3). $`\square`$

The stopping argument adapts the finite-state conditioning used by Chattopadhyay and Liao. Their original small-space model emits a binary string one coordinate at a time. Here the observable is the sum of arbitrary edge labels after an arbitrary linear projection. In particular two different prefix–suffix pairs may have the same observed output. The maxima in the proof are peaks of these projected sums. [Chattopadhyay and Liao, Section 4](https://eccc.weizmann.ac.il/report/2021/147/revision/1/download/)

An exact nonnegative matrix-product representation of a distribution on bit strings gives the graph in the theorem. For a factorization $`P(u)=\alpha^\top A^{(1)}_{u_1}\cdots A^{(q)}_{u_q}\beta`$ into nonnegative matrices, each matrix entry gives an edge weight. The product weights are normalized into transition probabilities by multiplying each edge weight by its endpoint's remaining total weight and dividing by the starting vertex's remaining weight. Initial and final vectors can be included as additional edges. To observe any affine $`L(u)`$, label the edge reading $`u_i`$ by $`u_i L_{\rm lin}(e_i)`$ and add the offset once. This also treats hidden-state nondeterminism.

## 3. The full weighted budget and an explicit class

Let a leaf in $`\mathbb F_2^N`$ be specified by an ordered list of $`q`$ local tests, each depending on a subspace $`H_i`$ of at most $`d`$ linear forms. Rank-two quadratics $`ab+c=0`$, with affine $`a,b,c`$, have $`d\le3`$. Append neutral single-coordinate tests spanning any missing directions, at cost at most $`N`$ tests. Write $`w`$ for the maximum cut dimension

```math
\dim\left(\sum_{j\le i}H_j\ \cap\sum_{j\gt i}H_j\right).
```

At a cut use as state the values of the shared linear forms. Given a state and an accepted assignment to $`H_i`$ consistent with it, the new state is determined. The usual linear gluing is exact: compatible assignments on two subspaces extend uniquely to their sum. The resulting paths correspond bijectively to leaf points. Choose the new vectors of a basis extending $`\sum_{j\lt i}H_j`$ from $`H_i`$. Their values are known on the current transition. Taking their linear combination against the dual primal basis gives that step's additive contribution to the point. Apply an arbitrary fixed affine projection $`\pi:\mathbb F_2^N\to\mathbb F_2^n`$ by applying its linear part to each label and adding the offset once. Thus $`E\le q2^{w+d}`$, $`D\le q2^d`$. The linear gluing is the one in Section 6.5 of the supplied monograph.

For the uniform original leaf choose each outgoing edge with probability proportional to the number of its remaining suffix paths. This yields uniformity over all complete paths by telescoping. If the maximum fiber of $`\pi`$ on a nonempty leaf $`L`$ has size $`F`$, its projected law has $`p=F/|L|`$. At the full rank-two weighted budget $`K_w=\lceil(102N+50)/50\rceil`$ we may take $`q\le K_w+N`$. With $`d=3`$ the conclusions are

* Every distinct projected image of size $`\gt q2^{w+3}(M-1)^2`$ receives both colors, with the absolute count in (1).
* If $`|L|/F\ge64q^2 2^{w+6}M^2`$, at least $`30\%`$ of original leaf points have each projected color. A uniform distinct-image fraction of $`30\%`$ follows for equal-sized fibers. For arbitrary fibers the count conclusions above apply.

These scales are polynomial at $`w=O(\log N)`$, for $`n\le N`$, and $`2^{o(N)}`$ when $`w=o(N)`$. The same conclusions continue to hold if a smaller semantic labelled graph is supplied by any other means.

A concrete class consists of all linear observations of strings of Hamming weight at most $`r`$. Its hidden automaton has $`r+1`$ live states and emits $`u_i v_i`$ on step $`i`$ for completely arbitrary visible vectors $`v_i`$. Thus its image contains all distinct subset sums of at most $`r`$ of the $`v_i`$. There are at most $`E=2q(r+1)`$ edges and $`D\le2q`$ for $`q`$ selector bits. The weighted rank-two description can use a binary prefix counter. Increment each state by the new selector using a ripple carry, give each AND a defining rank-two equation and each XOR a defining affine equation, then test the final count against the constant $`r`$. Every internal wire contributes one variable and at most one defining equation. Counting the final output constraint gives at most $`N+1`$ equations on $`N=O(q\log(q+1))`$ hidden bits, within the full budget. The witness values are unique. In the identity observation at $`2\le r\lt q`$, this Hamming ball cannot itself be a quadratic zero set on its visible coordinates: it contains every point of weight at most two, which determines all coefficients of a quadratic vanishing there as zero. At $`r=\lfloor\sqrt q\rfloor`$ its support is $`2^{\Theta(\sqrt q\log q)}`$.

There is a simple limit to the mass conclusion. On a selector bit $`s`$ and two $`m`$-bit words $`y,z`$, use tests $`sz_i=0,\ (1+s)y_i=0`$ for every $`i`$. Projection to $`y`$ fills the entire cube. The uniform hidden law assigns $`y=0`$ probability $`(2^m+1)/2^{m+1}`$. Large distinct support alone gives no min-entropy guarantee for the pushforward of uniform hidden points.

## 4. Exact obstruction from plane-free varieties

If a set $`S\subseteq\mathbb F_2^n`$ has no affine plane and $`|S|\ge3`$, the minimum edge count of any additive labelled acyclic graph generating it is **exactly $`|S|`$**. This holds even with arbitrary hidden-state nondeterminism and vertex or edge labels depending on all visible coordinates.

**Proof.** At any vertex with at least three suffix sums, there is exactly one prefix sum. Otherwise fix a nonzero difference of two prefixes and choose two of the three suffixes with a different nonzero difference. Their four concatenations form a plane. For each path take the first edge entering suffix size at most two. All sums through that edge form a singleton or pair $`P`$. These sets cover $`S`$.

Keep one entrance edge for each distinct singleton or pair in the cover. Distinct retained pairs have distinct nonzero differences, since in a plane-free set a nonzero difference occurs on at most one unordered pair. For each retained pair $`P`$, start at its entrance endpoint of suffix size two. While possible follow an edge to another vertex with suffix size two. The suffix pair changes only by translation on these steps. At the last such vertex there is an outgoing edge to a singleton suffix. Charge any one such edge to $`P`$. Its source has a two-point suffix with precisely the difference of $`P`$, so different pairs charge different edges. All these additional edges have a two-point source suffix and are separate from the retained entrance edges, whose source suffix has size at least three. Hence the number of edges is at least the sum of the sizes of the retained sets and in turn at least $`|S|`$. A source and sink joined by one labelled edge for each member of $`S`$ attain equality. $`\square`$

In particular the legal rank-two Veronese graph $`u\mapsto(u,(u_iu_j)_{i\lt j})`$ on $`N=m+\binom m2`$ has additive edge complexity exactly $`2^m`$. Its graph uses $`N-m`$ rank-two equations and has no plane, since independence of two projected directions contradicts the vanishing of all their two-by-two minors. Larger rank-two caps from the supplied monograph give the same obstruction. Therefore size bounds for additive branching representations cannot hold for every full-budget variety.

If hidden ambient dimension is allowed arbitrary polynomial expansion, universal dispersal on **all** projected rank-two varieties is itself impossible for any polynomial-time bit $`h`$. Encode the gate trace for membership in its larger color class with one variable per AND, XOR or other binary gate and the equation fixing the final output. Every binary gate has a degree-at-most-two truth polynomial in two wires, with polar rank at most two. Thus the trace is a rank-two variety within the full weighted budget on its larger ambient space. Its projection onto the original $`n`$ bits is a monochromatic set of size at least $`2^{n-1}`$. The unprojected full-budget problem in the monograph remains open.
