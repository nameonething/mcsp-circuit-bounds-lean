# Triangle density and the one-bit coefficient

Let $G$ be a connected simple cubic graph on $n$ vertices. Let $T$ count the vertices lying in at least one triangle, and put $t=T/n$. Write $`C^*`$ for the maximum number of cut edges. Fix

```math
q_0=0.9326,\quad q=0.932599,\quad r=6/7-10^{-6},\quad
h=\tfrac23(119/125-0.9326)=97/7500.
```

There is a deterministic polynomial-time cut of size at least $`qC^*+\gamma T`$, where

```math
a=5(1-q)/3,\qquad
\gamma=\frac{ah}{a+4h+1+q}
      =\frac{2179299}{3145001000}=0.000692940638\ldots .
```

If the triangles are vertex-disjoint, the stronger gain $hT$ holds. These are instance-dependent bounds. The fixed coefficient at $T=0$ is the previously established one.

## The isolated-triangle gain

In a simple cubic graph with vertex-disjoint triangles, all original edges are inequality constraints and the graph is already reduced in the sense of Halperin, Livnat and Zwick. Their semidefinite relaxation has value at least $`C^*`$. On a maximum cut every triangle has exactly two cut edges: a monochromatic triangle vertex has at least two uncut incident edges and flipping it strictly improves the cut. The triangle inequality-face constraint in the relaxation therefore retains an optimum.

For a vertex in an inequality triangle, the local SDP contribution is $`2/3+(1-v_i\cdot v_\ell)/4\ge2/3`$, with $\ell$ its third neighbor. The companion [angular certificate](triangle-ratio.md) proves that its local expected score is at least $119/125$ times this contribution, using only the triangle face, two valid metric inequalities and elementary hyperplane probabilities. Off triangles use the published $0.9326$ local estimate. Summing gives $`q_0\,\mathrm{SDP}+hT`$ before numerical and derandomization losses. The all-core local estimate remains a published input. [Halperin, Livnat and Zwick, §§3.1–3.2](https://www.cs.tau.ac.il/~zwick/papers/cubic-MAXCUT-SODA.pdf)

For completeness, the local improvement weights used in the definition of their score can be verified as follows, with a harmless loss of $1/3$ per connected component. Let $`V_j`$ be the vertices with $j$ uncut incident edges in a current cut. Give $`V_2,V_3`$ vertices outside triangles weights $2/5,17/15$ respectively, and those inside triangles weights $1/3,16/15$. All other weights vanish. Write $P$ for the sum. Whenever $`V_3`$ is nonempty, flip a member having as few neighbors in $`V_3`$ as possible. Unless the whole component belongs to $`V_3`$, it has at most two such neighbors. Each $`V_3`$ neighbor loses $11/15$ of weight, each $`V_2`$ neighbor loses at most $2/5$, and the flipped vertex loses at most $17/15$. Thus $P$ drops by at most $17/15+2(11/15)+2/5=3$, exactly the cut gain. When all vertices of the component are in $`V_3`$, the loss bound is $10/3$ for a gain of three. This can happen only at the initial cut of that component, since then its cut size is zero and every move strictly improves it.

If $`V_3`$ is empty and $`V_2`$ nonempty, take a component of the graph on $`V_2`$ using just uncut edges. It is a path or cycle. Flip alternate vertices, selecting the larger alternating set on a path and a set of size $\lfloor \ell/2\rfloor$ on a cycle of length $\ell$. These flips separately gain one cut edge apiece. A common edge of two chosen vertices was cut, increasing their combined gain relative to counting the flips separately. The weight drop is at most the total old weight in this path or cycle. An exterior vertex on an affected uncut edge had weight zero and an exterior vertex on an affected cut edge can only gain weight. Paths and even cycles cover at least half the vertices. Odd cycles of length at least five cover at least two fifths. The three vertices of a 3-cycle each weigh one third. In all cases the increase in the cut pays for the drop in $P$. Iterating until $P=0$ gives the required lower bound on the gain. This directly supplies the $16/15$ coefficient in the triangle local-score formula.

For a fixed initial hyperplane sign pattern the bound is the original cut size plus $P$ minus the possible constant. The cut score and each local potential depend on signs of at most four Gaussian linear forms. Expand the scores into a constant number of signed orthant indicators. A pseudorandom generator for Gaussian intersections of a fixed number of halfspaces with any fixed accuracy has logarithmic seed length in the dimension. Enumerate all seeds, apply the deterministic improvements and keep the best actual cut. Fixed SDP precision, generator discrepancy and numerical evaluation can thereby lose less than $10^{-7}n$ in total. The earlier fixed-accuracy construction uses the same seed enumeration. Since $`C^*\ge3n/4`$, the ratio slack $`q_0-q=10^{-6}`$ pays for this error and the $1/3$ initial loss for components of sufficiently large order. Solve components of smaller, fixed order exactly. An exact cut satisfies $`C^*\ge qC^*+hT`$ since $`(1-q)3n/4\gt hn`$. This establishes the deterministic bound with the stated constants. [Gaussian halfspace-intersection generator](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.4)

## Two reductions for shared triangles

The connected component $`K_4`$ is solved exactly. In every remaining cubic graph two overlapping triangles share an edge. Their union is an induced diamond $`K_4-e`$. Its two centers have no outside neighbors and its two nonadjacent tips each have one outside neighbor. Distinct diamonds are vertex-disjoint. Indeed every edge incident to a center is internal, and a tip's two center neighbors have used all their incident edges. A new triangle meeting the same diamond must be one of its two triangles. Let $D$ be the number of diamonds and $`T_0=T-4D`$ the number of vertices in all other triangles.

**Exact signed replacement.** Two diamonds conflict when their vertices are adjacent. A diamond has only two edges going outside, so greedy packing selects at least $D/3$ pairwise nonconflicting diamonds. Inside each selected diamond, with its two outside terminal colors fixed, maximize the number of cut edges among its five internal edges and two attachments. The answers for terminal colors $00,01,10,11$ are $6,5,5,6$. One may enumerate the sixteen interior assignments. Remove its four vertices and substitute a signed equality constraint on the terminals, together with an offset of five. Coincident terminals give the fixed value six. Shared terminals from different selected diamonds are allowed, since fixing them makes the disjoint interiors independent. The residual signed multigraph has maximum degree at most three. Constant loops may be removed and credited directly. Parallel edges are allowed by the published signed reduction.

For $d$ selected diamonds, every residual assignment can be lifted with score $5d$ plus its signed score, and the two optima differ by $5d$. Applying the deterministic fixed-slack $q$ approximation to degree-three Max-2-XOR and restoring its witnesses yields at least $`qC^*+5(1-q)d\ge qC^*+aD`$. The signed version uses exactly the same halfspace derandomization for equality or inequality edges, followed by the paper's exact preprocessing lifts. Isolated vertices can be discarded; the slack for general signed residuals may be measured per edge since a random assignment satisfies at least half the constraints in expectation. Fixed loops only improve the final bound. [HLZ, §§2–3 and Figure 1](https://www.cs.tau.ac.il/~zwick/papers/cubic-MAXCUT-SODA.pdf)

**Switching the middle edges.** For $`D\gt 0`$ take two disjoint copies of the original graph. List the $2D$ diamonds cyclically and name their centers $`u_j,v_j`$. Remove all $`u_jv_j`$ and add the matching $`u_jv_{j+1}`$ with cyclic indices. The new graph is simple and cubic. A new edge cannot lie in a triangle because its endpoints' remaining neighbors lie in disjoint diamonds, and the new edges form a matching. Deleting the centers' old edges destroys both triangles in every diamond and leaves the $`2T_0`$ originally isolated triangle vertices untouched. Thus the isolated-triangle result applies to the switched graph $G'$.

On any physical coloring the two cut values differ by at most $2D$ since each graph has exactly $2D$ edges absent from the other. Applying this first to an optimal cut of the two copies gives $`\mathrm{MaxCut}(G')\ge2C^*-2D`$. Applying it in the reverse direction to the computed cut of $G'$ gives a cut on the copies of size at least $`q(2C^*-2D)+2hT_0-2D`$. Return the better copy. This branch outputs at least $`qC^*+hT_0-(1+q)D`$. Two copies ensure a simple switch even for a single original diamond.

Take the better branch. The gain is bounded below by

```math
\max\{aD,\ hT-(4h+1+q)D\}\ \ge\ \gamma T.
```

The two affine functions meet at $D=hT/(a+4h+1+q)$. When $D=0$ just use the stronger direct bound.

## Conversion to the one-bit writer

Put $x=\alpha(G)/n$ and use $\eta=\gamma$ generally or $\eta=h$ for disjoint triangles. A maximum independent set separates $3\alpha(G)$ edges, giving $`C^*\ge3xn`$. For a cut of size $C$, delete one endpoint of each uncut edge and take the larger surviving side. It has at least $(n-(3n/2-C))/2$ vertices. Berman and Fujito also construct an independent set of size at least $rxn$ for the stated fixed $r$. Thus a verified independent set of density at least $`\max\{rx,(3q/2)x-1/4+\eta t/2\}`$ is available. [Berman and Fujito](https://doi.org/10.1007/S002240000113)

Replace each edge of $G$ with a path of three edges, giving $N=4n$ vertices in the graph $H$. An independent set $I$ in $G$ yields a circuit consisting of the OR of a cover of size $\tau(H)+\alpha(G)-|I|$. To see this, complement $I$ and add one suitable internal vertex from each path. Conversely, for any selected old vertices inducing $p$ edges, an independent set in $H$ can use at most $3n/2-p$ internal vertices. Removing one endpoint per such old edge recovers an independent core set and proves $\alpha(H)=\alpha(G)+3n/2$. The corresponding OR uses the cover size minus one gates.

Maximizing the lesser of the two core deficit bounds and dividing by four gives an attained gate allowance $\tau(H)-1+c(t)N$, with

```math
c(t)=\frac{1-r}{16(3q/2-r)}(1-2\eta t)
    =\frac{1000007}{60676744}(1-2\eta t).
```

Indeed the two deficit lines intersect at $x=(1/4-\eta t/2)/(3q/2-r)$. One is increasing and the other decreasing. For any fixed positive triangle density the new branch strictly improves the previous all-core coefficient. The optimum coefficient without a density hypothesis remains open.

## Reproduction

The accompanying Python program checks the local potential inequality, terminal-color profiles including coincident terminals, exact optimum transfer under diamond replacement, geometry of the switched graph and the rational coefficient calculation. It includes both disjoint and adjacent diamonds. See the recorded output for the finite scope.
