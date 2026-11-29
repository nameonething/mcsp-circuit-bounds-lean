# Affine extraction on 2-CNF relations with parity consistency constraints

An explicit bit gives constant proportions of both colors on large solution sets of parity two-clauses whenever the number of independent consistency checks between their distinct parity atoms is $`o(n)`$. The clauses can have arbitrary signs, arbitrary density and arbitrary graph width. At the monograph's full budget $`K=\lceil(102n+50)/50\rceil`$, the conclusion holds at sublinear entropy on this subclass. A direct count also gives an absolute minority guarantee at a lower threshold.

## Parity coordinates and their consistent signatures

Let $`A:\mathbb F_2^n\to\mathbb F_2^m`$ be an affine map, $`F`$ an ordinary 2-CNF on the $`m`$ coordinates, and $`V=A^{-1}(\mathrm{sat}(F))`$. Put $`a=n-\mathrm{rank}A`$ and $`e=m-\mathrm{rank}A`$, the dimension of the kernel and codimension of the image, respectively. Here the rank of an affine map means the rank of its linear part. Every realized signature has $`2^a`$ preimages. All bounds apply to any such representation of the same $`V`$.

Each legal rank-two test $`ab=c`$ has the presentation $`(1+a)c=0,\ a(b+c)=0`$. A product test already supplied as $`ab=0`$ requires just its one forbidden pair. Use one atom for each distinct nonconstant linear direction of the literals, absorb the affine constants into their signs, and simplify constant clauses. Gaussian elimination then computes $`a,e`$. A list of $`K`$ rank-two tests gives at most $`2K`$ clauses. Additional affine constraints may instead be left as linear consistency conditions in the signature coordinates. The analysis uses the codimension of the resulting affine image, or any upper bound on it. Arvind and Guruswami study satisfiability of a CNF inside a prescribed affine subspace, including its product-of-affine-forms presentation. [Arvind and Guruswami, Sections 1.3 and 2.4](https://doi.org/10.4230/LIPIcs.IPEC.2021.5)

Let $`H_n`$ be one bit which on every affine $`k`$-flat gives each color a fraction at least $`\gamma\gt 0`$. The same bound holds on larger flats by partition. Li supplies a uniform polynomial-time choice with $`\gamma=0.4`$ and $`k=\lceil C\log_2 n\rceil`$ for a constant $`C`$, for sufficiently large $`n`$. The bit is evaluated on the original input and receives no description of $`A,F`$ or $`V`$. The random restrictions in the proofs concern the distribution of the source. [Li, Theorem 1.7](https://arxiv.org/html/2303.06802v2#S1.SS1)

## A flat through a specified solution

Suppose $`F`$ is satisfiable. Translate any satisfying signature to zero by complementing its one-coordinates. Every remaining nontrivial binary clause is now an implication $`z_i\Rightarrow z_j`$ or an exclusion $`\neg(z_i\wedge z_j)`$. A unit is a forced zero. Collapse strongly connected components of the positive implication digraph, identifying all variables in a component. Delete any component whose activation is impossible. A component is impossible exactly when its upward closure in the implication order contains a forced zero or an excluded pair. These steps preserve the solutions by an injective affine substitution of the $`v\le m`$ surviving component coordinates. If the affine chart of these substitutions intersects the consistent signatures, their codimension inside that chart is at most $`e`$.

The active set $`U`$ of any solution is an upset avoiding all exclusions. Its minimal elements $`M(U)`$ determine $`U`$ uniquely by upward closure. Removing any subset of $`M(U)`$ preserves both conditions. The resulting signatures form an affine cube of dimension $`|M(U)|`$ containing this solution. For a consistent signature, intersection with the affine consistency conditions retains the original point and loses at most $`e`$ dimensions. Its preimage in the original inputs is a flat through the corresponding point of dimension at least $`a+\max(0,|M(U)|-e)`$.

Write $`B(v,j)=\sum_{i=0}^{\min(v,j)}\binom vi`$, with $`B(v,j)=0`$ for $`j\lt 0`$. At most $`2^aB(v,t-1)`$ original points have fewer than $`t`$ minimal elements. Consequently if $`a\ge k`$, each color occupies at least $`\gamma|V|`$. If $`a\lt k`$ and

```math
|V|\gt 2^a B(v,k-a+e-1),                                      \tag{1}
```

then $`V`$ contains a $`k`$-flat and at least $`\lceil\gamma2^k\rceil`$ points of each color. With $`e=O(1)`$ this requires only $`2^{O(\log^2 n)}`$ points for Li's bit. With $`e=o(n)`$, (1) has sublinear entropy since $`m\le n+e`$ and $`B(m,j)\le 2^{m h_2(j/m)}`$ for $`0\le j\le m/2`$. One can raise $`k`$ to obtain any desired absolute count permitted by (1).

For ordinary 2-CNF on independent variables, Frankl, Gryaznov and Talebanfard already identify affine, projection and VC dimension and prove the sharp cardinality extremum. If $`1\le d\le m`$ is an upper bound on the largest flat dimension, the maximum is the number of cliques in the balanced complete $`d`$-partite graph on $`m`$ vertices, including the empty clique. This is $`\prod_{i=1}^d(1+r_i)`$ for part sizes $`r_i`$ differing by at most one. This result alone describes a flat somewhere in the 2-CNF. In (1) the flat starts at a solution of the extra affine checks, which guarantees a nonempty intersection. [Frankl, Gryaznov and Talebanfard, Theorems 7 and 19](https://doi.org/10.4230/LIPIcs.ITCS.2022.72)

The known extremal example fits the full product-equation budget as a semantic relation. In a block $`x_1,\ldots,x_r`$ allow at most one active bit. Its $`r-1`$ tests $`x_j(x_1+\cdots+x_{j-1})=0`$, $`2\le j\le r`$, enforce this by induction. A block has $`r+1`$ points and no affine plane, as the pairwise sums of its distinct elements $`0,e_1,\ldots,e_r`$ are distinct. A flat in the product has dimension at most the sum of the dimensions of its block projections, hence at most $`d`$.

## A relative bound on any clause graph

Assume $`a\lt k`$, set $`\tau=k-a+e`$, and choose an integer $`D\ge1`$, $`0\lt \delta\lt 1/2`$. Put

```math
p=\frac{\delta}{4D},\quad
t=\left\lceil\frac{\max(4\tau,\,8\ln(1/\delta))}{p}\right\rceil,\quad
L=B\left(m,\left\lfloor\frac{2m}{D}\right\rfloor\right).
```

For either color $`b`$ the following finite bound holds.

```math
|V\cap H_n^{-1}(b)|\ \ge
\gamma(1-2\delta)\max\{0,\ |V|-2^a L B(m,t-1)\}.                \tag{2}
```

**Bounded degree.** First suppose the normalized formula has maximum degree at most $`D`$ in its simple undirected clause graph. Mark each component independently with probability $`p`$. Retain a marked vertex only if it has no marked neighbor, producing an independent set $`I`$. For each fixed $`I`$, partition the signatures by all components outside $`I`$. Inside a nonempty cell the clauses impose only fixed values on individual coordinates, because no clause joins two distinct members of $`I`$. Including the consistency checks and lifting back to the original input gives an affine flat on every nonempty cell.

Take any legal solution and put $`T=M(U)`$. When $`|T|\ge t`$, the expected number $`\mu`$ of marks in $`T`$ is at least $`\max(4\tau,8\ln(1/\delta))`$. The probability of fewer than $`\mu/2`$ marks is at most $`\exp(-\mu/8)\le\delta`$. The expected number of marks in $`T`$ with a marked neighbor is at most $`|T|p^2D=\mu\delta/4`$, by the union bound on each neighborhood. Markov's inequality bounds the probability of more than $`\mu/4`$ such losses by $`\delta`$. With probability at least $`1-2\delta`$, the cell therefore contains at least $`\tau`$ freely togglable generators before the affine checks. The flat through the solution in that cell has dimension at least $`a+\tau-e=k`$. At most $`2^aB(v,t-1)`$ points miss the generator threshold. Averaging the masses of the high-dimensional cells and applying the extractor on each such cell proves (2) with $`L=1`$ and $`v`$ in place of $`m`$ in the binomial sum.

**Unbounded degree.** At each nonempty formula normalize as above, selecting a root by a fixed deterministic rule. If the largest degree exceeds $`D`$, choose a vertex with that degree. For at least half its distinct neighbors, there is a clause with the same sign on the chosen vertex. Fixing the vertex to falsify that sign forces one value on each such neighbor, or yields an empty branch. Mark this branch choice with 1 and the other with 0. Reapply the affine substitutions and the unit/implication reductions on each child. The ambient consistency codimension in any resulting chart is still at most $`e`$. Every nonempty branch choice consumes at least one component dimension. Every choice marked 1 consumes at least $`D/2`$ component dimensions in distinct forced neighbors. There are at most $`m`$ choices per path and at most $`\lfloor2m/D\rfloor`$ marked 1. The root-to-terminal binary words are prefix-free, so padding each with zeros to length $`m`$ bounds the number of terminal cells by $`L`$. Their source sets are disjoint. Each has maximum degree at most $`D`$, so adding the bounded-degree estimates proves (2). The tree is a counting device. Evaluation of $`H_n`$ requires no tree enumeration.

**Sparse formulas.** A useful alternative uses the original normalized clause graph with $`E`$ distinct edges. Let $`Q`$ be the components of degree above $`D`$ and $`h=|Q|\le 2E/(D+1)`$. Sample the independent set inside the other $`v-h`$ vertices and keep all of $`Q`$ fixed in the partition. For a solution with fewer than $`t`$ minimal active components outside $`Q`$, its values on $`Q`$ and its set of those outside minima determine it. Indeed their union with the active components inside $`Q`$ contains all minima and has the same upward closure as $`U`$. There are at most $`2^hB(v-h,t-1)`$ such signatures. Thus (2) also holds with $`LB(m,t-1)`$ replaced by $`2^hB(v-h,t-1)`$. A maximum-degree-$`D`$ input has $`h=0`$.

For fixed $`\delta`$, put $`s=k+e`$. If $`s=o(n)`$, taking $`D=\lceil\sqrt{(n+e)/s}\rceil`$ gives

```math
\log_2 [\,2^a L B(m,t-1)\,]
=O_\delta\bigl(k+\sqrt{(n+e)s}\log_2(2+(n+e)/s)\bigr)=o(n).
```

For $`E=O(n)`$, the sparse bound and $`D=\max(1,\lceil\sqrt{n/(s\log_2(2+n/s))}\rceil)`$ give the sharper exponent $`O_\delta(k+\sqrt{ns\log_2(2+n/s)})`$. For a bounded-degree normalized graph the exponent is $`O_\delta(k+s\log_2(2+n/s))`$, which is $`O(\log^2 n)`$ when $`e=O(\log n)`$. In particular set $`\gamma=0.4`$ and $`\delta=1/20`$. When $`|V|`$ is at least six times the applicable exceptional count, each color occupies at least $`0.4(0.9)(5/6)=0.30`$ of $`V`$.

On an $`r\times r`$ grid of $`n=r^2`$ bits, impose an implication from each entry to its immediate right and lower neighbors whenever present. These are $`2n-2r`$ legal pure-product equations, with independent coordinate atoms, no nontrivial SCC, and maximum degree four. The upsets correspond to monotone grid boundaries, giving exactly $`\binom{2r}r=2^{2\sqrt n-O(\log n)}`$ solutions. Thus the bounded-degree result gives each color at least 30 percent on this sublinear-entropy family for all sufficiently large $`r`$. Any invertible affine input change preserves the conclusion for the same bit $`H_n`$.

## Sublinear entropy with a linear separator in every clause order

There are irredundant presentations of maximum degree five that illustrate the difference from a low-width condition on the presented tests. Let $`s`$ be an even integer, $`n=s^4`$, and split the coordinates into $`t=s^3`$ disjoint chains of length $`s`$. Impose the $`n-t`$ successive implications so each chain is a string of zeros followed by ones. Call the first $`s/2`$ positions in each chain the core, of total size $`N=n/2`$.

Take a simple cubic edge expander on $`N`$ vertices. Such graphs exist for sufficiently large even $`N`$. Assign its vertices uniformly to the $`N`$ core positions. Drop any edge internal to a chain, and all but one edge from each repeated unordered pair of chains. Some assignment deletes $`O(n^{1/2})`$ edges. The expected number of internal edges is $`O(N/t)`$. For edge pairs sharing an endpoint, their other endpoints lie in the same chain with probability $`O(1/t)`$, and there are $`O(N)`$ such pairs. For disjoint edges there are two possible matchings of their endpoint chain labels, each of probability $`O(1/t^2)`$ by sampling the four distinct positions without replacement. There are $`O(N^2)`$ such pairs. Adding the expectations bounds the required deletions by $`O(N/t+N^2/t^2)=O(n^{1/2})`$. [Bollobás, The Isoperimetric Number of Random Regular Graphs](https://doi.org/10.1016/S0195-6698%2888%2980014-3)

For every surviving edge forbid both endpoint bits being one. There are at most $`n-t+3N/2\lt 1.75n`$ rank-two equations. The two chains of any chosen exclusion can both be all ones with all other chains zero. This assignment violates precisely that exclusion, since each chain pair occurs at most once. Each implication has a single violating assignment supported only on its antecedent bit. Thus every test is essential to the presented conjunction. The clause graph has maximum degree five, its parity coordinates are independent, and its positive implication components are singletons. There are at most $`(s+1)^t`$ solutions. Keeping the entire core zero makes all cross exclusions true and leaves at least $`(1+s/2)^t`$ solutions. Its entropy is $`\Theta(n^{3/4}\log n)`$.

In any ordering of the equations, take a prefix in which the number of core vertices seen first reaches $`N/2`$. Its size in core vertices is $`N/2`$ or $`N/2+1`$. In the original expander, the cut of this set and its complement has $`\Omega(n)`$ edges. Removing $`O(n^{1/2})`$ preserves this order. Each crossing edge belongs to the suffix and its previously seen endpoint also belongs to the prefix. Since the degree of the core graph is at most three, $`\Omega(n)`$ distinct coordinate directions lie in the intersection of the prefix and suffix spans. Thus every ordering of these irredundant equations has linear separator dimension. The bounded-degree conclusion still gives at least 30 percent of each color. This width statement concerns the displayed presentation. It makes no assertion about every alternative equivalent set of equations.

## Conditioning shared parity directions

The guarantee can also be certified when the original list of atoms has many dependencies. Let $`W`$ be a $`u`$-dimensional space of input parity directions. In each nonempty cell obtained by fixing $`W`$, reduce the remaining atom directions modulo $`W`$, discard constants, and merge equal directions up to complement. The number of surviving directions and their rank follow directly from binary row reduction. Suppose each cell has a bound of the form $`\gamma'( |V_{\rm cell}|-B_*)`$ for each color, using the same $`B_*`$, from (2) or its sparse version. The cells partition the input, so the whole source has at least $`\gamma'\max(0,|V|-2^uB_*)`$ points of each color. In each cell an affine chart inside the original inputs suffices to use the original $`H_n`$. Thus $`u=o(n)`$ and sublinear residual defect give a sublinear entropy threshold, even when the atom count before conditioning has linear excess. For instance replacing occurrences of a coordinate $`x_i`$ by either $`x_i`$ or $`x_i+z`$, for one shared parity $`z`$, can almost double the number of distinct directions while fixing $`z`$ restores an ordinary two-clause system on the remaining independent coordinates.

## How many dependent parity directions can be necessary?

For any nonempty $`V`$ lacking a $`k`$-flat and represented in the above form, (1) gives $`a\lt k`$ and $`|V|\le2^a B(n+e,k-a+e-1)`$. Suppose such a family has $`k=o(n)`$ and entropy $`(\rho-o(1))n`$, $`\rho\gt 0`$. If $`e/n`$ has a limit point $`\lambda\lt 1`$, the binary entropy bound implies

```math
\rho\ \le\ (1+\lambda)\log_2(1+\lambda)-\lambda\log_2\lambda,       \tag{3}
```

using $`0\log 0=0`$. The right side is strictly increasing. Section 6.13 of the supplied monograph gives full-budget product systems with $`k=\lceil\sqrt{\log_2 n}\rceil`$, no $`k`$-flat, and entropy at least $`(\log_2(3/2)-o(1))n`$. For $`\rho=\log_2(3/2)`$ the root of (3) is $`0.1309867472315\ldots`$. Consequently these systems require $`e\ge (0.1309867472315\ldots-o(1))n`$ in **every** parity-clause representation. Even after conditioning $`u=o(n)`$ arbitrary input parities, a largest cell still has entropy $`(\log_2(3/2)-o(1))n`$ in ambient dimension $`n-u`$ and excludes the same flat. It therefore retains this linear defect in every representation. This locates a class of legal inputs beyond the sublinear-defect hypothesis. Determining one explicit common bit for all full-budget systems at sublinear entropy remains open.
