# Two-coordinate bilinear measurements and ordinary Boolean circuits

The input consists of triples $`(a_h,b_h,c_h)`$ over $`\mathbb F_2`$. A matrix completion is any $X$ with $`a_h^T X b_h=c_h`$ for all $h$. A rank-one completion has $X=uv^T$. The associated scalar partial function prescribes the value $`c_h`$ at the pair of incidence vectors $`(a_h,b_h)`$. Ordinary scalar circuits may use every binary Boolean operation, free constants, arbitrary fan-out and a signed output.

**Theorem.** Deciding whether a rank-one matrix completion exists is NP-complete even under all four simultaneous promises below.

- Every factor $`a_h,b_h`$ has exactly two nonzero entries.
- Exactly one distinct input has label one.
- There is a supplied rank-two completion supported on a $`2`$-by-$`2`$ block with rows $(1,1),(1,0)$. Its full bilinear scalar evaluation has unrestricted circuit size exactly four.
- The unrestricted optimum of the scalar partial function on the supplied measurement inputs is exactly three. An optimal three-gate circuit is supplied.

It follows that the minimum matrix rank on this family is exactly one on YES and two on NO. The optimum cost of scalar partial completion is three in both cases. The vector of required values also has a four-gate explanation after arbitrary common-factor XOR mixtures, with the cost of computing the mixed factors' four relevant coordinates added explicitly. The statement addresses Problem 3 in the accompanying open-questions note. Its original reduction allowed three-term factors. [Original formulation](../one-extra-wire/ordinary-questions.md)

## Encoding circuit satisfiability with two coordinates per factor

View a factor as an edge of a complete graph on coordinate indices. A left factor on $`\{i,j\}`$ reads $`u_i+u_j`$. The right side similarly reads $`v_k+v_l`$. On each side reserve indices 0 and 1 and put $`a_0=b_0=e_0+e_1`$. Require $`a_0^T X b_0=1`$. For rank one this forces both anchor parities to one.

For every Boolean wire $z$ introduce a separate coordinate on each side. Its left value is $`u_z+u_0`$, its left complement is $`u_z+u_1`$, and similarly on the right. Forbid the products of the left value with the right complement, and of the left complement with the right value. The two wire values then agree. In the following products, write the left operand using left coordinates and the right operand using right coordinates.

An AND gate $z=xy$ is equivalent to the three zero products

```math
z(1+x)=0,\qquad z(1+y)=0,\qquad (x+z)(y+z)=0.
```

The first two conditions check the case $z=1$. With $z=0$ the last one forbids $x=y=1$. In the difference $x+z$ the common anchor coordinate cancels, leaving just the two named wire indices. The indices are distinct because the output is a new wire. A NOT gate $z=1+x$ is equivalent to $xz=0$ and $(1+x)(1+z)=0$. Force the output $o$ to one by setting the product of its left complement with the positive right anchor to zero. All these factors contain two distinct indices. Accepting assignments extend to both copies of every wire by choosing the zero anchor endpoints to have value zero. Reading the normalized wire values proves the converse. Repeated gate inputs are permitted. Duplicate zero rows can be merged.

The construction has only linearly many rows and active coordinates. Two binary cut vectors certify YES. If all factors on even one side have weight at most one, the problem instead has a polynomial algorithm. A positive row forces its one named variable on that side to one; a positive row with a zero factor is impossible. Set every other named variable on that side to zero and solve the linear constraints from the pinned rows on the other side. This assignment only removes zero-product obligations compared with any solution and hence is complete.

## A fixed rank-two completion on every instance

Write the positive factors as $`\{s,r\}`$ and $`\{t,k\}`$. Choose $s=0$ and $t=0$ on their respective sides. Introduce clones $s',t'$. In every zero row whose original factors contain both $s$ and $t$, replace $s$ by $s'$ and $t$ by $t'$. Keep all other rows. Add the two zero guards

```math
\{s,s'\}\times\{t,k\}, \qquad \{s,r\}\times\{t,t'\}.
```

Because both anchor parities are one, a rank-one solution must give each clone the same bit as its original. Thus the modification preserves rank-one feasibility in both directions.

Let $`X_*`$ have ones at $(s,t),(s,t'),(s',t)$ and zero everywhere else. The displayed minor has determinant one, so $`X_*`$ has rank two. The positive row picks up just $(s,t)$. An unmodified zero row picks up none of the three entries. A modified zero row presents the excluded corner $(s',t')$, and its other endpoints are outside the two distinguished pairs. In each guard the two nonzero terms cancel.

Finally add fresh $`f_L,f_R`$ and the zero rows $`\{r,f_L\}\times\{t,k\}`$ and $`\{s,r\}\times\{k,f_R\}`$. Rank-one witnesses extend by assigning $`u_{f_L}=u_r`$ and $`v_{f_R}=v_k`$. The two rows also fit $`X_*`$. The positive row rules out the zero matrix.

## Exact scalar optima

At the positive input the four coordinate bits $`a_s,a_r,b_t,b_k`$ are all one. At every other measurement input at least one is zero, because each field has exactly two ones and the positive input is unique. The AND of these four bits is a three-gate scalar completion. Compare the positive input with the two clone guards and the two fresh-coordinate rows. Their sets of changed coordinates are the four pairwise disjoint pairs $`\{a_r,a_{s'}\},\{b_k,b_{t'}\},\{a_s,a_{f_L}\},\{b_t,b_{f_R}\}`$. Every scalar completion must depend on at least one member of each pair. A connected ancestor graph with four essential inputs needs at least three binary gates.

On the complete vector-input cube the particular bilinear completion is

```math
a^T X_* b=a_s(b_t+b_{t'})+a_{s'}b_t.
```

Two XORs and two ANDs compute it. Its four inputs are essential. A three-gate circuit on four essential inputs must use them in a read-once tree. In the binary multilinear polynomial of a read-once tree, a genuinely nonlinear gate on disjoint nonconstant subtrees has degree equal to the sum of their degrees. Therefore every nonlinear gate in a degree-two function multiplies two affine parities, with possible lower-degree terms; all its ancestors are affine. Different nonlinear gates have disjoint input sets. The graph of quadratic monomials must be a disjoint union of complete bipartite graphs. The displayed polynomial has the three edges of a four-vertex path, which fails that condition. An independent exhaustive check of all four-input functions through three gates is included.

One can force large costs for *rank-one* bilinear witnesses on YES, while keeping both displayed ordinary completions. Before adding the clones, insert as many fresh pairs of coordinates as desired on each side. Force the first member of each pair to equal the 0 anchor bit and its second to equal the 1 anchor bit, using equality differences against the opposite positive anchor. Apply the same clone transformation to these rows. Each pair contributes exactly one to the weight of its side of every rank-one witness. For nonzero $u,v$ the full scalar function $(a\cdot u)(b\cdot v)$ has size exactly $\mathrm{wt}(u)+\mathrm{wt}(v)-1$ by the essential-input bound and the two parity trees. This gives an unbounded separation between the best rank-one scalar witness and the unrestricted three-gate partial optimum on satisfiable systems.

## What linear mixing can print

For any linear combination $`L=\sum_h\lambda_h a_hb_h^T`$, its prescribed value is

```math
\sum_h\lambda_h c_h=\langle L,X_*\rangle
=L_{s,t}+L_{s,t'}+L_{s',t}.
```

This value is independent of which linear combination represents $L$. If a public header maps to a rank-one mixture $L=a'b'^T$, and a circuit with $K$ gates jointly outputs $`a'_s,a'_{s'},b'_t,b'_{t'}`$, the scalar table has a circuit of size at most $K+4$ on both promise sides. This includes every common-left-factor or common-right-factor sum. For general mixtures, if a $`K'`$-gate circuit provides the three indicated matrix entries, the scalar cost is at most $K'+2$. Any rule for invalid or unused headers has to be included in the mapper or separately charged. A writer may deliberately choose difficult, instance-dependent maps or a different extension.

The vector-input cube of $a,b$ has $2^{p+q}$ entries. There is also a genuine polynomial-length ordinary scalar table with four index fields. Give the distinguished original and clone indices consecutive codes 0 and 1 on each side. Its value at every $(i,j,k,l)$ is $`\langle(e_i+e_j)(e_k+e_l)^T,X_*\rangle`$. Equal endpoints give the zero factor. Unused binary codes have zero rows and columns in $`X_*`$. Index widths $`r_L,r_R`$ suffice to name the coordinates, so the table has $`2^{2r_L+2r_R}`$ entries. For instances of equal dimensions this total scalar function is identical on both promise sides. The next note proves a more precise bound: with $`b=2r_L+2r_R`$ address bits and both widths at least two, its minimum belongs to $`\{b+2,b+3\}`$. [Cost of the endpoint-index table](index-table-proof.md)

## An exactly solvable bilinear completion

On a product $`(x_0+L)\times(y_0+R)`$ of affine subspaces, prescribe the product of a nonconstant affine bit on each factor. Let $`k_L,k_R`$ be the minimum weights of reconstruction vectors for those two individual bits; their additive constants are free. Then the unrestricted optimum on these partial data is exactly $`k_L+k_R-1`$.

Fix a point of the right factor where its prescribed bit is one. If $`S_L`$ is the set of essential left inputs of a total completion, the left bit is constant on fibers of the projection of $`x_0+L`$ onto $`S_L`$. Its linear part therefore descends to a linear functional on the projection of $L$ and extends to all coordinates in $`S_L`$. Thus $`|S_L|\ge k_L`$. The symmetric restriction gives $`|S_R|\ge k_R`$. The two supports are disjoint. Counting gates and then constructing the two minimum-weight XOR trees and their AND proves equality. The weights can be found by breadth-first search in the two syndrome spaces, in time polynomial in the number of listed rows of each affine factor and the coordinate widths. This extends the previous single affine-header result to a nonlinear scalar label. [Single-header result](../measurement-completion/paper.md)

## Reproduction

Run the three standard-library Python programs in this directory. The rank-one verifier exhausts 782 small circuit sources, including 74 unsatisfiable sources, and checks all 5,088 distinct common-factor span evaluations in the shorter cases. The separate scalar verifier checks 324 translated product specifications against actual ordinary circuit minima. The endpoint verifier supplies the eight-input certificate. The results give exact intermediate problems and counterexamples to inferring scalar hardness from rank-one infeasibility alone. They leave the deterministic single-query hardness of ordinary MCSP open.
