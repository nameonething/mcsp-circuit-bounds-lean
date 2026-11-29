<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Partial tables, total writers and unrestricted sharing, page 7](../03-partial-tables-and-writers/page-7.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 3 · [Page 2 →](page-2.md)

<!-- navigation:end -->

<a id="selection"></a>

# Part 4. Graph encodings, equality of minima and SAT self-reduction

A circuit-optimum collision rules out a common cutoff for the colliding inputs. A construction preserving two independently supplied SAT answers can rule out formula-dependent cutoffs as well. These proofs specify the address fields and transformations that preserve ordinary size.

- [Weighted pair crossings in a two-biclique encoding of SAT](#selection-weighted-pair-swap-rule)
- [Two independent SAT decisions with identical weighted pair-swap circuit minima](#selection-independentswapcutoffs)
- [Affine restrictions of the polynomial–Hadamard graph writer](#selection-writerrigidity)
- [The exact Set Cover cost of an additional output](page-2.md#selection-maskedtrace)
- [A deterministic polynomial-length table with a cover decoder](page-2.md#selection-curvewriter)
- [The improved elliptic cutoff fails on an exact SAT-to-cover image](page-2.md#selection-exactimage)
- [What a graph-independent kernel must prove on a hard reduction image](page-2.md#selection-maskedkernel)
- [SAT in a restricted range of the ordinary full-basis generator](page-2.md#selection-nativerestrictions)
- [Arbitrary SAT answers within one canonical target orbit](page-3.md#selection-canonicalorbit)
- [When a formula-dependent cutoff would decide 3-SAT](page-3.md#selection-orbitcutoffs)
- [Public headers and robust NO cases](page-3.md#selection-headerandrobustness)
- [Algebraic identities for the paired cutoff constructions](page-3.md#paired-algebra)
- [Replaying the signed-orbit cutoff selector](page-3.md#selection-dependencies)
- [Ordinary scalar minimization on sparse labelled graphs](page-3.md#selection-sparsematchings)
- [The first two unrestricted circuit sizes of a connected bilinear graph table](page-3.md#selection-bilinear-graphs)

<a id="selection-weighted-pair-swap-rule"></a>

### 4.1  Weighted pair crossings in a two-biclique encoding of SAT

For the deterministic swap rule defined below, the nine-point progression pair has an exact one-gate gap in the full binary basis. The triangle system of the complete graph $`K_6`$ gives an unsatisfiable row formula and a satisfiable column formula with exactly equal minimum gate counts. More generally, every fixed width of this pair-propagation rule admits an equal-cost pair. The last statement concerns a cutoff shared by the two inputs, including a cutoff determined by their common dimensions. The next section settles formula-dependent cutoffs for this ordered writer via a stronger pairing theorem.

| Source triple system | Required cut weight | Maximum cut weight | Packed row formula | Packed column formula | Minimum gates, row minus column |
|---|---:|---:|---|---|---:|
| Three-term progressions on nine points | 32 | 30 | UNSAT | SAT | **1** |
| Triangles of $`K_6`$ | 40 | 36 | UNSAT | SAT | **0** |


<a id="selection-weighted-pair-swap-rule--1-encoding-and-circuit-model"></a>

#### 1. Encoding and circuit model

A triple $`\{i,j,k\}`$ contributes the clauses $`(x_i\lor x_j\lor x_k)`$ and $`(\neg x_i\lor\neg x_j\lor\neg x_k)`$. Together they enforce the not-all-equal relation, written $`\mathrm{NAE}(x_i,x_j,x_k)`$. For each individual source clause $`C=(\ell_1,\ell_2,\ell_3)`$, use three fresh private variables and form the block

```math
M(C)=\begin{pmatrix}
\ell_1&\ell_2&\ell_3\cr
a&b&c\cr
\neg b&\neg c&\neg a
\end{pmatrix}.
```

The formula $R$ reads each row as a clause. Its two private clauses can be satisfied independently in each block, so $R$ has the satisfiability status of the source. The formula $S$ reads the columns as clauses. Setting all private variables to false satisfies $S$. The two formulas use the same variable identifiers, block order, and dimensions.

Let $I(b,r,j,v,\sigma)$ indicate that variable $v$ with sign $\sigma$ occurs in block $b$, clause $r$, slot $j$. Use two bits each for $r$ and $j$. Pad the numbers of blocks and variable names to powers of two, and put zero at every invalid address. Exchanging the $r$ and $j$ input fields, a permutation $\pi$, gives $`I_R=I_S\circ\pi`$.

Write $`H_0`$ for the previous left-swap function, with its four control bits. To specify the baseline for this comparison, the following are the earlier filters.

* The pure-literal control retains clauses removed by iterative pure-literal elimination when the control is on.
* The two affine controls suppress clauses on triples contributing a nonconstant affine equation over $`\mathbb F_2`$, or in an inconsistent component of those equations, respectively. Equations come from the assignments satisfying all clauses on the same three variable names.
* The pair-count control extracts distinct positive NAE triples. For each connected family of two to seven triples, and each whole component of at least two triples, let $m$ be its triple count, $v$ its number of variables, and $d$ the maximum number of triples containing any given pair. Test $2m\le d\lfloor v^2/4\rfloor$. A strict violation marks all clauses. Otherwise mark clauses on triples belonging to a tested family that attains equality. Turning the control on suppresses marked occurrences.

Here a positive NAE triple is a set of three distinct names whose local clauses forbid both constant assignments. Triples are connected if they can be joined by a chain of triples sharing a name.

For a swap $H$, define the two-biclique adjacency function by

```math
G_H((q,\ell),(y,r))=[\,\ell\oplus H(q)=r\,].
```

The right-side address $y$ is unused. Let $C$ be minimum circuit size over all binary Boolean gates with unrestricted fanout. Primary-input permutations preserve $C$.

**Gate lemma.** For the nonliteral, nonconstant swaps used here, $`C(G_H)=C(H)+2`$. Also, for a fresh input $h$, $C(H\land\neg h)=C(H)+1$.

**Proof.** One XOR and one equality gate give the first upper bound. One binary gate gives the second. Fixing an essential primary input removes at least one gate whenever the restriction still computes a nonconstant, nonliteral function. A gate fed by that input becomes constant or unary. Its unary operation can be absorbed into every consuming gate, or into the gate producing its other input if it was the output gate. Fixing $\ell=0$ and then $r=1$ recovers $H$ and removes two gates successively. Fixing $h=0$ recovers $H$ in the second claim. The swaps in the finite tests are nonzero tables with fewer than half their entries equal to one.


<a id="selection-weighted-pair-swap-rule--2-a-polynomial-time-swap-rule"></a>

#### 2. A polynomial-time swap rule

Fix a width $k\ge 3$. Work independently in each component of extracted positive NAE triples. Start each pair of distinct variables with domain $`\{0,1\}`$ for $`x_i\oplus x_j`$, where 1 means the pair crosses the cut. For each variable set $U$ of size two through $k$, let $`T_U`$ be the triples entirely inside $U$, and let $`w_{ij}(U)`$ count triples in $`T_U`$ containing the pair $`\{i,j\}`$. For any coloring $x$ of $U$,

```math
\sum_{\{i,j\}\subseteq U} w_{ij}(U)[x_i\ne x_j]
=2\,|\{t\in T_U : x\text{ is nonconstant on }t\}|.
```

1. Enumerate the colorings of each $U$. Keep those with cut weight $`2|T_U|`$ that respect the current pair domains.
2. For every pair in $U$, record which crossing states occur in these colorings. Intersect its current domain with the states allowed by **every** set containing the pair. Apply the intersections simultaneously.
3. Declare a conflict if any set has no surviving coloring or any pair domain empties. Otherwise repeat until the domains stop changing.
4. A conflict marks every clause in the formula. At a consistent fixed point, mark the clauses on extracted NAE triples that contain a pair reduced to one state. With a fresh address bit $h$, define $`H(q,h)=H_0(q)\land\neg(h\land M(q))`$, where $M(q)$ indicates a marked occurrence. Invalid addresses stay zero.

A satisfying assignment restricts to a surviving coloring on every set in every pass, by induction. Thus every reported conflict proves unsatisfiability. For fixed $k$ and $n$ names, a pass examines $O(n^k)$ sets with at most $2^k$ colorings each. At most $2\binom n2$ pair states can be deleted. The tests below use $k=7$.


<a id="selection-weighted-pair-swap-rule--3-nine-point-progression-certificate"></a>

#### 3. Nine-point progression certificate

Use all 16 triples $`\{a,a+s,a+2s\}`$ with $`s\gt 0`$ in $`\{1,\ldots,9\}`$. The following lists are complete, up to globally flipping both colors. Each word follows the displayed order of the points, with its first bit fixed to zero.

| Set of points, in order | Imported fact | Surviving words | Consequence |
|---|---|---|---|
| $1,3,4,5,6,7,9$ | None | 0011001, 0110011 | $`x_1\ne x_4`$ and $`x_6\ne x_9`$ |
| $1,2,3,4,5$ | $`x_1\ne x_4`$ | 00110, 01011 | $`x_2=x_5`$ |
| $2,5,6,7,8,9$ | $`x_6\ne x_9`$ | 011010, 010011 | $`x_2\ne x_5`$ |

The first pass supplies the two imported facts. The second removes both states for the pair $`\{2,5\}`$. All sets initially have a coloring. This certificate uses at most seven points at once. The underlying nine-point obstruction is also the classical equality $W(2;3)=9$. [Jungić, *An introduction of van der Waerden’s theorem (I)*, pp. 415–418](https://cms.math.ca/wp-content/uploads/2022/09/Wholeissue_48_7.pdf)

On these packed inputs every variable occurs with both signs, and each group on three names has at least six allowed assignments. A nonconstant affine equation would permit only four. The private NAE triples in $R$ are isolated, and $S$ has no extracted NAE triples. For every subfamily of at least two source triples, the earlier pair-count bound has slack at least two, as verified below. Consequently the old tables agree under $\pi$. The new control gives $`H_R=H_{0,R}\land\neg h`$, and $`H_S=H_{0,S}`$, independent of $h$. The gate lemma yields

```math
C(G_{H_R})=C(G_{H_S})+1.
```


<a id="selection-weighted-pair-swap-rule--4-an-equal-cost-ramsey-pair"></a>

#### 4. An equal-cost Ramsey pair

Use the 15 edges of the complete graph on six vertices as Boolean variables. Each of its 20 triangles contributes one NAE constraint on its three edges.

**Global obstruction.** Every pair of edge variables appearing together in a triangle has one common endpoint and weight one. At each vertex, partition its five incident edges between the two colors. At most $2\cdot3=6$ unordered pairs cross. Summing over the six vertices counts every weighted pair exactly once. The cut weight is at most 36, and coloring a six-cycle red and all other edges blue attains 36. Satisfying all triangles requires weight 40. This also proves that every coloring has at least two monochromatic triangles. [Goodman, *On Sets of Acquaintances and Strangers at any Party*](https://doi.org/10.1080/00029890.1959.11989408)

**Local flexibility lemma.** Let $U$ be any set of two through thirteen edge variables. For any two distinct $e,f\in U$, one locally satisfying coloring puts them on the same side, and another puts them on opposite sides.

**Proof.** At least two edges of $`K_6`$ are absent from $U$. Identifying the endpoints of a single missing edge can merge the images of $e$ and $f$ only if they are adjacent and the missing edge joins their two unshared endpoints. At most one choice has this defect. Choose another missing edge and identify its endpoints. This maps $U$ into $`K_5`$, takes every triangle of $U$ to a triangle, and keeps the images of $e$ and $f$ distinct. Color a five-cycle of $`K_5`$ red and its complementary five-cycle blue. Both colors are triangle-free. For either an incident or a disjoint pair of edges, a five-cycle can be chosen containing both, or containing exactly one. Pulling back these colorings gives the two required crossing states.

Hence the new rule reaches its fixed point without deleting any pair state, even at width thirteen. The previous pure and affine filters behave as in the progression pair. For every subfamily of at least two triangles the old density bound has slack at least one. This last finite check can use just the $2^{15}$ potential variable sets. Pair multiplicities are one, and taking all triangles induced on a given set of used variables maximizes the left side of the bound.

All swap controls therefore agree after exchanging the row and slot fields. The packed row formula is unsatisfiable and setting the private variables to false satisfies the column formula. The identity $`H_R=H_S\circ\pi`$ proves

```math
C(G_{H_R})=C(G_{H_S}).
```


<a id="selection-weighted-pair-swap-rule--5-counterexamples-at-every-fixed-width"></a>

#### 5. Counterexamples at every fixed width

**Theorem.** For every fixed $k\ge3$, the preceding width-$`k`$ rule, including the four earlier controls, admits a packed pair $R,S$ with opposite SAT answers and swap tables equal up to the input permutation $\pi$.

**Proof.** Choose a connected, non-two-colorable 3-uniform hypergraph of Berge girth greater than $`\max\{k,7\}`$. Such hypergraphs exist at arbitrarily large girth. One can take a non-two-colorable connected component of an example. A Berge cycle of length $j$ uses $j$ distinct vertices and $j$ distinct hyperedges in cyclic incidence order. [Axenovich and Karrer, *High girth hypergraphs with unavoidable monochromatic or rainbow edges*, Theorem 1](https://arxiv.org/abs/1607.06600)

Every induced family on at most $k$ variables has an acyclic incidence graph. Any prescribed colors on two vertices of a forest of triples extend to a satisfying coloring. If the vertices lie in the same tree, color the variable vertices on their unique incidence path, respecting the two prescriptions. Each triple on the path has a third vertex available to prevent a monochromatic triple. Extend along the remaining branches one triple at a time. If the vertices lie in different trees, extend from each independently. Consequently every pair retains both states on every set in the first pass, which is already a fixed point.

Every connected family of $2\le m\le7$ triples is also acyclic. Its incidence tree has $2m+1$ variable vertices, and its maximum pair multiplicity is one. The previous count is strictly slack since $`\lfloor(2m+1)^2/4\rfloor=m(m+1)\gt 2m`$. If necessary, attach triples at one original vertex, each with two new private vertices, until the whole connected component also has strict slack. Each attachment adds two vertices and one triple, preserves girth, and preserves unsatisfiability. Encoding each triple with both clause polarities prevents pure-literal and local affine flags. The separate private filler triples are isolated. Packing and transposing now gives the claimed identity and opposite SAT answers.


<a id="selection-weighted-pair-swap-rule--6-finite-verification"></a>

#### 6. Finite verification

The full-table comparisons used sparse supports, with all unlisted addresses equal to zero. In both pairs the column table was compared after applying $\pi$. The gate counts follow from restriction and permutation, so the verification requires no exhaustive circuit synthesis.

| Pair | Packed variables | Clauses per orientation | Addresses per swap table, all five controls | Ones in row / column | Differing addresses |
|---|---:|---:|---:|---:|---:|
| Nine-point progressions | 105 | 96 | 4,194,304 | 2,304 / 4,608 | 2,304, all at $h=1$ |
| Triangles of $`K_6`$ | 135 | 120 | 16,777,216 | 5,760 / 5,760 | 0 |

The embedded Python 3.10+ check reproduces the local certificate, both maximum cut weights, and the finite inequalities used for the earlier control. It also reconstructs both packed tables in row coordinates using the control values proved above. The local flexibility lemma supplies an independent proof for all 32,736 sets of two through thirteen Ramsey variables.

The finite checker is printed in the verification appendix.

<a id="selection-independentswapcutoffs"></a>

### 4.2  Two independent SAT decisions with identical weighted pair-swap circuit minima

Fix a width $k\ge3$. Take the weighted pair-propagation writer in *Weighted pair crossings in a two-biclique encoding of SAT*, including its pure-literal, two affine, and earlier pair-count controls. The source is an explicitly ordered list of three-literal clauses grouped into blocks of three, with a fixed global naming of variables. Invalid binary addresses are zero. For two SAT instances $A,B$, there is a deterministic polynomial-time construction of packed 3-CNFs $R,S$ such that

```math
R\in {\rm SAT}\ \Longleftrightarrow\ A\in {\rm SAT},\qquad
S\in {\rm SAT}\ \Longleftrightarrow\ B\in {\rm SAT},\qquad
C(G_{H_R})=C(G_{H_S}).
```

Here $C$ is ordinary unrestricted scalar circuit size over the full two-input Boolean basis. The tables are equal after permuting two pairs of primary-input bits. Consequently **any deterministic polynomial-time formula-dependent cutoff $s$ that makes this writer a SAT reduction implies $`\mathrm P=\mathrm{NP}`$**. The result applies even to cutoffs that inspect the whole formula, including its ordering. A second packing below permits canonical first-occurrence variable identifiers and sorting the literals of each clause by variable identifier. A global reordering of the clauses can change the permutation identity.


<a id="selection-independentswapcutoffs--a-hard-source-with-locally-flexible-pairs"></a>

#### A hard source with locally flexible pairs

Finite simple 3-uniform hypergraphs are encoded by distinct triples of distinct vertices. A proper 2-coloring avoids a monochromatic edge. We briefly give the source reduction so the distinctness and polarity requirements are explicit.

In the Fano plane on the seven nonzero vectors of $`\mathbb F_2^3`$, use the triples $`\{a,b,a+b\}`$. Every pair belongs to one line. If all seven triples were nonmonochromatic, they would contain fourteen crossing pairs. A cut on seven vertices has at most twelve crossing pairs. Delete one line $e$. Coloring its three vertices red and the complement blue satisfies the remaining lines, since each meets $e$ once. Every proper coloring of the remainder puts all three terminals of $e$ in the same color, and both monochromatic choices extend. This gives a distinct-name equality gadget on two named terminals by leaving the third fresh. To force $x\ne y$, make a fresh copy $x'$ equal to $x$ and add the triple $`\{x,x',y\}`$.

Represent each propositional variable by two opposite-colored names for its literals. Use a fresh variable for every literal occurrence and equate it to the corresponding name. Take a shared color $F$, normalized to zero by global complementation. For a source clause $a\lor b\lor c$, introduce two opposite names $z,z'$ and add $`\{a,b,z\},\{z',c,F\}`$. The two triples admit an extension exactly when $a,b,c,F$ are not all equal. Indeed $a=b$ forces $z=1-a$; for $a\ne b$ the second triple can always be satisfied by choosing $z$. This ordinary polynomial reduction from 3-SAT uses only three distinct names per triple, even when a source literal is repeated. Short restricted SAT clauses may repeat a literal to reach length three. Empty and already decided formulas have fixed yes/no encodings. Membership in NP is immediate.

Let $g\ge\max(k,7)$. Choose an inclusion-minimal non-2-colorable 3-uniform hypergraph $J$ of Berge girth greater than $g$, omitting isolated vertices. Non-2-colorable uniform hypergraphs of arbitrarily high girth exist. A quantitative independent proof follows below. Minimality gives connectedness and ensures that $D=J-e$ is colorable for every edge $e$. All three terminals of $e$ must be monochromatic in a coloring of $D$, and either common color extends. Distinct terminals have distance at least $g$ measured in traversed hyperedges of $D$. A shorter simple incidence path, closed by the removed edge, would give a cycle in $J$ with at most $g$ hyperedges. In particular the terminals are in the same component of $D$, since independently flipping a disconnected component containing some terminals would break their forced equality. [Axenovich and Karrer, Theorem 1](https://arxiv.org/abs/1607.06600)

Give each source variable a hub and each occurrence a fresh vertex. Each source triple becomes a triple of its own occurrences. Join each occurrence to its hub by a fresh copy of $D$ with those two terminals identified, leaving the third terminal private. This preserves colorability in both directions. Any Berge cycle wholly inside a gadget has length greater than $g$. In a simple cycle meeting a gadget and the outside, an excursion through the gadget enters and exits through its two distinct nonprivate terminals. That contributes at least $g$ hyperedges and the outside adds at least one. The occurrence triples alone are disjoint. Thus the entire output has girth greater than $g$.

In each connected component with $m$ triples, attach $m$ triples at one existing vertex, each with two new private vertices. These pendant edges preserve satisfiability and girth. They ensure the whole-component density test is strictly slack. Indeed the new component has $2m$ triples and at least $2m+3$ vertices, and $`\lfloor(2m+3)^2/4\rfloor=(m+1)(m+2)\gt 4m`$. The maximum pair multiplicity is one, by girth. For every connected family of $2\le h\le7$ triples, the incidence graph is a tree on $2h+1$ variable vertices and $h$ hyperedge vertices. Its test has slack $`h(h+1)-2h\gt 0`$.

For a variable set $U$ of size at most $k$, the induced triples are an incidence forest. An arbitrary prescription of colors on two vertices extends to a proper coloring. If both are in one component, follow their unique incidence path, assigning its variable vertices consistently with both prescriptions. Each triple on the path has a third available vertex to prevent monochromaticity. The remaining branches extend outward one triple at a time. Different components extend independently. Thus each local test retains both values of every pair, already on the first pass. The weighted equality in the propagation rule holds exactly when every induced triple is nonmonochromatic. No pair or clause is marked.


<a id="selection-independentswapcutoffs--combining-two-orientations"></a>

#### Combining two orientations

Build these high-girth, padded hypergraphs for $A,B$ separately. Convert each source triple into its positive and all-negative clauses. Pack each individual clause $`C=(c_1,c_2,c_3)`$ as

```math
P(C)=\begin{pmatrix}
c_1&c_2&c_3\\ u&v&w\\ \neg v&\neg w&\neg u
\end{pmatrix}
```

with three block-private names. Use disjoint alphabets throughout, except for the deliberate occurrences of source vertices. Form one list of blocks consisting of the $A$ blocks followed by the **transposes** of the $B$ blocks. Let $R$ read the rows of this list, and let $S$ read its columns. In row form the two private clauses are satisfied by a mixed coloring of $u,v,w$. In column form every clause is satisfied by setting the three private variables false, independently of its source literal. Thus the satisfiability of $R$ is exactly that of $A$, and that of $S$ exactly that of $B$.

All filters can be checked on the actual clauses.

* Every name occurs with both signs in either orientation, including every private name, so iterative pure-literal elimination removes no clause.
* A direct block contributes the source NAE and one isolated private NAE. Grouping all clauses with the same three names allows six assignments in either group. A transposed block has three different unordered pairs of private names; each of its three name groups therefore occurs once and allows seven assignments. Distinct blocks have distinct private names. Every local affine constraint derived this way would have to contain six or seven assignments in a nonconstant affine hyperplane of size four. There are no equations, hence no inconsistent equation components.
* The extracted positive NAE triples in each orientation are exactly the active source hypergraph and its disjoint private filler triples. Each filler forms a one-edge component. The active source has the strict small-family and whole-component inequalities proved above. The width-$`k`$ pass keeps both states of every pair. Thus both old pair marks and new marks are empty.

It follows for every setting of all five controls that the surviving signed occurrences of $R$ are those of $S$ after interchanging the clause and slot fields. Invalid rows have the same zero padding. In particular, if the pure control selects only removed occurrences, its selected set is empty in both orientations. The induced table permutation extends to the two-biclique adjacency table by fixing its remaining inputs, including both parity bits. This proves exact equality of the unrestricted minima under either convention for signed literals, using only an unsigned input permutation.

If $A$ is satisfiable and $B$ is unsatisfiable, any correct cutoff must satisfy $`s(R)\ge C(G_{H_R})=C(G_{H_S})\gt s(S)`$. The reverse holds if their statuses are exchanged. For each successive SAT variable apply the construction to the two restrictions and keep the branch with the larger cutoff. A tie can be broken arbitrarily. Starting with a satisfiable formula preserves satisfiability throughout; at the end verify the full assignment. Unsatisfiable inputs never pass verification. The polynomial-time procedure computes the two cutoffs without evaluating the minima or finding hypergraph colorings.

With randomized polynomial-time cutoffs, any usual bounded-error guarantee implies $\mathrm{NP}=\mathrm{RP}$. More generally, let the probability that a sampled cutoff is at least the true minimum be at least $`p_Y`$ on YES and at most $`p_N`$ on NO, for known constants $`p_Y\gt p_N`$. On each member of a mixed pair the table, and hence its common minimum $C$, is fixed. Draw $`O((p_Y-p_N)^{-2}\log(v+2))`$ independent cutoffs for each member, where $v$ is the number of SAT restriction steps. Keep as representative the $`\lceil(p_Y+p_N)m/2\rceil`$-th largest of the $m$ sampled cutoffs. Chernoff's inequality makes the YES representative at least $C$ and the NO representative below $C$ with joint probability $1-O(1/(v+1)^2)$, using a large enough constant. Comparing these two quantities selects a satisfiable child with high probability. Final witness verification gives one-sided error. Independent randomized primary-input renamings may be correlated with the sampled cutoff on each call if they preserve that formula's ordinary minimum.


<a id="selection-independentswapcutoffs--canonical-names-and-sorted-clauses"></a>

#### Canonical names and sorted clauses

The permutation identity can survive two common normalization steps. Give five common anchor names the first five identifiers $a\lt b\lt c\lt d\lt e$. Assign the next identifiers to *all* logical vertices in both source systems, then allocate six private names $`p_1\lt p_2\lt p_3\lt q_1\lt q_2\lt q_3`$ for each individual clause. In a data block put its three logical literals in increasing variable-identifier order on top. Put $`p_1,p_2,p_3`$ on the second row and $`q_1,q_2,q_3`$ on the third, all positive. Every row and column is sorted and contains distinct names. Just as before all private names true satisfy the two private rows in direct orientation, or all three columns in transposed orientation, for any logical assignment.

Prepend two symmetric header blocks per nonanchor name $v$, in increasing $`v`$-order. The first is

```math
\begin{pmatrix}
a&\neg b&c\cr
\neg b&d&\neg e\cr
c&\neg e&\neg v
\end{pmatrix};
```

in the second, reverse every anchor sign and retain $\neg v$. Both headers have three distinct names per clause. Each header is unchanged by transposition. Each clause contains a negative anchor under either orientation of the signs, so setting all five anchors false satisfies all headers independently of every other variable. The order of first appearance in either serialization is $`a,b,c,d,e,v_1,v_2,\ldots`$, precisely the assigned identifiers. Every literal position was already sorted by variable identifier. Both types of normalization therefore preserve the pair, in either order.

Each anchor occurs with both signs. The headers supply a negative sign for each private data name, which already occurs positively. Every logical variable also has both signs. The groups $`\{a,b,c\},\{b,d,e\},\{c,e,v\}`$ each allow six assignments; all their clause patterns contain both signs among their anchors, so none of the groups forbids a constant assignment. The data-block groups have six assignments on logical NAE triples and seven on each individual private or transposed clause. Thus the earlier affine and purity tests again do nothing. The only extracted NAE triples are the direct logical triples, on which the pair and density controls were already proved inert. Headers add only linearly many blocks. This construction retains a common clause-block order across both serializations.

If duplicate clauses are removed, give each nonanchor name $v$ its own five header anchors. Assign the six consecutive identifiers in header traversal order, ending in $v$, and process all logical names before all private data names. Relative order among data names is unchanged. Each header name triple is now confined to its two different sign patterns, while every data clause is distinct by the source hypergraph and the fresh private names. Both formulas already consist of distinct clauses.


<a id="selection-independentswapcutoffs--a-uniform-extension-to-slowly-increasing-width"></a>

#### A uniform extension to slowly increasing width

There is an absolute $`c\gt 0`$ for which the conclusion also holds when the prescribed integer width of an $`M`$-bit packed formula is at most $`\max(7,\lfloor c\log_2\log_2(M+4)\rfloor)`$. Each orientation can even use a different width within this bound. Both passes remain inert. Evaluating the general propagation rule at growing width may take quasipolynomial time. The SAT selector above only writes formulas and reads their proposed cutoffs.

For the uniform construction, take an integer $v\ge 8\cdot384^g$. Sample each triple independently with probability $384/v^2$. For $v\ge24$, each coloring has at least $v^3/48$ monochromatic potential triples, by balancing the two color classes. Its expected monochromatic edge count is at least $8v$. The lower-tail Chernoff bound and a union bound show that the probability some coloring has fewer than $4v$ monochromatic edges is at most $2^v e^{-v}$. For $2\le j\le g$, a Berge cycle is specified by at most $v^{2j}$ choices of its cyclically ordered intersection vertices and the third vertex of each distinct triple. Its expected count is at most $384^j$. The expected total is at most $2\cdot384^g$, so by Markov the probability of more than $v$ short cycles is at most $1/4$. An outcome satisfying both bounds exists. Remove one edge from each surviving short cycle. All colorings retain a monochromatic edge. Then delete superfluous edges to obtain $J$.

Let $n$ be the combined source SAT encoding length. For $`g=\max(7,\lfloor(\log_2\log_2(n+4))/(8\log_2 384)\rfloor)`$, take $v=\lceil8\cdot384^g\rceil$. Exhaustive deterministic search of the $2^{\binom v3}$ hypergraphs costs $2^{O(v^3)}$, including exhaustive coloring and polynomial incidence-girth testing. This is polynomial in $n$, since $v^3=O((\log n)^{3/8})$ at sufficiently large lengths. The bounded initial range uses a fixed finite gadget. The expanded packed length $M$ is polynomial in $n$, because there are polynomially many occurrences and the gadgets have polynomial size. Thus $\log\log(M+4)\le\log\log(n+4)+O(1)$. Taking $c$ sufficiently small gives the required width bound on the constructed instances.


<a id="selection-independentswapcutoffs--a-finite-equality-gadget-for-the-width-seven-writer"></a>

#### A finite equality gadget for the width-seven writer

There is a smaller alternative to finding a high-girth hypergraph when $3\le k\le13$. The triangle system of $`K_6`$ consists of twenty triples on its fifteen edge names. It has no proper 2-coloring. On any thirteen names, every pair of prescribed colors extends locally, and all subfamilies of at least two triples have strictly positive density slack. The accompanying checker verifies both properties. They pass to every subhypergraph of this triangle system.

Take an edge-minimal noncolorable subhypergraph, delete one triple, and use the resulting equality gadget. Use a chain of fourteen such gadgets for each link from a hub to an occurrence. Two adjacent pieces meet in a single terminal. Regard each individual equality gadget and each original occurrence triple as a piece. The incidence graph between pieces and shared names is the source incidence graph with each occurrence link subdivided into fourteen equality pieces. Any cycle among the pieces traverses a whole chain and contains more than thirteen shared names. Therefore a set of at most thirteen names meets pieces in a forest of incidences. In each piece any colors prescribed on at most two of these names extend locally. Glue along the unique path between the two prescribed names, then outward around the branches. This proves the same pair flexibility for the composed system.

Any family of at most seven triples occupies at most seven pieces, so its incidence pattern between occupied pieces is again acyclic. A piece contributing one triple attains the pair-count bound $2=\lfloor3^2/4\rfloor$. A piece contributing more has strict slack by the finite check. Across a one-name join of pieces with $a,b\ge3$ used names, $`\lfloor(a+b-1)^2/4\rfloor\gt \lfloor a^2/4\rfloor+\lfloor b^2/4\rfloor`$. The inequality holds at $a=b=3$, and its difference is nondecreasing in either variable. Thus every connected family of two to seven triples has strict slack. Pair multiplicities stay one. The same pendant padding handles whole components. This gives the full width-seven reduction using a concrete finite equality gadget.

Run **python check_dual_swap.py**. The Fano gadget has six triples and ten colorings. The triangle-system gadget found by deletion has eighteen triples and four colorings, with exactly the two monochromatic boundary tuples. The checker tests all 8,190 maximal-local-set/pair choices through width thirteen and all 32,768 vertex subsets for density. It also checks both opposite SAT directions on 756 signed occurrence entries, including local name grouping and private clause satisfiability. Two explicitly expanded chain examples have 1,514 triples with six extendible source colorings and 10,598 triples with none. It verifies pair multiplicities, the projected equality constraints, and all six full positive colorings. The proof supplies the unbounded instance construction.

<a id="selection-writerrigidity"></a>

### 4.3  Affine restrictions of the polynomial–Hadamard graph writer

For the writer in Chapter 5 of the Revision 5 monograph, the mask inputs span the unique half-dimensional subspace on whose every coset the output is affine. This rules out any affine equivalence mixing the field inputs with the mask inputs in the field argument. The proof applies to every labelling. A separate consequence extends the monograph's fixed relative margin obstruction to relative margins that shrink nearly as fast as the reciprocal of the graph order.



<a id="selection-writerrigidity--the-writer-and-its-scalar-projections"></a>

#### The writer and its scalar projections

Let $H$ be the double subdivision of a connected simple cubic graph on $n$ vertices. Then $n$ is even, $N=|V(H)|=4n$ is a multiple of eight, and each vertex of $H$ has degree two or three. Set $Q=2^r$ with $6N\le Q\lt 12N$, and use the monograph's fixed binary polynomial basis for $`F=\mathbb F_Q`$. Number the vertices from zero. Store the increasing list of neighbours of vertex $u$ as their labels plus one in slots $3u,3u+1,3u+2$, filling any unused third slot with zero. The resulting polynomial $`P(X)=\sum_{i\lt 3N}p_iX^i`$ determines $T(x,z)=\langle z,P(x)\rangle$, with $z$ a vector of $r$ binary coordinates. Since $Q/2$ and $3N$ are multiples of eight and $Q/2$ is a power of two while $3\mid3N$, we have $3N\le Q/2-8$. The smallest graph order gives $r\ge7$.


**Lemma 1.** 
For every nonzero binary linear functional $\ell$ on $F$, the Boolean algebraic degree of $\ell(P(x))$ equals $r-2$.



**Proof.** 
Let $e=Q/4-1$. The inequality $Q\lt 12N$ gives $e\lt 3N$, and $e\bmod3$ is zero or one. The corresponding neighbour slot is occupied, so $`p_e\ne0`$. In $`r`$-bit notation $e$ has two adjacent zero bits followed by $r-2$ ones. Its cyclic rotations form an orbit of length $r$. The only rotations with zero high bit are $e$ and $2e=Q/2-2$. The second lies above the coefficient range.

Write $`\ell(y)=\mathrm{Tr}_{F/\mathbb F_2}(\beta y)`$ with $\beta\ne0$. In the reduced univariate polynomial representing $\mathrm{Tr}(\beta P(x))$, each Frobenius square cyclically rotates the bits of each positive exponent modulo $Q-1$. The coefficient of $X^e$ is precisely $`\beta p_e`$, since $e$ is the sole supported exponent in its orbit. Every supported exponent of $P$ has binary weight at most $r-2$, and rotation preserves weight.

The Boolean degree of a function represented by a reduced univariate polynomial equals the maximum binary weight of an exponent with nonzero coefficient. For the upper bound, $x^i$ is a product of $\mathrm{wt}(i)$ binary-linear Frobenius powers. For the other direction expand coordinate functions as traces, hence as sums of Frobenius powers. A product of $d$ such factors has only exponents of binary weight at most $d$ after reduction. Cyclic binary carries can only reduce the number of summands. Uniqueness of polynomial representation with degree below $Q$ proves the result.
 ∎



**Lemma 2.** 
For every $`c\in F\setminus\{0\}`$ the image of $P(x+c)+P(x)$ has more than two elements.



**Proof.** 
The coefficient of $X^{e-1}$ in this difference is $`cp_e`$. Indeed, in characteristic two a term of exponent $i$ contributes only when the one bits of $e-1$ are a subset of the one bits of $i$, as follows from $`(1+X)^i=\prod_{j:i_j=1}(1+X^{2^j})`$. Below $3N$ the only such exponents are $e-1$ and $e$. The contribution of $e-1$ cancels. Thus the difference is nonconstant and has degree below $Q/2$. If its only values were $a,b$, the nonzero polynomial $(P(X+c)+P(X)-a)(P(X+c)+P(X)-b)$ of degree less than $Q$ would vanish at every field point.
 ∎



**Theorem 3.** 
Suppose $`W\subseteq F\times\mathbb F_2^r`$ is an $`r`$-dimensional binary linear subspace and $T$ restricts to an affine function on every coset of $W$. Then $`W=\{0\}\times\mathbb F_2^r`$.



**Proof.** 
The stated subspace has the property. Let $U$ be the field-coordinate projection of $W$, let $k=\dim U$, and identify $`V=W\cap(\{0\}\times\mathbb F_2^r)`$ with its $r-k$ dimensional space of masks. If $(c,d)\in W$ and $w\in V$, the second difference in directions $(c,d),(0,w)$ equals
```math
\langle w,P(x+c)+P(x)\rangle=0.
```
Hence $`q_w(x)=\langle w,P(x)\rangle`$ descends to the quotient $F/U$, with $r-k$ variables. An invertible binary linear change of variables preserves algebraic degree. By Lemma 1, every nonzero $w\in V$ has degree $r-2$. When $0\lt r-k\lt r-2$ this is impossible. For $k=2$ there are $r-2$ quotient variables. Their homogeneous forms of degree $r-2$ have dimension one. The map sending $w$ to the degree-$`r-2`$ part of $`q_w`$ is linear and injective by the same lemma, while $`\dim V=r-2\gt 1`$.

If $k=1$, for a nonzero $c\in U$ the image of $P(x+c)+P(x)$ lies in the one-dimensional space $V^\perp$. This contradicts Lemma 2. If $k=r$, write $W$ as the graph of a linear map $L$. For every $d$, both $\langle Lx+d,P(x)\rangle$ and $\langle Lx,P(x)\rangle$ are affine by hypothesis. Their sum $\langle d,P(x)\rangle$ contradicts Lemma 1 when $d\ne0$. Only $k=0$ remains.
 ∎



**Corollary 4.** 
Any invertible affine input change relating two such graph tables, even up to addition of an affine output function, has the form
```math
(x,z)\longmapsto(Ax+c,\;Bz+Cx+d)
```
with $A$ and $B$ invertible. In particular, a signed permutation of the ordinary primary inputs must preserve the two coordinate sets.



**Proof.** 
The linear part must carry the source mask subspace to another half-dimensional subspace with affine restrictions on all cosets. Theorem 3 identifies its image. Affine output additions preserve the hypothesis.
 ∎




<a id="selection-writerrigidity--the-paired-tables"></a>

#### The paired tables

Use the canonical switch on low labels $0,1,2,3$ in Chapter 5. Set $`A_0=[7]`$ and $`B_0=[3]`$, where brackets denote the monograph's binary coordinates. The transmitted vector difference is the polynomial
```math
D(X)=A_0(1+X^3)+B_0(X^6+X^9).
```
Write $`P_2=P_1+D`$. For every $c\in F$, there is no binary-linear map $L$ and constant $b\in F$ with $`P_2(x)=L(P_1(x+c))+b`$. To see this, represent $`L(y)=\sum_{j=0}^{r-1}a_j y^{2^j}`$. This representation exists for every binary-linear map since the displayed polynomials are distinct as functions and there are $Q^r$ maps. The translate $`P_1(X+c)`$ retains its coefficient $`p_e`$ at $e$: no proper bitwise superset of $e$ lies below $3N$. Its degree remains below $3N$. Thus on the doubling orbit of $e$, the right hand side has values $`a_j p_e^{2^j}`$ as its *coefficients*. On the left, only the exponent $e$ has a nonzero coefficient, still $`p_e`$ since $`e\gt 9`$. This forces $`a_0=1`$ and $`a_j=0`$ for $1\le j\lt r$. For $c=0$ we would have $D$ constant. For $c\ne0$ we would have $D(X+c)+D(X)=0$ on $F$, whereas its coefficient at $X^8$ is $`B_0c\ne0`$ and its degree is eight.

As a result, a signed permutation witnessing equivalence of the paired Boolean tables must include both a nonidentity permutation and a nonzero complementation of the field bits. Corollary 4 first separates the two coordinate groups; the preceding paragraph excludes the case without a field-bit permutation. Without a field-bit complementation the field argument fixes zero. There the two mask functions have respectively two and one essential bits, as their vectors are $`[3]`$ and $`[4]`$. Mask permutations, input complements and output complement preserve that count. This last exclusion concerns equivalence up to output complement, as used for ordinary circuit symmetries.

The correction itself has all $2r$ essential primary inputs. Every nonzero trace projection of $D$ has a nonzero coefficient at $X^9$, because the doubling orbit of exponent nine has full length for $r\ge7$ and is disjoint from the orbit of exponents three and six. All such projections are nonconstant. Every nonzero field shift has the nonzero difference calculated above, which some mask detects. The fan-in-two input count gives $C(\langle z,D(x)\rangle)\ge2r-1$. The zero-field-point count of $`D=(1+X^3)(A_0+B_0X^6)`$ is two for odd $r$. For even $r$ it is three or six according as $`A_0/B_0`$ is a noncube or cube. The two root sets are disjoint since $`A_0\ne B_0`$.


**Theorem 5.** 
The standalone correction has unrestricted full-basis gate complexity at least $2r+\lceil r/2\rceil-2$.



**Proof.** 
Its first difference in nonzero direction $a$ has the form $`D(x+a)+D(x)=c_a+L_a(x)`$, where
```math
L_a(X)=B_0aX^8+B_0a^2X^4+(A_0a+B_0a^4)X^2+(A_0a^2+B_0a^8)X.
```
This binary-linear map has kernel of size at most eight by its degree. For field directions $a,b$, their second difference has constant value $`v=L_a(b)`$. If $v\ne0$, choosing $z$ with $\langle z,v\rangle=1$ realizes an odd-weight square in these two directions. To obtain a parity square, choose $x$ at which neither $D(x+a)+D(x)$ nor $D(x+b)+D(x)$ belongs to $\langle v\rangle$. Each condition excludes at most $16$ points, fewer than $Q$ in total. Modulo $\langle v\rangle$ the two differences are nonzero. A functional exists taking value one on both; it lifts to a mask that vanishes on $v$. The two slopes are one and their mixed derivative is zero, which gives XOR or its complement. Flipping either choice of origin within a coordinate square preserves both tests.

Use the first branching endpoints in the repository's [affine pair test](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/main/McspLean/AffinePairTest.lean). In a live circuit, follow each primary input's unique consuming gate until reaching the output wire or a wire of fan-out at least two. If two such paths have the same endpoint, fix all other primaries and consider their first merge. The restricted output is a unary postprocessing of the fixed merge gate applied to separate unary preprocessings of the two primaries. An odd-weight square would require a nonlinear merge; a parity square would require an XOR-type merge. Hence a pair admitting both must have distinct endpoints.

If three coordinate field inputs shared an endpoint, their three independent directions would have $`L_a(b)=0`$ pairwise. By bilinearity and alternation this holds throughout their three-dimensional span $U$. For each nonzero $a\in U$, the monic polynomial $`L_a/(B_0a)`$ of degree eight vanishes on all eight elements of $U$. It therefore equals $`\prod_{u\in U}(X-u)`$, but its coefficient at $X^4$ is $a$, giving a contradiction for two distinct $a$. Thus at least $\lceil r/2\rceil$ endpoints are needed among the field inputs. At most one endpoint is the output. Every primary is essential and all live nonoutput wires have fan-out at least one. With $g$ live gates, the $2g$ input pins consequently number at least $(2r+g-1)+(\lceil r/2\rceil-1)$. This gives the claimed bound. It concerns computing the correction as a function; a particular circuit may share gates with a circuit for a graph table.
 ∎




<a id="selection-writerrigidity--excluding-every-signed-input-permutation-on-selectable-orders"></a>

#### Excluding every signed input permutation on selectable orders


**Theorem 6.** 
Suppose $r$ is odd and $Q/12\lt N\lt Q/8$. No signed permutation of the $2r$ inputs, even with an output complement, relates the canonically switched graph tables above. The two-formula construction in Chapter 5 can be padded to these orders in deterministic polynomial time.



**Proof.** 
The largest exponent in $`P_i`$ is at most $3N-1\lt 3Q/8-1$. Among all exponents below $3Q/8-1$, only $e=Q/4-1$ has binary weight $r-2$. Indeed, among numbers below $Q/2$ of that weight the smallest is $Q/4-1$ and the second smallest is $3Q/8-1$. Thus the degree-$`(r-2)`$ multilinear derivative of $`P_i`$ is just that of $`p_e x^e`$. The two graph polynomials have the same $`p_e\ne0`$.

Take any ordered binary basis $`u_1,\ldots,u_r`$ of $F$, with trace-dual basis $`v_1,\ldots,v_r`$. Let $`M_{ij}=u_j^{2^i}`$, with row indices $0\le i\lt r$. Its inverse has entries $`(M^{-1})_{ji}=v_j^{2^i}`$, by trace duality. Also $\det(M)=1$: it is nonzero and squaring cyclically permutes the rows in characteristic two. Applying the $r-2$ binary differences in directions $`u_1,\ldots,u_{r-2}`$ to $`x^e=\prod_{i=0}^{r-3}x^{2^i}`$ gives the minor of $M$ on those first columns and rows. Expanding the product gives its permanent, equal to its determinant. By the complementary-minor identity, that minor is the determinant of the last two rows and columns of $M^{-1}$, hence
```math
\bigl(ab^2+a^2b\bigr)^{2^{r-2}},\qquad a=v_{r-1},\quad b=v_r.
```
The vectors $a,b$ span the trace annihilator of $`\langle u_1,\ldots,u_{r-2}\rangle`$. Changing the basis of that two-dimensional space leaves $G(a,b)=ab^2+a^2b$ invariant.

By Corollary 4 any proposed signed permutation yields $`P_2(x)=B(P_1(Ax+c))`$ after comparison of mask coefficients. Here $A$ permutes the field-coordinate bits and $B$ is an invertible binary-linear map. Under $A$, the trace annihilator of a subspace transforms by $`L=(A^*)^{-1}`$, where $`A^*`$ denotes the trace adjoint. The derivative equation therefore implies $G(La,Lb)=S(G(a,b))$ for some invertible binary-linear $S$. The common scalar $`p_e`$ and the displayed Frobenius power have been absorbed into $S$. Every independent pair occurs from such a basis, and both sides vanish on dependent pairs.

We record why $L$ must be semilinear over the field. Write $`L(x)=\sum_i t_i x^{2^i}`$ with indices modulo $r$. In the reduced bivariate polynomial $S(G(x,y))$ only adjacent index pairs $(i,j)$ occur among $x^{2^i}y^{2^j}$. Comparing coefficients for distinct nonadjacent $i,j$ on the left gives
```math
t_i t_{j-1}^2=t_j t_{i-1}^2.
```
If the support of $`(t_i)`$ is nonempty and proper, take $i$ in the support with $i-1$ outside it. The identity forces every supported index to belong to $`\{i-2,i\}`$. If both were supported, applying the same argument at $i-2$ would force $`i\in\{i-4,i-2\}`$, impossible for $r\ge5$. If all indices are supported, all ratios $`t_i/t_{i-1}^2`$ are equal, because the graph joining nonadjacent positions of an $`r`$-cycle is connected for $r\ge5$. This gives $L(x)=tL(x)^2$ for some $t\ne0$ and all $x$, incompatible with invertibility. Therefore $L(x)=t x^{2^j}$. The trace adjoint and inverse of such a map have the same form, so $A(x)=s x^{2^k}$.

Let $\theta$ generate the specified polynomial basis and have multiplicative order $m$. Its degree is $r$, hence $`\mathrm{ord}_m(2)=r`$ and $m\ge r+1$. For odd $r$, the odd integer $m$ is at least $r+2$. Since $A$ permutes the basis elements, $s=\theta^u$ and the affine map $i\mapsto u+2^ki$ permutes $`I=\{0,\ldots,r-1\}`$ in $\mathbb Z/m$. In the ordered difference multiset of $I$, the most frequent nonzero differences are exactly $\pm1$, each occurring $r-1$ times. For $2\le d\le m-2$ the count is $`(r-d)_++(r-m+d)_+\le r-2`$, where $`x_+=\max(x,0)`$. Thus $2^k=\pm1$ modulo $m$. Odd order $r$ excludes $-1$. It follows that $k=0$ modulo $r$ and $u=0$ modulo $m$, since a proper cyclic interval has trivial translation stabilizer. Hence $A$ is the identity. The translation obstruction above rules out $`P_2(x)=B(P_1(x+c))`$.

For the padding, let $n$ and $t$ be the common core order and trial excess in the monograph construction before square-root padding. Choose a sufficiently large odd $r$ with $Q=2^r$ of order $(n+|t|+1)^2$ times a fixed sufficiently large constant. Consecutive odd choices of $r$ change $Q$ by a factor of four. Take $q=\lceil\sqrt{Q/10}\rceil$ and the positive block count $b=q-t$. The monograph's choice of neutral block count $\lceil(q^2-4(n+12b))/24\rceil$ is then nonnegative and yields $q^2\le N\lt q^2+24$. This places $N$ strictly between $Q/12$ and $Q/8$ at all sufficiently large scales and makes $Q$ the writer's actual field order. A fixed extra constant in the padding accommodates small inputs. All changes preserve the common budget and canonical switch.
 ∎


The theorem addresses the signed-permutation route to equal circuit minima. Further circuit identities may give equality between functions outside the same signed-permutation orbit. More generally, when $X$ stays fixed a mask bit permutation cannot equate any two distinct graph tables in this model. Comparing coefficients on the orbit of $e$ as above forces the mask map on values to be multiplication by $`p_{2,e}/p_{1,e}`$. A scalar map permuting a polynomial basis translates the proper exponent interval of that basis into itself, forcing the scalar to be one. Interpolation then identifies the labelled graphs.



<a id="selection-writerrigidity--a-shrinking-relative-margin"></a>

#### A shrinking relative margin

Assume the common-order pair construction, correction gate allowance $`D_N`$ (including the last XOR), and orbit count from Chapter 5. A deterministic polynomial-time cutoff on this writer with YES guarantee $`C_Y\le s_Y`$ and NO guarantee $`C_U\gt (1+\gamma_N)s_U`$, for $`\gamma_N\gt 0`$, implies $\mathrm{NP}=\mathrm{RP}$ whenever
```math
(1+1/\gamma_N)D_N\le N/8
```
for all sufficiently large constructed orders $N$. Indeed, if the NO side has the higher cutoff on a mixed pair, including a tie, then $`s_U\ge s_Y\ge C_Y\ge C_U-D_N`$. The NO promise gives $`C_U\lt (1+1/\gamma_N)D_N`$. Under a uniform synchronized permutation of labels $4,\ldots,N-1$, the NO minimum exceeds $N/8$ except with probability $2^{-\Omega(N\log N)}$ by the monograph's orbit count. Random shuffling is implementable in bounded polynomial time with negligible error by truncating rejection sampling, or by sorting independent random keys of sufficiently many bits and breaking ties deterministically.

At each variable of a SAT search retain the restriction with the larger cutoff. Use fresh synchronized shuffles and majority vote on mixed pairs, and verify the assignment at the end. When both children have the same satisfiability status the comparison cannot discard the only satisfiable child. Small orders can be decided by direct circuit enumeration at bounded arity. Repetition can make the cumulative probability of losing a satisfiable child less than $1/2$. This is one-sided since a false formula has no passing assignment. For example, a large constant times $(\log N)^2/N$ suffices with schoolbook multiplication, and $(\log N)^{1+\varepsilon}/N$ suffices for every fixed $`\varepsilon\gt 0`$ with the monograph's faster bound. The ordinary integer NO promise $`C_U\gt s_U`$ is still open for this writer. Excluding affine equivalences also leaves open the possibility of equal minima for other reasons.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Partial tables, total writers and unrestricted sharing, page 7](../03-partial-tables-and-writers/page-7.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 3 · [Page 2 →](page-2.md)

<!-- navigation:end -->
