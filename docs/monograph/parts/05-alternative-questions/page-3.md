<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 3 · [Quadratic varieties, finite witnesses and explicit extraction, page 1 →](../06-quadratic-varieties/page-1.md)

# Part 5. Alternative questions about hardness and exact synthesis

<!-- navigation:end -->

<a id="questions-liveregisters--minimizing-a-tree-when-old-signals-can-be-used-repeatedly"></a>

#### Minimizing a tree when old signals can be used repeatedly

Fix one transition and its at most $H=2^w$ register settings. In each setting, the required root function on $B$ is a complete truth table or one wildcard for the whole setting. For each subset $S\subseteq B$ and each complete root table $F$, compare the rows of $F$ on all assignments outside $S$. At a node with fresh variable set $S$ the possible requirement labels for that setting are

* a wildcard,
* one of the two constant functions, or
* if the rows have exactly two profiles, the canonical class indicator or its complement.

Choose the first profile by lexicographic order. A wildcard root setting can be ignored. There are at most $5^H$ vectors of requirement labels for any $S$.

Construct a finite grammar with one nonterminal $(S,\lambda)$ per subset and label vector. A fresh-variable terminal consumes its singleton and must satisfy the labels in every setting. A register terminal consumes no fresh variable and is evaluated at its given bit in every setting. Constants consume no fresh variable. A terminal or its complement must obey all labels simultaneously. Each terminal costs zero gates.

For a disjoint split $`S=S_1\sqcup S_2`$, try a binary gate and two child label vectors. Empty sides are allowed. In each setting and data assignment, every bit permitted by the left child and every bit permitted by the right child must give the parent value when the parent is constrained. A wildcard child permits either bit. Such a production costs one plus the two children's costs. The same tree structure and binary operations must serve every setting.

Soundness follows by induction on derivations. For completeness take any actual successful tree at one fixed setting. Label each constant subtree by its constant. For a nonconstant subtree, fix all data outside it. The dependence of the root on its bit is unary. If any outside assignment distinguishes the two bits, the subtree determines exactly two global row profiles. Label it by its actual function, one of the two class indicators. Label every other nonconstant subtree by wildcard. If a parent is constant, the actual ranges of both children are independently attainable on their disjoint sets of fresh bits, since register values are fixed. Every permitted child pair therefore yields that constant. If a parent is observable, its gate cannot be sensitive to an unobservable nonconstant child at any attainable sibling value, as such a sibling and a distinguishing outside assignment would observe the child. These labels give a valid production at every node, including nodes with no fresh data. Assign them in each setting to obtain a derivation for the entire tree.

Socket leaves may recur without bound. The grammar still has $M\le 2^{|B|}5^H$ nonterminals. In a minimum finite derivation no root-to-leaf path repeats the same nonterminal. Replacing the larger subtree by its proper descendant with the same requirement vector and fresh-variable subset saves at least one gate. Thus at most $M$ height-relaxation rounds recover the minimum. Initialize with terminals and in each round minimize each production using the previous round. Costs may be capped at $s+1$, allowing arithmetic polynomial in the binary length of $s$.

Give the outer graph's edge the resulting minimum local cost. A final edge reaches an accepting sink. Shortest paths with nonnegative weights, including zero-cost transfers, decide whether the sum of the tree costs fits $s$. Completeness follows by tracking a genuine program. Replacing its stages by minimum-cost witnesses for their transition labels maintains the path invariant even when some listed histories become unreachable. The soundness direction concatenates the accepting path's witnessed trees into an ordinary circuit with the demanded width and size.

There are $2^v$ subsets of data variables, at most $3^v$ prefix/block pairs, at most $3^{2^w}$ choices of row transitions per pair and history map, and $2^w$ choices of which registers to retain. The local grammar uses at most $3^{|B|}$ subset splits and $5^{3H}$ triples of requirement vectors. Each universal gate test scans at most $2^{|B|}$ data assignments and $H$ settings. These estimates, the height bound, and the outer vertex count give the claimed running time.


<a id="questions-liveregisters--application-to-a-proposed-unrestricted-reduction"></a>

#### Application to a proposed unrestricted reduction

Suppose a deterministic polynomial-time SAT reduction writes an ordinary truth table and cutoff. Assume that every YES output has some circuit within the cutoff with width bounded by a fixed $w$. On a NO output, soundness against all ordinary circuits excludes such a circuit. The algorithm above decides SAT in polynomial time. The same conclusion holds if $(w+1)2^w=O(\log N)$, with the register bound specified or guaranteed by the reduction and its constants. The cheapest circuit on a NO instance may use arbitrarily many live signals.

This extends the analysis of reduction architectures to some regimes of linear or larger gate excess. For example, maintain two bits $u,v$ for Hamming weight congruent to 1 or 2 modulo 3, initially zero. Export the next data bit $x$, then compute and export

```math
u'=(\neg x\land u)\lor(x\land\neg u\land\neg v),\qquad
v'=(\neg x\land v)\lor(x\land u).
```

The maximum retained set is $(u,v,x,u')$ before producing $v'$. Thereafter keep $(u',v')$. The final output is $\neg u\land\neg v$. This uses at most $7q+1$ binary gates and width four. Stockmeyer's unrestricted lower bound for this same function is $5q/2-O(1)$, so every circuit has excess at least $3q/2-O(1)$. This exhibits a bounded-width construction with unavoidable linear excess. [Stockmeyer, 1977](https://research.ibm.com/publications/on-the-combinational-complexity-of-certain-symmetric-boolean-functions)

For general ordinary circuits the supplied monograph gives the stronger excess-only bound $2^{O(s+e\log(v+s))}\mathrm{poly}(2^v)$, using enumeration up to input permutations and Luks's isomorphism algorithm. It is polynomial at $e=O(v/\log v)$. Cutting only donors gives $w\le e$, which explains the relationship between the two algorithms. Live-signal width can be small when $e$ is much larger, as the modulo example demonstrates. The missing step for unrestricted exact MCSP would be to handle arbitrary width without enumerating all register histories. Revision 5, §6

<a id="questions-quadraticinterfaces"></a>

### 5.12  Linear-size quadratic tables with large interfaces

For a simple graph $G$ on $n$ labelled variables write

```math
Q_G(x)=\bigoplus_{\{i,j\}\in E(G)}x_i x_j .
```

A cubic graph gives a $3n-1$ gate ordinary circuit. Use one binary AND per edge and XOR the resulting $3n/2$ bits. Every input is essential. On choosing an incident neighbor $j$, the derivative in $`x_i`$ equals one at the assignment $`x_j=1`$ with all other bits zero.


<a id="questions-quadraticinterfaces--a-limitation-of-enumerating-circuit-functions-up-to-symmetry"></a>

#### A limitation of enumerating circuit functions up to symmetry

**Proposition.** At $s=3n-1$, hence $e=s-(n-1)=2n$, there are $2^{\Omega(n\log n)}$ distinct equivalence classes of YES tables under input permutations, input complements and output complement, for $n=6m$.

Take three left and three right blocks of $m$ vertices. Independently choose a perfect matching between each of the nine left-right block pairs. Their union is a simple cubic graph and the labelled graph determines all nine matchings. This gives $(m!)^9$ labelled graphs and at least $(m!)^9/(6m)!$ graph isomorphism classes. Stirling's bounds give logarithm $`3m\log_2 m-O(m)`$.

For distinct indices $i,j$ the XOR of the four values of $`Q_G`$ on any coordinate $`(i,j)`$-square equals the adjacency bit $`[ij\in E(G)]`$. Complements of input and output bits preserve this value. An input permutation permutes the matrix's rows and columns together. Thus equivalence of the Boolean tables implies graph isomorphism. It follows that a synthesis algorithm that explicitly lists at least one representative of *every* YES orbit at this cutoff takes $2^{\Omega(e\log e)}$ time for these parameters. A target-dependent decision procedure can avoid enumerating those orbits.


<a id="questions-quadraticinterfaces--every-small-width-computation-has-a-balanced-cut-with-few-rows"></a>

#### Every small-width computation has a balanced cut with few rows

Consider the decomposition of LiveRegisters.md. Assume $n\ge2$ essential variables, and put $t=\lceil n/3\rceil$. In a sequence computing any target, choose the first tree whose completion takes the used prefix to at least $t$ variables. Let $P$ be all the previously used variables, with $p=|P|\lt t$. In this tree choose a minimal subtree with at least $t-p$ fresh variables, and let $S$ be those variables. A leaf gives $p+|S|=t$. At an internal node each child has fewer than $t-p$ fresh variables, so $p+|S|\le 2t-p-2\le\lfloor2n/3\rfloor$. In either case $A=P\cup S$ is balanced.

The complete residual table after fixing $A$ is determined by the at most $w$ old signal values and the selected subtree's single output bit. All previously used inputs can affect the remainder only through the old signals. All fresh variables in $S$ are read once inside that subtree. Thus at most $2^{w+1}$ different residual tables occur at the balanced cut, even if an intermediate tree has arbitrarily many gates. For any given complete table this necessary condition can be checked directly in polynomial time in its length, by scanning the table for each of the at most $2^n$ candidate subsets.

**Corollary.** If every balanced cut of $G$ has crossing adjacency matrix of binary rank at least $\rho$, every such program for $`Q_G`$ needs $w\ge \rho-1$, at any gate budget.

For a fixed assignment $a$ on $A$ the residual on $B=\bar A$ has the form

```math
Q_{G[B]}(y)\oplus (M^\mathsf T a)\cdot y\oplus Q_{G[A]}(a),
```

where $M$ is the crossing adjacency matrix. Distinct coefficient vectors $M^\mathsf T a$ give distinct residual tables regardless of the constant. There are $2^{\mathrm{rank}(M)}$ such vectors, which proves the claim.

In a crossing graph of maximum degree $d$, a greedy induced matching has at least $|\partial A|/(2d^2)$ edges. Selecting an edge $uv$ requires discarding only edges incident to a crossing neighbor of $u$ or $v$, at most $2d^2$ in total. The matching endpoints give an identity submatrix, hence this is also a lower bound on the binary rank. In a cubic Ramanujan graph the second Laplacian eigenvalue is at least $3-2\sqrt2$. Applying the Rayleigh quotient to the centered indicator of $A$ gives $|\partial A|\ge(3-2\sqrt2)|A|(1-|A|/n)$. At a balanced cut this is at least $2(3-2\sqrt2)n/9$. Infinite simple cubic examples exist. [Marcus, Spielman and Srivastava](https://annals.math.princeton.edu/2015/182-1/p07)

It follows that infinitely many scalar tables have ordinary circuits with $3n-1$ gates and need at least $(3-2\sqrt2)n/81-1$ live signals in every decomposition, even if its gate budget is increased. The donor cut of a minimum circuit gives width at most its excess, so the same argument directly implies the unrestricted size lower bound $`C(Q_G)\ge n+(3-2\sqrt2)n/81-2`$ for these graphs. Modulo three, by comparison, has a fixed-width construction and an unrestricted lower bound of $5n/2-O(1)$. The register criterion distinguishes two behaviors at linear circuit size.

<a id="questions-smallexcess"></a>

### 5.13  Reconstructing a small sharing pattern from observed slices

Let f be a total Boolean truth table. Remove inessential coordinates by
restriction, leaving p essential inputs. Constants have cost zero. In the
full binary basis, a circuit for p>0 needs at least p-1 gates. This note
gives an elementary decision method at threshold p-1+e for fixed e>=0.
Revision 5 already gives a better growing-e runtime using Luks's truth-table
isomorphism theorem. The contribution here is an observable-slice criterion
and an independent executable recognizer at e=1.

Trim a circuit to its output cone. Apart from a literal output the circuit
contains g binary gates and 2g input arcs. Every primary input and every
nonfinal gate has positive fanout. Hence the sum of fanout minus one over
those nodes equals g-p+1. If g<=p-1+e there are at most e shared nodes
and at most 2e uses of them. Count a repeated operand as two uses. Cut the
uses of all shared nodes into boundary sockets. The resulting private
read-once trees have disjoint sets of private primary inputs. Include a
shared primary as a singleton source supplying its named signal.

Inside a private tree with b>0 boundary leaves, mark the paths from the
leaves to the root. There are b-1 binary junctions in the marked subtree.
Between such junctions, sockets and root, a chain with its private side
branches is a read-once module H(U,z) on a fresh block U plus a single
through bit z. There are at most 2b-1 such chains. A tree with no sockets
is a zero-port read-once source. Thus the whole circuit has a skeleton of
at most 7e+1 elementary nodes, consisting of those modules, zero-port
sources and binary junctions; empty chains may be identities. The variable
blocks U of its modules are disjoint and partition the essential inputs.

Fix one such block U. For an exterior assignment y, the primary inputs in
U influence the remainder solely through the module output. Its through
bit P(y) is determined outside U. Some unary function A_y therefore gives

                  f(u,y) = A_y(H(u,P(y))).

Consequently the columns f(.,y) contain at most two different nonconstant
functions up to complement. Given the block, one can read those columns
directly from the complete truth table. For a zero-port source the bound
is one. For each through value b, if the rest can be sensitive to its
output at some exterior assignment with P(y)=b, the slice H(.,b) there
is a signed column. Constants are always included as candidates. If there
is only one observable through value, replace the other slice by that
same cofactor. If neither is observable, replace H by a constant. These
changes preserve all outputs for all assignments: contexts where the old
slice was unobserved had constant A_y. Taking a cofactor of a read-once
module and ignoring its port never increases size. Apply replacements
one module at a time to the current circuit. Global f is preserved at
each step and the previously chosen module tables stay fixed. Therefore
the finite lists suffice simultaneously. This sequential argument also
allows downstream sensitivity to change across substitutions.

Allowing constants and both signs of each column gives at most six
possibilities for each slice and at most 36 candidate ordered pairs for
a one-port module. Test the WHOLE function on (U,z) for read-once
realizability. Independent read-once tests on its two slices do not suffice.
For instance AND_3 and OR_3 are each read-once but cannot be the two
slices, even up to sign. The XOR of the two z-cofactors in a read-once
tree is itself read-once. Along the z-to-root path, sensitivity is the
conjunction of sensitizing predicates on disjoint off-path children,
with XOR-type gates always sensitive. AND_3 XOR OR_3 is NAE_3. Neither
polarity of NAE_3 is read-once: its complement has two support words at
distance three, contrary to the disjoint-block parity description in
rigidity/CodeSupportRigidity.md.

A polynomial-in-table-size read-once test is elementary. Strip dummy
variables and try all proper bipartitions of the essential variables
into the two root children. A valid split into nonconstant children
needs exactly two row types and exactly two column types. The class
indicator on each side is a possible child. The induced two-by-two
table supplies the binary root operation. Each class indicator, up to
sign, occurs as a cofactor of the original table because the parent
operation depends on both inputs. Memoizing restrictions (and a sign)
therefore visits at most twice 3^d tables on d original variables,
with 2^{O(d)} work per call. A read-once function on d' essential inputs
has cost max(0,d'-1); an optimal witness uses no inessential leaves.

Enumerate the typed, topologically ordered skeletons, the partition of
the p variables into labeled blocks, and the feasible module tables.
Reassemble each candidate, check its gate count and compare it to the
entire truth table. Signs can be absorbed into gate types and constants
simplified. For the skeleton of a witnessing circuit the replacements
do not increase its budget. With e fixed this is deterministic polynomial
time in 2^p. A coarse time bound is

      (O(e+1))^p  2^{O((e+1) log(e+2))}  poly(2^p).

At e=1, there is at most one fanout-two node. Its value H0(U0) feeds two
disjoint arms H1(U1,z), H2(U2,z). Their first reunion is one binary gate
and a last one-port module H3(U3,z) reaches the output. The executable
recognizer uses this exact form, tests read-once circuits directly, and
returns the minimum if it is within the budget. The independent exhaustive
oracle enumerates available Boolean functions of ordinary straight-line
circuits up to that gate count. See its replay log for direct versus
orbit-assisted coverage.

Related primary sources
Revision 5, section on exact synthesis
Supplied Revision 5 monograph (archived in Part 1)
Luks, Hypergraph isomorphism and structural equivalence of Boolean functions
https://doi.org/10.1145/301250.301427

<a id="questions-codesupportrigidity"></a>

### 5.14  Sharing in a scalar circuit whose support has no cube edges

For a fully specified scalar truth table `f` on `p≥1` bits, write `S={x:f(x)=1}`. Suppose `S` is nonempty and contains no two points at Hamming distance one. Every input is essential. If an unrestricted full-basis circuit has `p−1+e` gates, then **`S` is a disjoint union of at most `2^e` affine subspaces, each described by one parity condition on every block of a partition of the coordinates**. This yields an exactly attainable lower bound for the graph indicator of a linear map, and an obstruction to reading a multi-output sharing cost from a scalar table. The gate model allows all sixteen binary operations, unrestricted reuse, and signed or constant output. [MCSP circuit and cost definitions](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L151-L169)


<a id="questions-codesupportrigidity--proof-of-the-structural-bound"></a>

#### Proof of the structural bound

First consider a read-once formula on all its essential variables. A leaf's nonempty edge-free support fixes its one bit. At an internal gate the two nonconstant children depend on disjoint nonempty variable sets. Constant and unary gates may be simplified first. Each essential binary operation is XOR up to polarity, or has a unique exceptional corner in its two-by-two truth table.

* If the gate accepts one corner, its support is the Cartesian product of two nonempty child level sets. Both must be edge-free. Apply induction to the child predicates for those respective levels and take the union of their coordinate partitions.
* If it accepts three corners, some fixed level of one child accepts both levels of the other. An entire nontrivial subcube then lies in the support, contradicting edge-freeness.
* At an XOR-type gate, each level of either child extends to acceptance by fixing a suitable assignment to the other child. An unchanged child value on a cube edge would therefore give an edge in the full support. Each child flips on every single-bit flip. Following any path from the zero word shows that this child is the parity of its inputs up to a constant. The gate gives one parity condition on the whole block.

Conversely, an indicator defined by one parity per disjoint nonempty block uses exactly `p−1` gates. Within each block a parity uses `|B|−1` XOR gates, and the block predicates use another `#blocks−1` gates for their conjunction. Signs may be absorbed into the operations. Essentiality gives the matching lower bound.

For a circuit, trim it to the output's dependency cone. If the output is a single literal, the assertion follows directly. With `g` remaining gates, every primary input and non-output gate has positive outdegree, counting two uses in the same gate as two arcs. There are `2g` input arcs and `p+g−1` non-output nodes. Thus the sum of `outdegree−1` over those nodes is `g−p+1≤e`. At most `e` distinct nodes have outdegree at least two.

Fix one bit for each of these shared nodes. Starting at the output and at each shared gate, trace backwards, stopping at the fixed value whenever a shared node is encountered as an operand. At a shared gate's own root impose the specified output value of that gate. At the overall root impose output one. The private input variables of these formulas are disjoint because every uncut node has at most one outgoing arc. A shared primary input gets its own singleton condition fixing its value. For a fixed choice of shared bits, acceptance is the product of these read-once predicates on disjoint variable sets. The root equations ensure by induction over the original circuit that these are exactly the accepting inputs with that shared-bit pattern. The cells from distinct patterns are disjoint. In each nonempty cell, every private variable must remain essential in its factor, since an unused variable would create a cube edge. Each factor has edge-free support, so the read-once result applies to its accepting or rejecting level as prescribed. This gives the claimed partition bound.


<a id="questions-codesupportrigidity--a-computable-lower-bound-and-its-exact-values-on-permutation-graphs"></a>

#### A computable lower bound, and its exact values on permutation graphs

Give the points of `S` an edge when their Hamming distance is two. A partition-parity cell is connected in this graph. Inside each block, any even-sized difference between two words can be eliminated two coordinates at a time. If `S` has `k` connected components, **`C(f)≥p−1+⌈log₂ k⌉`**. The quantity `k` can be computed directly from the table by traversing all two-bit flips. In particular, if the support is a code of minimum distance at least three, then `k=|S|`.

The same proof permits `q` further globally essential payload variables. If at one fixed payload value the selector support on `p` bits is nonempty, edge-free and has `k` distance-two components, the full circuit has size at least `p+q−1+⌈log₂ k⌉`, assuming all `p+q` variables are essential. Cut the full circuit at its shared nodes first and then substitute the fixed payload into each private read-once predicate. Each remaining nonempty selector cell has the same parity-partition description. The other payload slices need satisfy no edge condition.

Let `S={z:Hz=b}` be a nonempty affine binary code, with no zero column in `H`. Write `r=rank H` and let `t` be the number of distinct columns. The vectors `eᵢ+eⱼ` in the kernel are exactly the pairs of equal columns. Their span is the direct sum of the even-parity subspaces on the equal-column classes and has dimension `p−t`. The distance-two components are cosets of this span in `S`, so there are exactly `2^(t−r)`. This proves

```text
C([Hz=b]) ≥ p−1+t−r.
```

For any permutation `π` of `d`-bit strings, consider its scalar incidence table `Fπ(a,b)=[b=π(a)]`. In a partition-parity cell of this graph, a block can contain at most one row-coordinate and at most one column-coordinate. Flipping two same-side coordinates in one block would violate injectivity of the projection to the other side. Hence the cells are signed-coordinate bijections between axis-aligned faces. In particular, **`C(Fπ)=2d−1` if and only if `π` permutes the coordinates and possibly flips individual bits**. With no sharing there is one cell whose domain and image must both be the full cube.

For an invertible binary matrix `A`, apply the code bound to `H=[A | I]`. Its rank is `d`, and its distinct columns are the `d` units together with each nonunit column of `A`. Thus

```text
C([b=Aa]) ≥ 2d−1 + #{nonunit columns of A}.
```

For every `d≥3`, this gives **every exact cost from `2d−1` through `3d−1`** on permutation-incidence tables. For `0≤j≤d−1`, apply the in-place XOR updates `aᵢ₊₁ ← aᵢ₊₁ ⊕ aᵢ`, in the order `i=1,…,j`. Each update is one new circuit wire, with earlier wires available. Exactly the first `j` columns of the resulting invertible map are nonunit. To realize `j=d`, follow the `d−1` path updates by `a₁ ← a₁ ⊕ a_d`. Column one then appears in outputs two through `d`, and each other column appears in output one and at least one other output. These maps have a `j`-gate linear implementation. Testing their outputs against `b` costs `d` XNOR and `d−1` AND gates, attaining the scalar lower bound.

Every one of these tables is a permutation matrix after indexing rows by `a` and columns by `b`. It has rank `2^d` over every field, Boolean rank `2^d`, and minimum Set Basis size `2^d` for its row family. Every row is a different singleton, so a basis whose unions give every row must contain all the singletons. These quantities are identical throughout the scalar cost spectrum.


<a id="questions-codesupportrigidity--what-happens-with-large-data-payloads"></a>

#### What happens with large data payloads

Use the last permutation above, whose graph has distance at least three. At row `(a,Aa)`, put the payload `h(z⊕a)` on `d` data bits `z`. Set all other rows to zero. The resulting total table has `2^(3d)` bits, polynomial in the number of indicated rows. Its scalar circuit size is at most **`C(h)+4d`**. The exact graph test costs `3d−1`, the data translation costs `d` XORs, and one AND gates the payload by the graph test.

For each sufficiently large `d` there is an `h` of size `Θ(2^d/d)` whose `2^d` translates are all distinct up to complement. For a fixed nonzero shift and fixed output polarity, the condition of equality with that shifted signed function leaves `2^(d−1)` free truth bits. Such functions number at most `2(2^d−1)·2^(2^(d−1))` over all shifts. Write `L=2^d` and `G=floor(L/(8d))`. For large `d`, one can describe a circuit padded to `G` slots, including its signed or constant output, with at most `(2d+4)G+d+1≤7L/8` bits. Each operand uses at most `d` index bits because `d+G+1≤L`. The two bad sets together therefore miss a function, even among the at least `2^L/(L+1)` balanced tables. The universal synthesis upper bound gives the other direction. Translations preserve the exact size because input complements can be absorbed into adjacent truth tables. Each of the `2^d` selected row functions is hard. Naming them all on common data inputs needs at least `2^d` distinct internal gates, one per output up to polarity. Yet the scalar table costs `O(2^d/d)`. This is an existential test of the inference from row properties. [Related circuit counting theorem](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L1828-L1842) · [Lupanov's synthesis bound](https://radiophysics.unn.ru/issues/1958/1/120)

There is also a baseline lower bound for that scalar table. Fix the `2d` selector bits successively to any marked row `s`. At each stage every still-unfixed selector bit is essential because `s` and its single-bit neighbor can be completed with the same payload accepted at `s`, and that neighbor is blank. Fixing such an essential bit eliminates at least one gate while leaving a nonconstant cofactor: one of its readers becomes constant or unary and is absorbed. The resulting circuit computes a translate of `h`. Thus the scalar size is between `C(h)+2d` and `C(h)+4d`. The distance-two section bound above independently gives `4d−2` for balanced `h`, since each fixed data word leaves `2^(d−1)` isolated marked selectors.

The distinction matters for a proposed SAT reduction. Shortest linear straight-line programs are NP-hard for joint linear outputs. Total multi-output circuit minimization has a randomized many-one NP-hardness theorem for unrestricted gates. A direct scalarization still needs an argument charging the requested sharing in every scalar circuit. Even distance-three addressing, maximum incidence rank, and pairwise distinct, individually hard row functions permit the gap above. Conversely, the support bound itself contributes at most `p` extra gates because there are only `2^p` points. It does not supply that large-budget soundness theorem. [Boyar, Matthews and Peralta](https://www.nist.gov/publications/shortest-linear-straight-line-program-computing-linear-forms) · [Ilango, Loff and Oliveira](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2020.22)


<a id="questions-codesupportrigidity--finite-verification"></a>

#### Finite verification

`check_code_rigidity.py` exhausts all read-once truth tables up to five inputs and compares their edge-free supports with the predicted parity partitions. It finds respectively **2, 6, 22, 94 and 454** nonempty examples. Independent unrestricted enumeration finds **150** four-input edge-free tables of size at most four, all unions of at most two disjoint parity cells. The two-point set `{0000,1111}` is such a union and has no four-gate circuit, showing that a small partition is only a necessary condition. Its five-gate circuit tests the three equalities to the first bit and conjoins them. The script also checks the component formula for every invertible three-bit binary matrix and the tight permutation constructions for `3≤d≤7`. The statements for larger arities follow from the proofs.

<a id="questions-socketdistance"></a>

### 5.15  Charging shared wires by the minimum distance of a code

The support-partition argument in `CodeSupportRigidity.md` has a quantitative refinement. Suppose the nonempty support `S` of an unrestricted scalar circuit on `p` bits has minimum distance `δ≥3` and at least two words. Trim the circuit to its output cone, let its gate count be `p−1+e`, and let `k` be the number of primary or gate nodes with fanout at least two. Each accepting input has a unique pattern of `k` shared bits, since every accepting cell is a singleton. One can bound how far two decoded words are allowed to move when their patterns differ.

**Unique assignments in a read-once tree.** Divide the leaves of a read-once Boolean formula into private variables and fixed boundary bits. At two boundary settings `u,v`, require respective root values `b,c`. Suppose the first condition has the unique private assignment `x` and the second the unique private assignment `y`. Then

```text
dist(x,y) ≤ dist(u,v) + [b ≠ c].
```

For a private leaf, the input equals the required root bit up to a fixed polarity. For a subtree with no private leaves the left side is zero. For an internal gate with private variables in *both* subtrees, each child must be nonconstant as a function of its private variables under either boundary setting. Otherwise the private variables of that child could vary in the accepted assignment. The two child values range independently over the four corners. A unique solution forces the required root level to be attained at a unique corner. A binary truth table has at most one such level, so the required corner is the same under both settings. Apply induction to each child with its fixed corner value and add the inequalities. If only one child has private variables, its required output can change only when the root value changes or the other child's value changes. A change in the latter consumes at least one changed boundary bit in that child's disjoint subtree. Induction gives the desired inequality.

**Weighted distance for the circuit.** For feasible shared patterns `σ,τ`, write `xσ,xτ` for their unique accepting inputs and `fᵥ` for the fanout of shared node `v`, counting multiplicity. Cut the circuit into the private trees as in the support-partition proof. In every nonempty cell each private factor has a unique solution. A changed shared value contributes one boundary bit at each of its `fᵥ` uses. It contributes one further bit as the required root of its own private tree if it is a shared gate, or as a changed primary input if it is a shared primary. The designated output is fixed at one. The tree lemma summed over the factors proves

```text
dist(xσ,xτ) ≤ ∑_{v: σᵥ ≠ τᵥ} (fᵥ+1).
```

If `|S|=2^a` and `e=a`, then `k=a`, all `2^a` patterns are feasible, and every shared node has fanout two. Two patterns differing in a single bit then give distinct support words at distance at most three. In particular `δ≥4` forces `e≥a+1`.

For a stronger bound, let `l` be the number of shared nodes of fanout exactly two. The number of remaining shared nodes is at most `e−k`, since `e=Σ_v(fᵥ−1)`. Thus `l≥max(0,2k−e)`. When the remaining shared bits are held fixed, feasible patterns form a binary code on `l` bits of minimum distance at least `⌈δ/3⌉`. Disjoint Hamming balls on those bits give

```text
|S| · ∑_{j=0}^{floor((δ−1)/6)} binomial(l,j) ≤ 2^k.
```

Indeed each fixed class has at most `2^l` divided by this ball size many words, and there are `2^(k−l)` such classes. If `|S|=2^a` and `δ≥7`, write `e=a+s`. The ball contains at least `1+l` words, and `k≥a`. Consequently `2^s+s≥a+1`. This additional gate requirement grows logarithmically with `a`.

**A fully specified example.** Over the binary field multiply every polynomial of degree below 12 by `x¹¹+x⁹+x⁷+x⁶+x⁵+x+1`. Write the 23 coefficient bits and append their parity. The resulting 4,096 words form a linear code on 24 coordinates. Checking the 4,096 messages gives weight distribution `1,759,2576,759,1` at weights `0,8,12,16,24`. Each projection to either consecutive half of 12 bits is bijective. Its scalar indicator is therefore an incidence table for a 12-bit linear permutation, has distance eight, and needs **at least 39 full-basis gates**. Indeed `a=12`, and `2^s+s≥13` first holds at `s=4`. Cartesian products give explicit examples on `24j` bits with `a=12j` and the same minimum distance.

`check_socket_distance.py` checks the finite code by enumerating its messages. It also independently tests the tree lemma for every all-essential read-once truth table on up to five leaves, enumerating private assignments to every initial segment of variables, boundary assignments, and both required root bits. Symmetry of the complete truth-table list covers other choices of private coordinates. On five leaves it checked 4,797,696 pairs. The circuit and sphere bounds above are mathematical proofs for arbitrary sizes.

<a id="questions-quadratic-circuit-lower-bounds"></a>

### 5.16  From quadratic truth tables to a graph deletion bound

Let $C(f)$ count ordinary two-input Boolean gates with arbitrary truth tables, one scalar output, and free constants and polarity. A quadratic Boolean function has a unique multilinear polynomial over $`\mathbb F_2`$. Put an edge $ij$ in its graph $`G_f`$ when the coefficient of $`x_i x_j`$ is one. Isolated vertices may have nonzero linear coefficients. Let $p$ be the number of essential variables.


<a id="questions-quadratic-circuit-lower-bounds--the-graph-bound"></a>

#### The graph bound

On the current induced graph use the following moves until it is empty.

* Delete isolated vertices or whole connected components isomorphic to $`K_{a,b}`$, with $a,b\ge1$, for free.
* Delete a nonempty independent set whose vertices have identical open neighborhoods for cost one. Singletons qualify. Recompute neighborhoods after each move.

Let $D(G)$ be the minimum cost. For every nonconstant quadratic $f$,

```math
C(f)\ \ge\ p-1+D(G_f).
```

**Circuit excess.** Fix dummy inputs and simplify constant/unary gates, equal operands, and gates outside the output cone. A minimum circuit can therefore have exactly its $p$ essential inputs as sources and binary gates depending on both operands. The connected underlying undirected multigraph has $p+g$ vertices and $2g$ edges. Its cycle rank is $e=g-p+1$.

Specializing inputs and simplifying cannot increase this rank. A unary gate is removed by contracting the edge from its surviving operand and dropping its other edge. A constant signal can be replaced by a separate constant leaf at each use. Splitting in this way, deleting unused vertices and fixing newly inessential inputs cannot create a cycle. Signed wires account for negations during contraction. A circuit for a single literal has rank zero. When specialization yields a constant, the resulting interaction graph is empty after isolated vertices are removed.

**The tree case.** If $e=0$, the circuit is read-once, including at its inputs. At an affine gate with two genuine operands the interaction graph is a disjoint union. At a nonlinear gate with disjoint nonconstant operands $A,B$, the output is $AB+uA+vB+w$. Its degree is exactly $\deg A+\deg B$, since a top mixed term survives. If the output has degree at most two, both operands are affine and their interaction graph at this node is a complete bipartite graph on their two essential supports. Applying these facts down the tree proves $`D(G_f)=0`$. Arbitrary linear terms can affect the converse. For a homogeneous quadratic the converse holds by computing the two parities of each biclique, multiplying, then XORing the components. For a nonconstant affine function the graph has no edges, and the parity of its $p$ essential inputs costs exactly $p-1$.

**The shared case.** Choose a first vertex $z$ of fan-out at least two in topological order. Its entire input cone is a read-once tree $H$ on a nonempty block $U$. All wires carrying information from $U$ to the rest pass through $z$. The tree computes a nonconstant function depending on every input in $U$, because its children have disjoint supports and all gates genuinely depend on each child. A shared primary input is included by taking $`U=\{i\}`$ and $`H(x_i)=x_i`$. Writing $y$ for the other inputs gives the identity

```math
f(u,y)=A(y)+H(u)B(y).
```

It follows by expanding the one-bit function of the wire $z$. If $B$ is nonconstant, the highest mixed term has degree $\deg H+\deg B$ and cannot cancel with $A$. Because the output is quadratic, $H$ and $B$ are affine. Every variable of $U$ occurs in $H$, so $`G_f[U]`$ has no edges and all its vertices have the same outside neighbors. The whole block can be deleted at cost one. If $B=1$, no edge crosses $U$ and $H$ is a read-once quadratic. All its graph components, determined solely by its quadratic terms, can be deleted for free even when $H$ has linear terms. The case $B=0$ is excluded by essentiality of $U$.

Fix $U$ to zero. This destroys at least one cycle. Indeed two different outgoing wires at $z$ have forward paths to the output. Until their first common vertex the paths form an undirected cycle containing a removed outgoing wire. Deleting the outgoing wires, then adding independent constant leaves at their former uses, decreases the rank by at least one. Further simplifications and pruning can only decrease it. The graph of the polynomial left over is $`G_f-U`$, up to newly inessential isolated vertices. If it is nonconstant, choose the resulting normalized circuit on exactly its essential variables by fixing any additional dummies to zero. Induction on $e$ proves the bound. If the restriction is constant then $`D(G_f-U)=0`$ directly, which finishes that branch.


<a id="questions-quadratic-circuit-lower-bounds--keeping-the-linear-coefficients"></a>

#### Keeping the linear coefficients

Color each vertex $i$ by the coefficient $`\ell_i`$ of its linear monomial. Define $`D_\ell(G)`$ by imposing two extra conditions on the same moves. A free biclique must be monochromatic on each side, with the two sides allowed different colors. Isolated vertices of either color remain free. A paid group must have one common color. Then

```math
C(f)\ge p-1+D_\ell(G_f)\ge p-1+D(G_f).
```

In a read-once formula, a nonlinear node with quadratic output has affine parities as its two children. The gate polynomial $AB+uA+vB+w$ therefore gives identical linear coefficients to every member of each side, even with input and output polarities. At an XOR root the graph is a disjoint union, and the same argument applies recursively, including any isolated linear variable. Thus a read-once quadratic permits only free colored components. Conversely a biclique with sides $S,T$ and common linear coefficients $a,b$ on those sides has polynomial $`P_SP_T+aP_S+bP_T+c`$ on its variables, where $P$ denotes parity. This is one binary gate on the two parities, with its constant adjustable at the output. Compute all components and XOR them with the isolated essential literals. It follows that **$`C(f)=p-1`$ exactly when $`D_\ell(G_f)=0`$** for every nonconstant quadratic.

For the induction step, in the case $B=1$ the discarded read-once components meet the colored free rule. In the nonconstant case write $`H=h_0+\sum_{i\in U}x_i`$. Each linear coefficient on $U$ equals $B(0)$, so the paid deletion meets the common-color rule. The all-zero restriction changes none of the surviving linear coefficients. This proves the stronger bound and also gives its polynomial-time refuter by the same specialization algorithm below.


<a id="questions-quadratic-circuit-lower-bounds--exact-values-and-local-certificates"></a>

#### Exact values and local certificates

For $k\ge1$, take the XOR of $k$ disjoint copies of the path polynomial $ab+bc+cd$. One copy costs four gates by computing $b(a+c)+cd$. Hence the XOR costs at most $5k-1$. Each untouched four-vertex path requires a paid move. A single group of equal-neighborhood vertices can touch at most one untouched path because those neighborhoods are nonempty and disjoint across components. One vertex deletion per path suffices, so $D=k$. This proves the exact unrestricted scalar gate count $5k-1$ on $4k$ essential inputs. Rank-four quadratics already separate in this metric. A two-edge matching on four variables has the same polar rank and costs three gates.

For the complete graph $`K_n`$ with $n\ge2$, the lower bound gives $2n-3$. No two surviving vertices are independent, so each paid deletion removes a singleton until the last edge becomes free. The classical quadratic studied by Kloss and Malyshev in 1965 has this interaction graph. [Historical statement and circuit basis](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/)

For $k\ge1$, the XOR of $k$ independent three-input multiplexers costs exactly $4k-1$ gates on $3k$ essential inputs. A mux $m(a,b,c)=b+a(b+c)$ has a three-vertex star as its graph, with unequal linear coefficients on the two leaves. Each untouched star requires a paid colored deletion, and one paid move cannot meet two untouched stars. Deleting one leaf per star makes the rest free, so $`D_\ell=k`$. Three gates per mux and $k-1$ XORs attain the bound. Here the uncolored distance is zero.

The bound also applies to general total functions through coordinate restrictions. If $F$ has $p$ essential variables and a nonconstant restriction $q$ has $r$ essential variables, the cycle-rank minor argument gives $C(F)-p+1\ge C(q)-r+1$. In particular, one quadratic face certifies $`C(F)\ge p-1+D_\ell(G_q)`$, whatever higher-degree terms occur off that face.


<a id="questions-quadratic-circuit-lower-bounds--constructive-form"></a>

#### Constructive form

Given $f$ by its quadratic coefficients and an ordinary circuit of size $`g\lt p-1+D(G_f)`$, a deterministic algorithm finds a disagreeing row in time polynomial in the input representation, without computing $D$ or expanding the truth table.

First fix target-inessential variables. If a target-essential input is absent from the candidate's cone, its nonzero affine Boolean derivative supplies an explicit pair of rows on which the target differs and the circuit agrees. If the circuit is read-once, compare it directly with $f$ by the polynomial procedure below.

Otherwise choose $H,U,z$ as in the proof. For each outside assignment $`y=0,e_1,\ldots,e_m`$, evaluate the circuit tail with forced values $z=0,1$. The resulting function of $U$ is a constant, $H$, or $1+H$. Compare it with $f(\cdot,y)$. Any difference immediately gives the required row. If all these comparisons agree, the *target* factors through $H$ on $U$ for **every** $y$. Indeed, the difference between $f(u,y)$ and $`f(u,0)+\sum_j y_j(f(u,e_j)+f(u,0))`$ consists only of quadratic terms in $y$, independent of $u$. Sums of unary functions of $H$ are still unary functions of $H$. The proof above therefore charges deletion of $U$ at most one. Recurse only on the all-zero assignment to $U$. The rank drops by at least one while $D$ drops by at most one. Strict insufficiency persists. Every row returned by this recursion lifts by appending the fixed zeros.

To compare a read-once function with an explicit quadratic, compute its degree and one top monomial by tree traversal. A nonlinear node on disjoint nonconstant supports takes the union of two top monomials. An XOR-type node takes a larger top monomial. Constant operands simplify first. If the degree is at most two, the rows of Hamming weight at most two determine the function. At degree greater than three, fix one variable in a top monomial, choosing a bit that preserves degree at least three. Some bit preserves degree at least the old degree minus one, since the difference of the two restrictions contains the corresponding shortened monomial. At degree exactly three, fix the variables outside a top cubic monomial to zero and check its eight remaining rows. The original quadratic remains quadratic under these restrictions, so at least one row differs. All steps take polynomial time. [Read-once polynomials](https://www.theoryofcomputing.org/articles/v010a018/v010a018.pdf) [Constructive circuit lower bounds](https://arxiv.org/abs/2604.23958)


<a id="questions-quadratic-circuit-lower-bounds--a-constraint-on-sat-reductions-to-globally-low-degree-truth-tables"></a>

#### A constraint on SAT reductions to globally low-degree truth tables

Suppose a deterministic polynomial-time SAT reduction on source length $m$ outputs ordinary MCSP instances with $2^p\le O(m^k)$ rows. Suppose every output of sufficiently large arity has algebraic degree at most $\alpha p$, for fixed $0\lt \alpha\lt 1/2$. If $`kH_2(\alpha)\lt 1`$, then $\mathrm{NP}\subseteq\mathrm{coNP}/\mathrm{poly}$.

Extract the algebraic normal form by the subset Möbius transform in $O(p2^p)$ bit operations. Encode its coefficients up to the actual degree $d$, listing them in public monomial order. Include $p,d$, and the cutoff clipped to $3(2^p-1)$, a universal bound from a full binary Shannon multiplexer tree. These fields use $O(p+1)$ additional bits. The unrestricted oracle receiver can exactly interpret this representation. The output has

```math
\sum_{i\le d}{p\choose i}+O(p+1)
\ \le\ 2^{pH_2(\alpha)}+O(p+1)=O(m^{1-\epsilon})
```

bits for some $`\epsilon\gt 0`$. For $t$ SAT formulas of length at most $s$, form their disjunction in $O(ts)$ symbols in an ordinary formula encoding (parenthesizing the disjunction suffices). Apply the compression and send the result to an unbounded receiver. Choose $t=\lceil s^c\rceil$ with $`c\gt (1-\epsilon)/\epsilon`$. The communication is $O(t)$ and the sender runs in polynomial time in the joint input. Dell and van Melkebeek's Complementary Witness Lemma implies $\mathrm{SAT}\in\mathrm{coNP}/\mathrm{poly}$, giving the claim. Small arities and exceptional finite lengths cost a fixed number of bits. The same calculation absorbs ordinary near-linear encoding overhead by reducing $\epsilon$ slightly. [Dell and van Melkebeek, Lemma 3](https://people.csail.mit.edu/rrw/presentations/p251-dell.pdf)

Consequently, under the usual noncollapse assumption, globally fixed-degree or $`o(p)`$-degree targets cannot support a deterministic SAT reduction of any polynomial output stretch. The quantitative conclusion concerns the bits used as truth-table addresses. A graph predicate on binary encodings of two vertices can have high algebraic degree in those bits. Restricting only one face to a quadratic also permits the rest of the table to have high degree. The graph invariant gives exact lower bounds and constructive witnesses, while the required SAT reduction for those more general targets remains open.


<a id="questions-quadratic-circuit-lower-bounds--finite-checks"></a>

#### Finite checks

Run Python on check_quadratic_graphs.py from this directory. Its self-contained forward enumeration of full binary-gate circuits compares all 2,196 labelled affine/quadratic truth tables on one to four inputs, including constants and dummy inputs. All its enumerated ranges also agree with the independent round-5 enumerator when that source is present. In every case it excludes all budgets strictly below the stronger colored bound and tests the exact read-once characterization. It witnesses equality for 1,540 tables within the enumerator's four-gate cutoff. It checks distances for paths and cliques through ten vertices and for one through 24 disjoint copies of the path and mux families, then evaluates the displayed path construction on every row for one, two and three copies. The general graph bound is an inequality. The two displayed XOR families have matching upper bounds for every $k$.

Run Python on check_read_once_witness.py to test the constructive proof's comparison subroutine. All 1,280 seeded read-once/quadratic comparisons agreed with exhaustive evaluation, including 192 strictly higher-degree formulas tested against their own quadratic truncations. The algorithm also found the sole differing assignment between a signed 128-variable conjunction and zero.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 3 · [Quadratic varieties, finite witnesses and explicit extraction, page 1 →](../06-quadratic-varieties/page-1.md)

<!-- navigation:end -->
