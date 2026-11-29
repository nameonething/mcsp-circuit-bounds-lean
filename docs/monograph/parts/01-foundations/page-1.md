<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← The question, the circuit model and the main implications](../00-introduction.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 5 · [Page 2 →](page-2.md)

<!-- navigation:end -->

<a id="foundations"></a>

# Part 1. Background: the earlier monograph and the formal circuit model

Revision 5 establishes the truth-table model, the motivating graph constructions, the original encrypted records and the 14-input synthesis benchmark. Its open questions are dated. Later results in this volume refer to the exact writer, input order and cutoff named in each statement.

- [Revision 5 of the supplied research monograph](#rev5)
- [The public Lean library and the project extensions](page-5.md#foundations-repository-model)
- [Early results on completion, separated gates and polynomial denominators](page-5.md#foundations-initial-research)

<a id="rev5"></a>

### 1.1  Revision 5 of the supplied research monograph

*A research monograph on circuit synthesis, graph encodings, and the path from partial to total truth tables*  
**Revision 5 · 28 November 2026 · Fixed perturbations, circuit-size cutoffs and exact synthesis**

Levin’s question asks whether **ordinary, single-output MCSP is NP-hard under deterministic polynomial-time many-one reductions**. This project gives exact ways to encode Vertex Cover in partial Boolean data and in restricted representations of complete tables. It also gives unrestricted circuits that defeat several proposed reductions. The central question is whether a polynomial-time writer can specify every row of a Boolean function whose minimum ordinary circuit size still detects the source witness. That question remains open. [Hirahara and Ilango, FOCS 2025](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf) · [Goldberg, Juvekar and Kabanets, §1](https://eccc.weizmann.ac.il/report/2026/091/download/)

For the **polynomial–Hadamard writer at the fixed square-root budget**, two independently chosen SAT formulas can be represented by graphs of the same order $N$. Their truth tables differ by the same explicit correction at that order. It changes nearly half the rows and can be applied with $O((\log N)^2)$ gates. A polynomial-time cutoff that always rejects NO instances by more than the cost of this correction would give $\mathrm P=\mathrm{NP}$. If an extra input bit switches the correction on or off, the paired tables have exactly equal circuit minima and a correct polynomial-time cutoff for that writer exists if and only if $\mathrm P=\mathrm{NP}$. The original writer’s exact label-dependent cutoff remains open. [Paired graphs and margins](page-2.md#rev5--fixed-perturbation) · [Control-bit theorem](page-2.md#rev5--controlled-writer)

At the Chapter 9 gate cap and the **original encrypted-record addresses**, a randomized polynomial-time writer can produce a small exact completion on every YES instance with probability at least $2/3$ if and only if $\mathrm{NP}=\mathrm{RP}$. Even a small table with agreement strictly above $1/2+1/g-1/(2g^2)$ on valid YES records suffices. Here $g$ is the growing gap in the source promise. The table and the sampled keys together reveal a set of parties whose weight and satisfied constraints can be checked. [Exact completion](page-3.md#rev5--exact-completion) · [Weak agreement on YES](page-3.md#rev5--weak-yes-agreement)

With **publicly compressed addresses**, a deterministic rule gives each valid ciphertext a distinct address and fills a shorter address space for each formula and public seed. Suppose every YES instance has probability at least $2/3$ of a draw on which this numbering succeeds, the table fits the cap and it predicts at least 51% of the valid labels correctly. Such a rule and writer exist if and only if $\mathrm P=\mathrm{NP}$. From the public rule alone, a deterministic algorithm can build a low-weight set of parties satisfying more constraints than the NO promise permits. The rule may be nonlinear, and the encryption keys remain random. [Public-compression theorem and proof](page-3.md#rev5--public-compression)

When the address rule can read the **private pad of the current record**, exact YES labels can be trivial to compute. The first address bit can simply store the secret, and the minimum cut then returns no satisfying term. A different outcome is guaranteed when enough of the label’s Fourier mass belongs to party sets containing an accepting term. Chapter 9 gives two public inequalities that guarantee a passing certificate. A polynomial-time sampler meeting them on every YES input with inverse-polynomial probability exists if and only if $\mathrm{NP}=\mathrm{RP}$. A direct list search already succeeds on inputs meeting a public degree condition. Constructing a sampler for every satisfiable formula remains open. [Verified-cut criterion](page-4.md#rev5--cut-certificate) · [Sampler equivalence](page-4.md#rev5--packing-sampler) · [Direct certificate search](page-4.md#rev5--sat-certificate-search)


<a id="rev5--main-findings"></a>

##### Main findings

| Question | Strongest conclusion recorded here | Scope |
|---|---|---|
| Can circuit size exactly represent a cover? | The minimum fitting circuit for the wide incidence sample has $\tau-1$ gates. The minimum number of common vertex centers for the seeded polynomial is exactly $\tau$. | The first is partial. The second charges a specific form of representation. |
| Can the wide sample be compressed at nearly optimal cost? | A polynomial-range sketch with $\tau-1+o(N)$ wide gates exists on the stated family iff $\mathrm P=\mathrm{NP}$. A one-bit construction attains additive overhead $1429N/86664$. | With $O(\log N)$ address bits and affine decoders, the infimum additive coefficient equals the one-bit infimum. Its numerical value is open. |
| How small are the polynomial-mask graph tables? | At degree one the bounds are $\Omega(r)$ and $r^{2+o(1)}$, where $`r=\lceil\log_2N\rceil`$. The gate exponents for degrees two, three and four are at most $2/3$, $9/11$ and $7/8$, up to $o(1)$. | These upper bounds use the consecutive labels on repeated twice-subdivided $`K_4`$ and on the connected diamond necklace. The higher-degree proof gives exact nonuniform circuits. [General exponent](page-2.md#rev5--linear-denominator) |
| Can the original polynomial–Hadamard writer use a graph-invariant cutoff? | A polynomial-time invariant cutoff at the square-root budget exists iff $\mathrm P=\mathrm{NP}$. Under $\mathrm P\ne\mathrm{NP}$ the cutoff range on some YES graphs is nearly $N$. Under ETH one adjacent label swap must change a correct cutoff by $\Omega(\log N/\log\log N)$ infinitely often. | A polynomial-time cutoff using all label information remains open at this single budget. |
| What does the degree-nine correction say about an exact cutoff? | For paired original tables it bounds the change in minimum size. A fixed multiplicative NO gap would give $\mathrm{NP}=\mathrm{RP}$ and a deterministic quasipolynomial SAT algorithm. Switching the correction with one extra input makes the paired minima equal. | The resulting exact cutoff equivalence with $\mathrm P=\mathrm{NP}$ applies to the control-bit writer. Existence of an exact cutoff for the original writer with only a one-gate NO margin remains open. [Proof](page-2.md#rev5--fixed-perturbation) |
| What must any successful reduction produce? | Under $\mathrm P\ne\mathrm{NP}$, for each hypothetical reduction and fixed $`A\gt 0`$ there is a deterministic generator of unsatisfiable formulas. Infinitely often the cutoff excess exceeds $A\log m/\log\log m$, where $m$ is the generated formula length. Under ETH, some sparse $`v`$-variable restriction trees contain $2^{\Omega(v)}$ inequivalent outputs with a common cutoff above $`av/\log_2 v`$ for a constant $`a\gt 0`$. | The generator index and source lengths are polynomially related. The corresponding essential-table length guarantee holds after explicit parity padding of the reduction. For the original reduction it remains open. [Generator and normalization](page-2.md#rev5--source-honest-generator) |
| How far has exact synthesis progressed on the 14-input cubic pair? | The common minimum lies between 25 and 84 gates. For each table, 267 of 364 nonlinear first-gate signatures are excluded at size 25, leaving 97. XOR/XNOR on the two mode bits is also excluded. | The 267 count combines absorbing-input restrictions, coordinate folds and a selector test. The 59 affine pairs with forced output fan-out one and the 66 primary-reuse pairs belong to separate tests. [Nonlinear restrictions](page-3.md#rev5--nonlinear-folds) |
| Can the writer allow errors on the original encrypted records? | At the stated cap, a randomized polynomial-time writer attaining agreement strictly above $1/2+1/g-1/(2g^2)$ on YES exists iff $\mathrm{NP}=\mathrm{RP}$. Exact completion satisfies the same equivalence. | The cap and agreement must hold on the same successful draw. The one-sided test uses the emitted table and the keys. Labels on invalid records may be arbitrary. |
| Can a public rule remove the redundant ciphertext addresses? | A public bijection on the sampled translates with a small YES table and any fixed positive prediction advantage exists iff $\mathrm P=\mathrm{NP}$. | The encoding rule is computable from the source and public record seed. Theorem 9.10 also gives quantitative bounds for maps with uneven address distributions. |
| When does a private-pad rule recover a certificate? | Authorized Fourier mass $`a\gt 10/g`$ and minimum cut value $`D_{10}\le9/g`$ give a verified set of weight at most $0.9W$ satisfying more than a $1/g$ fraction of the formulas. | The exact small-circuit YES hypothesis gives the cut bound. A permitted packing has $a=0$ and returns the empty set for every key. |
| Can the compact labels together reveal the original secret? | For a fixed public rule satisfying the exact small-circuit YES guarantee, success above $1/2+63/(10g)$ on every sufficiently large YES input in the ideal-pad experiment implies $\mathrm P=\mathrm{NP}$. | The decoder sees the original ciphertext and the full vector of compact labels at its formula and seed. Individual labels can carry no useful information for that test. [Whole-vector proof](page-4.md#rev5--private-pad-blocks) |
| Can a randomized search meet the certificate threshold on every YES input? | A universal sampler for the two cut inequalities exists iff $\mathrm{NP}=\mathrm{RP}$. A separate degree condition gives a deterministic list search or a one-trial bound $N^{-2C}$ on qualifying inputs. | Here $N$ is SAT input length. Under deterministic ETH, infinitely many satisfiable inputs defeat every branch of the specified short-transcript search. |
| Can a selector combine many MCSP queries at their individual gate budget? | An all-YES list can require nearly $ms$ gates to select among $m$ functions of size $s$, while an all-NO list with the same parameters can have a cheaper selector. | The cutoff here sees only the common parameters. Applicability to structured lists from a specific reduction remains open. [Selector construction](page-3.md#rev5--selector-lists) |
| What is known for De Morgan multiplexers? | With $D\ge4$ data inputs, $D$ a power of two, $`C_D^{\rm DM}\ge 2D+\log_2D-1`$. The four-data minimum is nine and the eight-data minimum is between 18 and 21. | Binary AND and OR count one, and negations are free. The uniform bound uses this gate basis. [Base case and recurrence](#rev5--multiplexer-bound) |


<a id="rev5--contents"></a>

##### Contents

1. [The decision problem and the accounting](#rev5--decision-problem)
2. [From circuit synthesis to vertex-cover encodings](#rev5--early-encodings) · [De Morgan multiplexers](#rev5--multiplexer-bound)
3. [The wide incidence problem](#rev5--wide-incidence) · [Affine decoders](#rev5--affine-sketches)
4. [Polynomial masks and unrestricted circuits](#rev5--polynomial-masks) · [Gate bounds by degree](#rev5--mask-bounds) · [Linear denominators](page-2.md#rev5--linear-denominator)
5. [Square-root budgets and label sensitivity](page-2.md#rev5--square-root) · [One adjacent swap under ETH](page-2.md#rev5--cutoff-swap) · [Fixed perturbation](page-2.md#rev5--fixed-perturbation) · [Control-bit writer](page-2.md#rev5--controlled-writer)
6. [Hard NO outputs of arbitrary reductions](page-2.md#rev5--hard-no) · [Exponential multiplicity under ETH](page-2.md#rev5--eth-hard-no) · [Reduction-dependent generators](page-2.md#rev5--no-generators) · [Constructing unsatisfiable formulas](page-2.md#rev5--source-honest-generator)
7. [The 14-input benchmark](page-2.md#rev5--benchmark) · [Nonlinear first gates](page-3.md#rev5--nonlinear-folds) · [Primary-input reuse](page-3.md#rev5--affine-first) · [First-gate output fan-out](page-3.md#rev5--affine-fanout)
8. [Oracle records, lookup circuits, and the GitHub results](page-3.md#rev5--other-models) · [Combining tables with a selector](page-3.md#rev5--selector-lists)
9. [A proof program for ordinary MCSP](page-3.md#rev5--research-program) · [Valid-record masks](page-3.md#rev5--valid-records) · [Exact completion](page-3.md#rev5--exact-completion) · [Short key seeds](page-3.md#rev5--short-key-seeds) · [Weak YES agreement](page-3.md#rev5--weak-yes-agreement) · [Public compression](page-3.md#rev5--public-compression) · [Remaining proof obligations](page-4.md#rev5--completion-roadmap)

   - [Private-pad compression](page-4.md#rev5--private-pad) · [Verified certificates](page-4.md#rev5--cut-certificate) · [Sampler equivalence](page-4.md#rev5--packing-sampler) · [Short transcripts and the degree condition](page-4.md#rev5--sat-certificate-search) · [Whole-vector recovery](page-4.md#rev5--private-pad-blocks)

10. [Verification record and open questions](page-4.md#rev5--verification) · [Affine first-gate checks](page-4.md#rev5--benchmark-replay) · [Nonlinear fold checks](page-4.md#rev5--nonlinear-fold-replay) · [Share-bit checks](page-5.md#rev5--share-replay) · [Public-compression census](page-5.md#rev5--compression-census) · [Private-pad cut checks](page-5.md#rev5--private-pad-checks) · [Open questions](page-5.md#rev5--open-questions)

<a id="rev5--decision-problem"></a>


<a id="rev5--1-the-decision-problem-and-the-accounting"></a>

#### 1. The decision problem and the accounting

An ordinary MCSP input is a pair $(T,s)$ where $T$ lists **all** $L=2^q$ binary values of a function on $q$ input bits and $s$ is an integer. Let $C(T)$ be the minimum number of binary gates in a single-output acyclic circuit computing all entries. The gate basis contains all sixteen binary Boolean operations. A signal can feed arbitrarily many gates. When a numerical compiler charges constants, multiplexers, validity checks, or output masking, its ledger specifies those charges. Results about free parity inputs or free oracle evaluations have their own accounting.

For a reduction from Vertex Cover the required equivalence is

```math
\tau(H)\le k\quad\Longleftrightarrow\quad C(T_{H,k})\le s(H,k).
```

The writer knows the labelled instance and budget. It must write $`T_{H,k}`$ and compute the cutoff in time polynomial in the source length. A YES proof may use a cover to build a circuit. A NO proof must rule out all circuits at the stated cutoff. The existence of a small cover extracted from a small circuit would suffice even if the extraction itself were inefficient. An explicit truth table permits a circuit certificate to be checked row by row, so a correct reduction of this kind would establish NP-completeness. It would leave the question $\mathrm P=\mathrm{NP}$ undecided.

| Symbol | Meaning |
|---|---|
| $G,H$ | A core graph and, where specified, its twice-subdivided graph |
| $\alpha,\tau$ | Maximum independent-set size and minimum vertex-cover size, with $\alpha+\tau$ equal to graph order |
| $N$ | Order of $H$ in the graph chapters, with $N=4v$ for a cubic core on $v$ vertices. In Chapter 9’s certificate-search results $N$ is the encoded length of the input SAT formula. |
| $m,k$ | Number of edges of the graph under discussion and the trial cover budget |
| $q,L$ | Address bits and full Boolean table length $L=2^q$ |
| $p,r,Q$ | In the polynomial chapters, the prime for seed arithmetic, field width, and field cardinality $Q=2^r$. The hard-output chapter uses $p$ for essential arity and states that convention there. |
| $`C^*(f)`$ | Minimum circuit size among total functions agreeing with the specified entries of a partial table $f$ |

Three objects have recurred. A **row circuit** evaluates one particular table on its $`q`$-bit address. An **MCSP decision circuit** takes the $L$ entries of an arbitrary table and decides a size threshold. A **polynomial-time writer** takes the original NP instance and produces the table and cutoff. A linear gate bound for one of these objects does not automatically give a bound for either of the other two. Similarly, a polynomial-time writer may compute each row using many more gates than are available to a small circuit for that table.

The main quantitative graph results use supplied labellings and specified source promises. A counterexample to a cutoff rejects that cutoff. A proof against all invariant cutoffs restricts a whole class of reductions. A proof against one writer, even on an NP-complete source, leaves the possibility of a different writer. These quantifiers determine which conclusions carry forward. v38 cumulative handoff · v42 roadmap

<a id="rev5--early-encodings"></a>


<a id="rev5--2-from-circuit-synthesis-to-vertex-cover-encodings"></a>

#### 2. From circuit synthesis to vertex-cover encodings


<a id="rev5--2-1-what-the-synthesis-experiments-measured"></a>

##### 2.1 What the synthesis experiments measured

A single gate can use a wire that another gate has already computed. This matters even when there are only two prescribed outputs. If $J(g,h)$ is the minimum cost of a circuit producing both signals, a final gate combining $g$ and $h$ pays $1+J(g,h)$. Replacing $J$ by $C(g)+C(h)$ can double-charge a shared computation. The early work studied this issue on small truth tables, affine predicates and targets of small Fourier dimension. In the Fourier setting, a target can be written $f(x)=h(Ax)$ by quotienting out its translation periods. Substituting a parity of fresh inputs for one essential variable raises the gate minimum by exactly the number of added inputs. The resulting compact description can therefore retain the difficulty of the original minimization problem. Synthesis and Fourier dossier

For example, equality of $n$ Boolean inputs has a $`(2n-3)`$-gate construction for $n\ge2$. Compare the endpoints of each edge of a spanning tree, then combine the $n-1$ comparisons. The early dossier reports equality with this upper bound by computation through $n=6$. A later ten-input affine benchmark had an unrestricted size between 15 and 17, but needed all 17 gates among circuits with the fewest nonlinear gates. These examples explain the gate measure used for the graph reductions. An upper bound from a particular architecture survives when sharing is unrestricted. Transferring a lower bound requires a proof about all competing architectures. Equality benchmark, p. 24 · Combined synthesis results

The earlier synthesis archive also reports an exact size of nine for the four-data-input multiplexer (four data inputs and two selector bits). Its eight-gate exclusion used 15 SAT cases. The three-input multiplexer needs three gates and threshold-two on four inputs needs seven. The census of 1,072 optimal four-data-input multiplexer circuits had a width restriction. The exact gate minimum used a separate unrestricted exclusion. On simultaneous extensions, a list of two possible attachment sites per extension can encode its conflicts in 2-SAT. Allowing three sites already permits abstract three-coloring constraints. To use that hardness in MCSP one must still force every small circuit for a total table to select valid attachments. These are historical results as recorded in the dossier. Synthesis certificates, scope and attachment results

One constructive result works through excess two. For a function with $q$ essential inputs and an optimum of at most $q+1$ gates, the project gives a polynomial-time method on the explicit table to find the signals shared by the two final operands. It examines restrictions, one-selector restrictions, and contractions of isolated blocks. The dossier records 4,825 representative/cut checks and 2,527 construction comparisons. Larger excess poses a structural difficulty. Arbitrary prefixes of linear-size circuits on logarithmically many address bits can have $2^{\Omega(s\log s)}$ distinct lists of available signals, distinguishable by short subsequent computations. This obstructs algorithms that preserve every labelled continuation of every prefix. It leaves open an algorithm that discards prefixes once some other prefix suffices to complete the target. The unrestricted linear-size decision problem and subexponential synthesis for arbitrary compressed, logarithmic-Fourier-dimension inputs are separate open goals. Boundary recovery, dictionary examples and definitions

<a id="rev5--multiplexer-bound"></a>


<a id="rev5--a-uniform-lower-bound-for-de-morgan-multiplexers"></a>

###### A uniform lower bound for De Morgan multiplexers

Let $D=2^k$ denote the number of data bits in a multiplexer with $k$ address bits. Write $`C_D^{\rm DM}`$ for its circuit size when binary AND and OR gates cost one each, negations and constants are free, and outputs have unrestricted fan-out. In this model,

```math
C_4^{\rm DM}=9,\qquad C_D^{\rm DM}\ge 2D+\log_2 D-1\quad(D=4,8,16,\ldots).
```

The four-data minimum of nine reported above also holds over the larger basis of all binary gates. The uniform inequality here uses the absorbing inputs of AND and OR. It gives $`18\le C_8^{\rm DM}\le21`$, with the upper bound from a tree of seven two-data multiplexers. Four-data proof and verifier

**The base case.** Choose any live gate directly reading data bit $`x_0`$ or its negation. Fix $`x_0`$ to force the gate to a constant. This gate cannot be the output, since either restriction of $`x_0`$ still permits another data bit to be selected. At least one consumer then becomes constant or a literal and can be removed. An eight-gate circuit would therefore give a six-gate circuit for one of the two cofactors. Complementing all three remaining data inputs and the output takes either cofactor to the other at no gate cost. For the five-input cofactor $`G=\mathrm{MUX}_4|_{x_0=0}`$, the verifier exhausts every topologically ordered live wiring on four, five or six gates, with four signs on each AND's input pair and both output polarities. This represents all De Morgan circuits after simplifying constants and repeated operands. The five essential inputs require at least four gates. The search finds no match, and a seven-gate witness attains the cofactor minimum. Three two-data multiplexers give the matching nine-gate upper bound for the original function. Base proof, wiring counts and checker

**The recurrence.** Process the upper half of the data inputs before fixing the address bit that selects the half. Every upper-half input still under consideration is essential at its own address. Fix its value to force a direct gate to a constant and eliminate that gate and a consumer. An untouched lower-half data bit ensures that the gate being forced cannot be the output. After the $D/2$ substitutions, the half-select bit is still essential because a live lower-half bit can disagree with its fixed upper-half counterpart. Setting the selector to retain the lower half removes at least one more gate. The resulting circuit computes the $`D/2`$-data multiplexer, giving $`C_D^{\rm DM}\ge C_{D/2}^{\rm DM}+D+1`$. Carmosino, Dang and Jackman's Theorem 12 starts with two data inputs and gives $`2D+\log_2D-2`$. Starting the same recurrence at $`C_4^{\rm DM}=9`$ raises that bound by one for every power of two from four onward. [Carmosino, Dang and Jackman, proof of Theorem 12](https://arxiv.org/pdf/2604.23958)


<a id="rev5--2-2-two-wide-samples"></a>

##### 2.2 Two wide samples

For a nonempty coverable Set Cover instance, use one Boolean coordinate per set. Label zero negative and the incidence vector of each element positive. Every fitting function has essential coordinates meeting each positive row. Its essential coordinates therefore form a cover. Since a fan-in-two circuit with $s$ gates has at most $s+1$ essential inputs, and the OR over a minimum cover fits all prescribed rows, the exact sample optimum is $\tau-1$.

This equality also identifies a computational obstacle. Suppose a polynomial-time evaluator on the original coordinates returns values of a total completion with at most $k-1$ gates whenever a cover of size $k$ exists. Starting at zero, flip the coordinates of one element's incidence vector one at a time. Some flip changes the value, revealing an essential coordinate that covers that element. Repeat for every element, reject inconsistent endpoint values and verify the resulting cover. On a YES instance the union has size at most $k$. On a NO instance no proposed cover of that size can pass verification. This would put Set Cover in P. Conversely, under $P=NP$ a minimum cover can be found and its OR evaluated. The proof uses neither monotonicity nor a circuit description. Explicitly writing the wide table still takes exponentially many rows.

A different construction gives each edge $e=uv$ a private bit $`z_e`$ and takes the OR of $`\mathrm{Maj}(x_u,x_v,z_e)`$ over the edges. For a nonempty simple graph with no isolates or cycles of lengths three or four, any $`s`$-gate circuit fitting the rows of weight at most two yields a cover of size at most $s-(n+m)$, where $n$ and $m$ are the old vertex and edge counts. The two-edge path shows the difficulty in the opposite direction. Its cover number is one, yet the proposed six-gate cutoff fails. The exact minima are seven on the 16 specified rows and eight on the complete 32-row table. [Record of the decorated-graph computations](page-5.md#rev5--guide-to-the-project-record)

For that decorated sample, if the address consists of parity bits and the decoder has algebraic degree at most two over $`\mathbb F_2`$, the exact width is $2(n-c)+\epsilon$. Here $c$ counts the original graph's connected components and $\epsilon=1$ if any component has an odd number of edges, and zero otherwise. The sample uniquely determines its quadratic polynomial. Its polar form has rank $2(n-c)$, and the extra bit records whether the quadratic is nonzero on the radical. For the two-edge path, four bits are necessary even with unrestricted decoder degree. Four XORs with the common center produce the address, then two products and one XOR decode it. In contrast, the undecorated incidence sample for this same path is fitted by the center input alone, at zero gates. [Revision 5 project sources](page-5.md#rev5--guide-to-the-project-record)


<a id="rev5--2-3-compact-tables-and-cheap-transformations"></a>

##### 2.3 Compact tables and cheap transformations

The four-mode writer uses two vertex addresses to query valid equality, old adjacency, old-to-private incidence or triangle-graph adjacency. Its complete truth table has polynomial length. For two 16-vertex cubic graphs with cover numbers nine and ten, exchanging two input wires turns one 16,384-row table into the other. Their unrestricted circuit minima coincide. At the common cover budget nine, any cutoff depending only on the shared parameters fails. Growing linked examples and later SAT selector arguments extended this obstruction to the specified writers and labelling conventions. Four-mode construction and pairs · Selector hypotheses

The finite-field writer codes an index $a$ by $(a,a^3)$ in characteristic two. Pair sums identify unordered pairs. This separates the archived graph pairs, but the nine-cycle at budget four has cover number five and its table costs at most 269 gates against a proposed cutoff of 359. For the studied labelled domains a universally correct polynomial-time cutoff for this writer exists iff $P=NP$. A later obstruction also applies to the budget-independent writers using adjacency and shortest-distance parity, or every bit of distance, on the full supplied-labelling domain of twice-subdivided connected cubic graphs. Readdressing a fixed number of queried vertices can hide differences in the multiplicities of pendant pieces that change the cover optimum. Field cutoff proof · Distance cutoff proof

There is a separate counting result for a proposed *correct* encoder satisfying additional hypotheses. Attach a nine-cycle to each vertex of a $`t`$-vertex path and set the budget one below its minimum cover size. If the encoder distinguishes the prescribed edge-deletion graph types and restoring an edge can lower its cutoff by at most a fixed integer $L\ge0$, the NO output needs $`\Omega_L(t^{1/(L+1)}/\log t)`$ gates. With a nondecreasing cutoff this is $\Omega(t/\log t)$, unconditionally under the stated encoder hypotheses. The earlier arbitrary-reduction result under positive-rate sparse ETH instead guaranteed hard outputs somewhere in SAT restriction trees. Later work obtained existential guarantees under $P\ne NP$ alone. Chapter 6 now gives each hypothetical reduction its own deterministic polynomial-time generator with a length guarantee on the source formulas. Whether the original reduction’s essential tables can also be guaranteed long on the successful indices remains open. Nine-cycle and restriction-tree results


<a id="rev5--2-4-a-polynomial-witness-and-the-exact-number-of-vertex-centers"></a>

##### 2.4 A polynomial witness and the exact number of vertex centers

Give each vertex $u$ a distinct field element $`\eta_u`$. A cover of size at most $k$ exists iff a nonzero univariate polynomial $W$ of degree at most $k$ satisfies $`W(\eta_u)W(\eta_v)=0`$ on every edge. A cover gives the product of its linear root factors. Conversely, the root set among the vertex labels meets every edge and has size at most $k$. This witness is distinct from the graph-data polynomial that encodes the adjacency lists. The latter can distinguish labelled graphs on a constant fraction of Boolean rows even when the table difference is computed by a small circuit for a sparse polynomial. Graph encoder and witness characterization

The seeded writer labels vertices $0,\ldots,N-1$. For a valid seed it retains an edge set $`E_\sigma`$ and evaluates, over $`\mathbb F_Q`$ with $Q\ge N$,

```math
P_\sigma(X,Y)=\sum_{uv\in E_\sigma}(X^uY^v+X^vY^u).
```

A row takes the binary inner product of the result with an address mask $z$. All masks and all field points are available, and one seed retains every edge. For a cover $S$, assign each retained edge to one endpoint in $S$ and collect its neighbor powers into $`B_{\sigma,u}`$. This gives $`P_\sigma=\sum_{u\in S}(X^u B_{\sigma,u}(Y)+Y^u B_{\sigma,u}(X))`$. The least number of distinct actual vertex centers in this representation equals $\tau$, even with arbitrary seed-dependent coefficient polynomials of degree below $N$. At the all-edge seed, a monomial for an edge missed by the centers cannot be generated. Equality of all Boolean rows implies equality of field values and hence equality of coefficients by interpolation.

This exact center count gives a YES circuit. It leaves alternative Boolean circuits available on a NO instance. In particular, a center labelled zero needs neither of its two field multiplications. With $\tau=k+1$, this can erase the entire one-center margin of the proposed gate ledger. The affine edge-selection rule also admits a low-cost arithmetic evaluator on an infinite labelled gap-NO family. Replacing it with a quadratic selection rule changes the total table and preserves the center characterization. At v42 the unrestricted soundness of the quadratic cutoff was the open test. Chapter 4 gives a NO circuit below that cutoff. Seed rules, gate ledger and counterexamples

<a id="rev5--wide-incidence"></a>


<a id="rev5--3-the-wide-incidence-problem"></a>

#### 3. The wide incidence problem

Let $G$ be a connected simple cubic graph on $n$ vertices with $m=3n/2$ edges. Replacing every edge by a three-edge path gives $H$ on $N=n+2m=4n$ vertices. The incidence sample has an input bit per vertex of $H$. It prescribes $F(0)=0$ and $`F(e_u+e_v)=1`$ for each edge $uv$. Its other rows are free. A writer receives $H$ and a trial cover budget $k$ and evaluates an address $`E_{H,k}(x)`$ in polynomial time. At $k=\tau(H)$ some decoder $D$ must give a fitting function $`F=D\circ E_{H,k}`$ on the entire cube. The **wide gate count** is the minimum size of a circuit for this composition from the $N$ original inputs. Ordinary MCSP would instead measure a specified total table on its own input bits. V38 model and roadmap


<a id="rev5--the-optimum-and-what-a-supplied-cover-buys"></a>

##### The optimum and what a supplied cover buys

The essential inputs of any fitting function form a vertex cover. If it ignored both ends of an edge, that edge's row would have the value at zero. A fan-in-two circuit with $g$ gates has at most $g+1$ essential inputs. Conversely the OR of a minimum cover fits and costs exactly $\tau(H)-1$ gates. Also $\tau(H)=m+\tau(G)$. Each core cover lifts using one internal vertex per path. When projecting a cover back, each path missing both old endpoints uses both internal vertices. Its second internal vertex pays for adding one old endpoint.

For a **fixed inclusion-minimal cover** $S$, consider fitting functions depending only on $S$. Each vertex in $S$ has an edge to a vertex outside $S$, forcing a positive singleton. At $|S|-1$ gates the circuit must be a read-once tree, since all its inputs are essential. Normalizing gates at zero leaves OR and XOR. The project's period-space argument then partitions the inputs into parity classes and gives the exact minimum affine parity width $`\chi(H[S])`$. A matching construction takes the parity of each color class and ORs the results. On subcubic graphs each vertex of a minimal cover has an outside neighbor. The induced graph has maximum degree two and three classes suffice. On the double subdivisions here, $`H[S]`$ is a forest because a cycle would contain a degree-two vertex without any outside neighbor. Two classes suffice, and a nonbipartite $H$ requires both. If the gate cap is removed the width on fixed $S$ becomes $`\lceil\log_2(\chi(H[S])+1)\rceil`$, by assigning nonzero, different binary vectors to adjacent colors. Fixed-support proof, including Set Cover's odd-coloring analogue

There is also an exact uniform encoder without a supplied cover if exponentially many addresses are allowed. Give $G$ a proper four-coloring, orient each edge toward the higher color, and write its path as $`u,a_e,b_e,v`$. Output a bit $`R_u=x_u\oplus\bigoplus_{e\,\mathrm{out\ of}\,u}(x_{a_e}\oplus x_{b_e})`$ for each old vertex and a bit $`A_j=\bigoplus_{e:\,c(u)=j}x_{a_e}`$ per tail color. For a core cover $S$, OR the color parities $`A_j\oplus\bigoplus_{u\in S:\,c(u)=j}R_u`$, treating absent $`A_j`$ as zero. Cancellation selects exactly one internal vertex per path. Any adjacent pair of selected vertices contributes to different colors. The result therefore fits with exactly $m+|S|-1$ wide gates. With $d\le3$ tail colors this encoder has rank $n+d$ and exactly $2^{n+d}$ addresses. On an explicit family, even a nonlinear encoder supporting **every** minimum cover as an essential support needs $2^{N/32}$ addresses. The original question requires only one successful decoder per instance. Construction, lower bound and exhaustive check on the subdivision of $`K_4`$


<a id="rev5--uniform-polynomial-range-sketches"></a>

##### Uniform polynomial-range sketches

The project proves that a polynomial-range writer admitting a fitting completion with **$`\tau(H)-1+o(N)`$ wide gates on every graph in this family exists iff $`P=NP`$**. This strengthens the earlier $o(N/\log N)$ bound and permits arbitrary nonlinear writers, budget dependence, and decoders that need never be computed. In the forward proof, grouped NP predicates encode candidate membership vectors of $`O(\log\log n_0)`$ SAT instances of length at most $`n_0`$. Their PCP gadgets supply repeated marked coordinates. Under each candidate of the chosen Hamming weight the cover budget is known, since exactly the same number of predicates are true. A support exceeding optimum by $h$ can spoil only $O(h)$ markers. Sparse queries then let the decoder predict an independently chosen bit associated with the true candidate with error $o(1)$. The polynomial address range forces a constant prediction error for some other candidate. Enumerating the polynomially many queries identifies a forbidden SAT vector, yielding $P=NP$ by membership comparability. Conversely $P=NP$ lets the writer find a minimum cover and return its OR as a one-bit address. For each **fixed** polynomial range exponent the argument also excludes a sufficiently small positive linear coefficient unless $P=NP$. That coefficient depends on the exponent. Grouped-marker proof · [Ogihara](https://doi.org/10.1137/S0097539793258131)


<a id="rev5--numerical-allowances-for-one-bit"></a>

##### Numerical allowances for one bit

An independent set $I$ in the core gives a one-bit OR writer with exact overhead $\alpha(G)-|I|$. The elementary writer handles bipartite cores exactly and otherwise repeatedly selects a minimum-degree vertex of the remaining core and removes its closed neighborhood. The first step removes four vertices and every subsequent step removes at most three, since the original cubic graph was connected. This gives overhead at most $N/24$. An explicit bridged family forces at least $N/128$ overhead for this greedy algorithm under every tie choice. Greedy upper bound · All-ties counterexample

The best **explicitly attained allowance in the cited notes** is $1429N/86664$, approximately $`1.64890\%`$ of $N$. The v43 choices $r=0.857$, $q=0.93$ give $N/60$, approximately $`1.66667\%`$. These refine the earlier $7N/400$ allowance of $`1.75\%`$. Both writers take the larger of two independent sets. One has size at least $r\alpha(G)$ by Berman–Fujito. The other starts with a cut of size at least $q\mathrm{MaxCut}(G)$. Delete one endpoint of each uncut edge and keep the larger surviving side. A maximum independent set yields a cut of size $3\alpha(G)$, so the second candidate has size at least $3q\alpha(G)/2-n/4$. With $x=\alpha(G)/n$, the deficit divided by $n$ is at most $`\min\{(1-r)x,1/4-(3q/2-1)x\}`$. At $r=0.8571$ and $q=0.9325$ the intersection gives the stated bound after dividing by four. The deterministic cut routine enumerates fixed-accuracy pseudorandom hyperplanes for local scores depending on at most four signs. The published cut ratio uses numerical optimization. The project did not reproduce that optimization or implement the SDP and sampler. Sharper allowance and rounding details · [Published cut analysis](https://www.cs.tau.ac.il/~zwick/papers/cubic-MAXCUT-SODA.pdf) · [Gaussian sampler](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.4)

For the lower bound, at the correct budget the zero and edge rows determine a one-bit decoder. Collect vertices with positive singletons, then add both ends of each edge left uncovered. The result is always a cover. In the correct trial every added endpoint is essential by comparison with the opposite negative singleton. Try all budgets, take the smallest cover, project to the core and complement. Thus overhead $cN$ would produce a core independent set within $4cn$ of optimum. This extraction also works with $O(\log N)$ undetermined singleton-address labels by enumerating them. Disconnected cubic instances can be handled componentwise. The published cubic independent-set gap gives an infimum coefficient of at least $`\delta_3/8\approx0.12913\%`$ under $P\ne NP$, ruling out each strictly smaller coefficient. In particular it excludes v43's $`1/792\approx0.12626\%`$. For a separate domain of twice-subdivided $`B`$-regular cores, $N=(B+1)n$, so the same extraction transfers a published gap parameter $`\delta_B`$ to $`\delta_B/[2(B+1)]`$. The degree-four value $`\delta_4\approx0.020242915`$ gives about $`0.20243\%`$ there. For one-bit writers on cubic cores the conditional lower bound and the attained upper bound bracket the optimum. The extraction argument also applies to the indicated subclass of wider sketches. The best coefficient for general polynomial-range sketches is open. [Cubic gap, proof of Theorem 3.6](https://pure.port.ac.uk/ws/portalfiles/portal/1741272/siam_final.pdf) · V43's alternative ratio argument

<a id="rev5--affine-sketches"></a>


<a id="rev5--affine-decoding-at-logarithmic-address-width"></a>

##### Affine decoding at logarithmic address width

For the wide incidence sample, the infimum additive coefficient for this subclass equals the infimum for a one-bit writer. Here the sketch outputs an explicit $`b`$-bit address with $b=O(\log N)$. An affine decoder means a parity of chosen address bits plus a constant bit. For each trial cover budget, enumerate all $2^{b+1}=\mathrm{poly}(N)$ affine Boolean decoders. Test zero and all edge rows. For a fitting choice, include every vertex with a positive singleton, then add both ends of every edge still uncovered. The input of every positive singleton is essential by comparison with zero. Each added endpoint is essential by comparison of the positive edge row to the opposite negative singleton. Thus the extracted cover has at most as many vertices as the function has essential inputs. At the correct budget one enumerated decoder has the promised $`s`$-gate bound, so the smallest verified cover has size at most $s+1$. Its OR gives a one-bit writer at the same wide gate allowance. Conversely a one-bit writer has a fitting affine decoder, since all one-bit Boolean functions are affine. The same extraction works for any decoder family whose relevant label patterns are polynomially enumerable. The numerical one-bit optimum and the unrestricted polynomial-range optimum remain undetermined.

<a id="rev5--polynomial-masks"></a>


<a id="rev5--4-polynomial-masks-and-unrestricted-circuits"></a>

#### 4. Polynomial masks and unrestricted circuits

A cover of a graph gives a circuit for evaluating its edge polynomial. The proposed reduction needs a converse at a specified gate budget. A repeated subgraph supplies a different way to evaluate the polynomial. It first shares field products across translated copies and then exploits the arithmetic of the mask itself. For quadratic masks this gives circuits of size $N^{2/3+o(1)}$ on a connected family whose cover number exceeds the proposed budget by $\Theta(N)$. Here $N$ counts vertices *after* subdivision.


<a id="rev5--4-1-the-writer-and-its-cover-cutoff"></a>

##### 4.1 The writer and its cover cutoff

Label the vertices $0,\ldots,N-1$. Let $`r=\lceil\log_2 N\rceil`$, choose a polynomial basis of $`\mathbb F_{2^r}`$, and take the least prime $`p\gt N^2`$. For $u\lt v$, encode the edge by $e=Nu+v$. A valid seed specifies coefficients in $`[0,p)`$ of a polynomial $`f`$ of degree at most $`h`$. At trial budget $`k`$, retain the edge if the least residue of $`f(e)`$ is below $`k`$. A table address consists of field elements $`X,Y`$, a binary vector $`z`$ of length $`r`$, and $`h+1`$ seed words of $`\lceil\log_2 p\rceil`$ bits each. The output is the binary inner product of $`z`$ with the coordinates of

```math
P(X,Y)=\sum_{\mathrm{retained}\ \{u,v\}}(X^uY^v+X^vY^u).
```

Invalid seeds give zero, and zeroth powers equal one throughout. For fixed $h$ the full table has polynomial length, since $p\lt 2N^2$. For $h=2$ it has $O(N^9)$ rows.

Use one output, arbitrary binary Boolean gates and unrestricted fan-out. Let $F$ count a specified shared circuit producing power lists, mask bits, constants and validity. Write $\mu=\mu(r)$ for the cost of the chosen field multiplier. A cover of size $k$ assigns each edge to one of its selected endpoints. At each such endpoint, sum the retained-neighbor powers separately in $X$ and $Y$, then multiply these sums by the center powers in the opposite variables. This gives the proposed cutoff

```math
U=F+4rm+2k\mu+2r
```

for a graph with $m$ edges. The counterexamples below compare explicit unrestricted circuits with this same cutoff and shared template. Roadmap v42


<a id="rev5--4-2-a-no-circuit-below-the-specified-cutoff"></a>

##### 4.2 A NO circuit below the specified cutoff

Double subdivision replaces each old edge by a length-three path. Conditional on selecting the old vertex set $S$, an independent set can take one new internal vertex per old edge except on edges internal to $S$. Dropping an endpoint of every offending edge leaves an old independent set of size at least $|S|-e(S)$, where $e(S)$ counts those edges. Taking an old maximum independent set attains equality in the resulting optimum. Thus both independence and cover numbers increase by the old edge count.

Start from $t$ disjoint copies of $`K_4`$ at core budget $2t$. The subdivided graph has $N=16t$, $m=18t$, cover number $9t$ and trial budget $k=8t$. Give each copy 16 consecutive labels in the same local order. For local edge $i=(u,v)$, define $`L_i=X^uY^v+X^vY^u`$, write $`b_{ij}`$ for its mask bit in copy $j$, and put $w=(XY)^{16}$. Then

```math
P=\sum_{i=1}^{18}L_i\sum_{j=0}^{t-1}b_{ij}w^j.
```

This identity permits arbitrary row-dependent mask bits. From the shared power lists, $t-1$ field products give the nontrivial $w^j$, 36 form the two monomials per local edge, and 18 multiply the inner sums. The masks cost $18tr$. The inner additions cost $18(t-1)r$, the local additions $18r$, and the outer additions $17r$. The inner product and final validity gate use $2r$. The resulting bound $F+(t+53)\mu+(36t+19)r$ beats $U=F+16t\mu+(72t+2)r$ for $t\ge4$. Horner evaluation in $w$ gives a second count. Form $w$ once and use $t-1$ products to combine the coefficients $`\sum_i b_{ij}L_i`$, giving $F+(t+36)\mu+(36t+19)r$ for $t\ge2$. At 48 vertices this already saves $9\mu+91r$ at budget 24, with cover number 27.

A numerical instance removes any dependence on asymptotics. At $t=4$, take the field basis modulo $Z^6+Z+1$, so $r=6$, and use $p=4099$, requiring 13-bit seed words. A field product costs at most $36+25+10=71$ gates for partial products, coefficient collection and reduction. Two constants and 124 products supply both power lists. Modular addition on valid residues uses at most 174 gates, including the conditional subtraction of $p$. For each edge, 26 modular additions accumulate the contributions of the bits of the two nonconstant seed coefficients, starting at the constant coefficient. Each bit selects a fixed residue using only wires from that bit and zero. A comparison uses at most 66 gates. Thus $F=2+124(71)+72(26\cdot174+66)+3(66)+2=339{,}486$. The cutoff is **345,770** and the first NO circuit uses **344,511** gates. The margin is **1,259**. The identity proves equality with the writer on all $2^{57}$ addresses. The accompanying gate evaluator also agreed with direct evaluation on 2,250 sampled addresses. Gate construction and reported checks, v43 §1


<a id="rev5--4-3-computing-a-quadratic-mask-in-sublinear-size"></a>

##### 4.3 Computing a quadratic mask in sublinear size

Along a translated edge type its ID is affine in $j$. Substitution leaves a quadratic, so the circuit needs a constant number of sums

```math
\sum_{0\le j\lt t}[(aj^2+bj+c)\bmod p\lt k]w^j,\qquad t,k\le N.
```

These circuits compute masks from the seed directly. Set $L=\lceil N^{1/3}\rceil$. The lattice of triples satisfying $`A\equiv da,\ B\equiv db\pmod p`$ has determinant $p^2$. Divide its coordinate axes respectively by $L^5,L^2,L^5$. Its scaled determinant is at most four. Fixed-dimensional LLL returns a nonzero vector of bounded scaled length in time polynomial in $\log N$, after clearing rational denominators. For sufficiently large $N$, $d=0$ would force both short multiples $A,B$ of $p$ to vanish. Choosing the sign gives $1\le d=O(N^{5/3})\lt p$, $|A|=O(N^{2/3})$, and $|B|=O(N^{5/3})$. [Lenstra, Lenstra and Lovász, lattice reduction](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Lovasz/LovaszLenstraLenstrafactor.pdf)

Take $C=dc\bmod p$. An index is accepted precisely when some integer lift $`V_\ell(j)=Aj^2+Bj+C+\ell p`$ belongs to $`[0,dk)`$ and is divisible by $`d`$. Indeed $`V_\ell/d`$ must be the accepted residue, by invertibility of $`d`$ modulo $`p`$, and that residue determines a unique lift. The magnitude bound on $`V_\ell`$ gives $`|\ell|=O(N^{2/3})`$ after division by $`p`$. For each lift the inequality defines at most two integer intervals, found by binary searches on the monotone pieces. The divisibility condition supplies $`N^{o(1)}`$ disjoint residue classes by the argument below. Intersecting one class with one interval gives a progression with first index $`j_0`$, stride $`s`$ and length $`u`$. Its weight is $`w^{j_0}\sum_{i\lt u}(w^s)^i`$. Binary powering computes the power and partial sum together using $`(P,S)(P',S')=(PP',S+PS')`$, including empty progressions and $`w=0,1`$.

Factor $d$ once per edge type. Deterministic integer factorization costs $d^{1/4+o(1)}\le N^{5/12+o(1)}$ bit operations. Near-linear time-to-circuit simulation absorbs logarithmic overhead. All remaining arithmetic per progression uses polynomially many gates in $\log N$, including field multiplication and integer division. Padding the slots to seed-independent bounds gives $`C(T_2)\le N^{2/3+o(1)}`$. [Costa and Harvey, deterministic integer factorization](https://arxiv.org/abs/1201.2116) · [Pippenger and Fischer, oblivious simulation](https://scholarship.claremont.edu/hmc_fac_pub/597/)


<a id="rev5--4-4-fixed-degree-and-connected-instances"></a>

##### 4.4 Fixed degree and connected instances

For fixed $h\ge1$, put $R=h(h+1)/2$ and split each run into blocks of length $B=\lfloor N^{1/(R+1)}\rfloor$, allowing a shorter last block. Translate the index to $0\le x\lt B$, with local coefficients $`a_0,\ldots,a_h`$. The lattice $`A_i\equiv da_i\bmod p`$ for $1\le i\le h$ has determinant $p^h$. Divide its denominator coordinate by $B^R$ and axis $i$ by $p/B^i$. The scaled determinant equals one. LLL now yields $`1\le d\le D=O_h(B^R)`$ and $`|A_i|=O_h(p/B^i)`$. As before $d=0$ is impossible for large $N$. Every term $`|A_ix^i|`$ and the range width $dk$ are $`O_h(p)`$. Each block thus needs $`O_h(1)`$ lifts. Recursively locating sign changes of forward differences splits the degree-$`h`$ range condition into $`O_h(1)`$ monotone pieces for binary search.

For completeness, consider the roots of a lift polynomial modulo $q^v$ for a prime $q$. Strip common powers of $q$ from its coefficients and required precision. If the full precision disappears, accept the current residue class. Otherwise the reduction modulo $q$ is a nonzero polynomial of degree $m\le h$. For a residue root $u$ of multiplicity $s$, substitute $u+qy$. The coefficient of order $s$ has valuation exactly $s$, by expanding about $u$, and each higher coefficient has greater valuation. After stripping the new common power, the child's reduced degree is at most $s$. The sum of the multiplicities is at most $m$. Recursion consequently produces at most $h$ terminal residue classes and $`O_h(v+1)`$ nodes. Combining prime powers by the Chinese remainder theorem gives at most $h^{\omega(d)}=N^{o(1)}$ classes, since $d\ge\omega(d)!$. For $d=1$, use the whole interval.

Root finding at each node also fits the gate bound. The gcd with $Z^q-Z$ isolates the distinct linear factors. For odd $q$, split these by testing which roots map to nonzero quadratic residues under an affine map. A uniformly random affine map with both coefficients independent separates any pair with probability bounded below by an absolute constant. One list of $O(\log D)$ maps can be hardwired for every prime through $D$. Sample integer coefficients below $100D^2$ to retain constant separation probability after reduction at each prime. Greedily covering the polynomially many prime-and-pair triples constructs a list in polynomial preparation time. Bounded-degree gcds and modular powering then cost polylogarithmically many gates per test. For $q=2$ test both residues.

To factor every block denominator within the claimed size, store static factorization records through $D$. Sort them with the block queries, putting each static record first at its key, then propagate the most recent static payload by prefix scan. Sort back to query order. Sorting networks charge $`O_h((D+N/B)\mathrm{polylog}N)`$ gates including payload movement. The geometric sums and translations back to the original indices add $N^{o(1)}$ gates per block. The static factorization table gives $`C(T_h)\le N^{R/(R+1)+o(1)}`$, in particular exponent $6/7$ for cubics. Section 4.5 improves this bound by factoring only the denominators queried on the current seed. The dedicated quadratic proof improves the generic $3/4$ to $2/3$. Constants and the vanishing exponent may depend on fixed $h$. Unbounded degree with independent seed coefficients no longer gives logarithmic addresses in this format.

Finally, form a connected cubic ring from $t\ge3$ copies of $`K_4`$ minus one edge, linking the second degree-two port of each block to the first port of the next. An independent set can double a block only by taking both ports. Doubled positions are independent on the cycle, and choosing those ports at alternating positions plus one non-port everywhere else attains $\alpha=t+\lfloor t/2\rfloor$. After double subdivision $N=16t$ and $\tau-N/2=\lceil t/2\rceil$. This exceeds $\lfloor\sqrt N\rfloor$ by a linear amount for large $t$. Place the outgoing connector's two new vertices in its block's consecutive labels. Except for a constant-size wraparound seam, the edges again form a constant number of translated runs. Both size bounds apply. In particular every cutoff bounded below by $cN$ along these labelled NO graphs fails eventually, for each fixed $`c\gt 0`$. A cutoff assigning smaller values on these instances remains a separate possibility. Polynomial masks and the connected family, v43 §§2–3

<a id="rev5--mask-bounds"></a>

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← The question, the circuit model and the main implications](../00-introduction.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 5 · [Page 2 →](page-2.md)

<!-- navigation:end -->
