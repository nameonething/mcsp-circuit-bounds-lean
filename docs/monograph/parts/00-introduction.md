<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[Contents](../README.md) · [Verification ledger](../verification.md) · [Background: the earlier monograph and the formal circuit model, page 1 →](01-foundations/page-1.md)

<!-- navigation:end -->

# Levin’s question and the Minimum Circuit Size Problem

**A monograph on circuit minimization, reductions from SAT and explicit quadratic dispersers**

**Levin’s question remains open.** Does a deterministic polynomial-time algorithm transform each SAT formula $\varphi$ into one explicitly written, fully labeled Boolean truth table $`T_\varphi`$ and an integer $`s_\varphi`$ such that $\varphi$ is satisfiable exactly when $`T_\varphi`$ has a circuit of at most $`s_\varphi`$ gates? This volume gives a conditional construction with that precise output format, proves limits on several concrete proposals, and identifies weaker ways to obtain the quadratic extraction needed by gate elimination. The strongest positive construction still requires quantitative hardness and proof-system assumptions. [Hirahara and Ilango, FOCS 2025](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf) · [Goldberg, Juvekar and Kabanets, 2026](https://eccc.weizmann.ac.il/report/2026/091/)

**Repository edition, 29 November 2026.** Part 9 records the tagged graph-cutoff theorem, exact matching and multiplexer minima, and the later graph, grammar, and hard-output results. [Current results](09-current-results.md#current-results) · [Contents](../README.md) · [Verification ledger](../verification.md)

<a id="contents"></a>

## Contents

- [The question, the circuit model and the main implications](#model)
- Part 1. [Background: the earlier monograph and the formal circuit model](01-foundations/page-1.md#foundations)
- Part 2. [A conditional reduction to one ordinary MCSP instance](02-conditional-reduction/page-1.md#records)
- Part 3. [Partial tables, total writers and unrestricted sharing](03-partial-tables-and-writers/page-1.md#writers)
- Part 4. [Graph encodings, equality of minima and SAT self-reduction](04-graph-encodings/page-1.md#selection)
- Part 5. [Alternative questions about hardness and exact synthesis](05-alternative-questions/page-1.md#questions)
- Part 6. [Quadratic varieties, finite witnesses and explicit extraction](06-quadratic-varieties/page-1.md#quad)
- Part 7. [The affine record attempt](07-affine-record.md#record)
- Part 8. [Related Lean work: the joshlf/pnp project](08-joshlf-pnp/page-1.md#pnp)
- Part 9. [The newest results](09-current-results.md#current-results)
- Part 10. [Research reports](10-research-reports.md#supplements)
- [Open proof obligations](11-open-problems.md#open)
- [Replay record, driver and sources](12-replay-and-sources.md#verification)

<a id="model"></a>

## The question, the circuit model and the main implications

This chapter introduces the question, fixes the circuit model and then states the main results. The first four sections need little background beyond the definition of NP. The remaining sections are a technical summary with exact statements.

<a id="model-question"></a>

### The question in plain terms

A Boolean function of $q$ inputs can be written out in full as a truth table with $2^q$ rows. The **Minimum Circuit Size Problem**, or MCSP, takes such a table $T$ and a number $s$. It asks whether some circuit with at most $s$ gates computes $T$.

MCSP is in NP, because a circuit of the claimed size can be checked against the table row by row. Whether MCSP is NP-complete is not known. This is Levin’s question, and it has been open since the 1970s.

The statement at the top of this page is the form studied here. Three of its requirements matter throughout.

- **Every entry of the table is written out.** Allowing unspecified entries gives a more general problem, for which hardness is easier to prove. Hirahara showed that this partial version is NP-hard under randomized reductions. [Hirahara, 2022](https://eccc.weizmann.ac.il/report/2022/119/download/)
- **There is one table and one cutoff.** The reduction is deterministic and many-one. It asks a single question and uses no random bits.
- **Any circuit counts.** The circuit may use every two-input gate, and it may reuse an intermediate result as often as it likes.

<a id="model-difficulty"></a>

### Why the question is hard

A reduction has two sides, and they are not equally difficult.

On a satisfiable formula the reduction must write a table that has a small circuit. This is the easier side, since it is enough to exhibit one circuit.

On an unsatisfiable formula it must write a table that has **no** circuit within the cutoff. That is a circuit lower bound for an explicitly given function. It has to hold against every circuit, including circuits that share gates in ways unrelated to how the table was built. An argument that defeats one natural family of circuits says nothing about the others.

Unconditional lower bounds of this kind are weak. The strongest ones for unrestricted circuits are linear in the number $n$ of inputs. This monograph works with two of them: a $3.05n$ bound for quadratic dispersers, whose proof is checked in Lean, and a $4n-O(\log n)$ bound for affine dispersers from a recent preprint. Most tables on $n$ inputs need about $2^n/n$ gates. A reduction has to certify hardness somewhere in that much larger range, and for tables that it writes itself.

The results below therefore take one of three forms: a reduction under stated hardness assumptions, an exact theorem about one specific construction, or a limit showing that a proposed approach cannot work.

<a id="model-contributions"></a>

### What this monograph does

- **A reduction under assumptions.** Under four stated assumptions, a deterministic polynomial-time algorithm maps each formula to one table and one cutoff. Satisfiable formulas give $C(T)\le s$ and unsatisfiable ones give $`C(T)\gt hs`$, for any fixed $h\ge1$. [Part 2](02-conditional-reduction/page-1.md#records)
- **Limits on natural variations.** Several changes to that construction, and several ways of writing one total table from partial information, are shown to fail under the stated premises or to imply a collapse such as $\mathrm P=\mathrm{NP}$ or $\mathrm{NP}=\mathrm{RP}$. [Part 2](02-conditional-reduction/page-1.md#records) · [Part 3](03-partial-tables-and-writers/page-1.md#writers) · [Part 4](04-graph-encodings/page-1.md#selection)
- **A graph encoding analysed exactly.** One fixed way of writing a graph as a table is studied in detail. On triangle-free graphs its cost in rectangles is exactly the number of edges plus the size of a minimum vertex cover. A polynomial-time rule that gives the correct circuit cutoff at every cover budget exists if and only if $\mathrm P=\mathrm{NP}$. [Part 9](09-current-results.md#current-results)
- **The functions that gate elimination needs.** The $3.05n$ bound applies to functions that are non-constant on every large set cut out by quadratic equations. Part 6 finds the order of the size at which such functions exist, shows that equations of a special rank-two form suffice, and constructs such functions under an assumption or from a sampled key. An unconditional uniform construction is open. [Part 6](06-quadratic-varieties/page-1.md#quad)
- **A question with a complete answer.** How many rows of a table must be shown in order to rule out every small circuit? At a quadratic gate budget the answer is determined up to a constant factor in the exponent, and it can be exponential. [Part 5](05-alternative-questions/page-1.md#questions)
- **A test of a proposed improvement.** A plan to improve the $4n$ bound by reweighting its potential is tested against the proof. The inequalities cap the reweighted potential at coefficient four. [Part 7](07-affine-record.md#record)

<a id="model-reading-guide"></a>

### How to read it

Every claim says how it is established. “Lean” means that a declaration or attached certificate was checked in the identified environment. A paper proof, a finite exhaustive computation, an upstream build record and an open hypothesis each have separate labels in this volume. The [verification ledger](../verification.md) lists the main claims with their labels.

- **For the newest results**, start with [Part 9](09-current-results.md#current-results).
- **For the conditional reduction**, read [Part 2](02-conditional-reduction/page-1.md#records), then [Part 3](03-partial-tables-and-writers/page-1.md#writers) and [Part 4](04-graph-encodings/page-1.md#selection) for its variations and their limits.
- **For circuit lower bounds**, read [Part 6](06-quadratic-varieties/page-1.md#quad) and [Part 7](07-affine-record.md#record).
- **[Part 1](01-foundations/page-1.md#foundations)** reproduces an earlier monograph, Revision 5, in full. Its chapter and page numbers are its own.
- **[Part 10](10-research-reports.md#supplements)** collects sixteen research reports, and [Open proof obligations](11-open-problems.md#open) says what would resolve each remaining question.

This edition incorporates Revision 5, the public Lean development, the project’s subsequent proof notes and the completed agent investigations.

<a id="model-circuit-model"></a>

### The circuit model

Let $C(T)$ be the minimum gate count of a single-output acyclic circuit that agrees with $T$ on every row. The full binary basis $`B_2`$ has all sixteen two-input Boolean operations, permits arbitrary fan-out and permits free constants and signed outputs in the main model. A primary-input permutation preserves $C$. For a $`q`$-bit address the input to the decision problem contains $2^q$ table bits. Thus for a polynomial-time reduction on a source of length $m$, the output address has $q=O(\log m)$ bits. Any auxiliary proof, list index, random string or key represented as address bits must fit within that total.

**Membership in NP.** A gate list is a witness. Evaluate it in topological order on all rows and compare with the supplied table. A decision tree selecting among the rows gives a circuit of size $O(2^q)$ using constant-size multiplexers, so even a very large binary cutoff admits a polynomial-length witness whenever the answer is YES. A deterministic many-one hardness proof would therefore establish NP-completeness. [Definition and circuit counting](01-foundations/page-5.md#foundations-repository-model)

| Model in a claim | Cost or quantifier that matters |
|---|---|
| Ordinary scalar MCSP | The solver may use any shared gate list, irrespective of the way the writer produced the table. It must compute every bit at once. |
| Partial scalar MCSP | A completion may choose each unspecified label. Writing one completion commits to those choices before the circuit is minimized. |
| Multi-output or side-table circuits | Shared preprocessing, output wires and oracle accesses have the costs specified by that theorem. A tag bit turns two tables into one function with its own optimum. |
| Affine disperser, quadratic disperser, quadratic extractor | The first hits affine flats. The second hits sufficiently large simultaneous quadratic zero sets. The third requires a stated number of points of each color on every such set. |
| Quadratic source | This is a distribution produced by a degree-two map. A large quadratic zero set need not contain the image of a high-entropy quadratic source. |
| Explicitness | A polynomial-time point evaluator uses time polynomial in $n$ on an $`n`$-bit point. Enumeration polynomial in the truth-table length $2^n$, a nonuniform good seed and a finite truth word are each weaker guarantees. |

<a id="model-main-proofs"></a>

### Where the main proofs lead

The rest of this chapter states the main results with their exact parameters. Each paragraph links to the full proof.

**One ordinary query under four premises.** For each fixed $h\ge1$, the record construction maps YES to $C(T)\le s$ and NO to $`C(T)\gt hs`$. Its premises cover a locally accessible hard key, an independent hard hitting word, an exponentially secure one-bit-stretch generator against nondeterministic tests, and a compact noninteractive witness-indistinguishable proof for the stated relation. The exact quantifier order, clocks, advice lengths, soundness and proof length are part of the theorem. The writer enumerates a polynomial-size list of candidate auxiliary words and filters out image words. Every surviving slice admits the common cover circuit on YES. On NO the hitting lemma guarantees a hard slice. Fixing the slice index then transfers its lower bound to the single emitted table. The published Hirahara–Ilango theorem proves conditional deterministic quasipolynomial-time nonadaptive hardness from different premises. [Complete one-query proof](02-conditional-reduction/page-1.md#records-conditional-reduction) · [Published theorem](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

The hard key may be specified by a randomized evaluator with a constant number of adaptive NP queries and short positive witnesses. On all but a $\rho$ fraction of the addresses its answers must have constant bias towards a truth table of description hardness at least $\delta 2^k$, with $`H_2(\rho)\lt \delta`$. A common fixed tuple of coin tapes gives an accurately approximating key. Storing the Hamming correction is cheaper than the original hardness budget. Block counts then certify the compiled key exactly. Independently, if hitting fails, a short hash seed isolates one accepting *computation* for an entire candidate hitting word. The strengthened proof uses the existing generator assumption and a new clock bound. The hitting-word lower bound remains an independent premise. [Randomized-key compiler](02-conditional-reduction/page-1.md#records-randomizedcertifiedkeys) · [Unambiguous hitting-word decoder](02-conditional-reduction/page-1.md#records-uniquehittingwitness)

**What happens if the writer keeps every slice.** On a YES hypergraph covered by one vertex, a preimage proof exposes the individual keys of almost every vertex. Under the record construction's key hardness assumption each retained generator-image slice already needs $\Omega(N/\log N)$ ordinary gates. Giving image slices constant values exposes the generator's off-range predicate via two records. More generally, suppose a publicly accessible slice predicts the hidden bit on at least three quarters of the unanimous records of every YES edge. A polynomial-time algorithm selects one influential endpoint per edge from the actual table. If the claimed YES gate bound holds, the selected vertices form a small cover. On NO every cover is large. Thus changing the labels on inconsistent records, even as a function of the seeds and proof, cannot provide this combination of guarantees under the baseline key premise. [Image-branch proofs](02-conditional-reduction/page-2.md#records-imagecompletions) · [Cover extraction from a seed-dependent slice](02-conditional-reduction/page-2.md#records-seeddependentslices)

**One total table from certified partial labels.** A short witness that an input carries a specified label gives the writer two tags. A circuit for the resulting table can be searched exhaustively for tags by a short program. If the certified rows have distribution mass $\alpha$, this program predicts with agreement at least $1/2+\alpha/2$. On YES, an extension of size $s$ and a guard of size $d$ give an ordinary cutoff of $s+d+2$. Finding sufficiently informative and cheap guards on a hard source is substantive. For independent masked graph records their optimal gate cost is governed to first order by graphic rank. For Hirahara's masked-share source, a cheaply described table exposing enough honest records would imply $\mathrm{NP}=\mathrm{RP}$ under the precise promises in the chapter. [Two-tag theorem](03-partial-tables-and-writers/page-2.md#writers-proofindexedtables) · [Optimal guard cost](03-partial-tables-and-writers/page-2.md#writers-graphcarerank) · [Honest-record obstruction](03-partial-tables-and-writers/page-2.md#writers-maskedsharecertificates)

**The minimum over all completions.** For Hirahara's masked-share construction, let $M$ be the minimum satisfying assignment weight times the raw key length per unit weight. On typical sampled keys the smallest *ordinary circuit over all exact completions* has $`(1+o(1))M/\log_2 M`$ gates, for positive minimum weight. The upper bound pools all selected key words in one memory. The lower bound recovers a satisfying assignment from the completion's values. Given the keys and any completion within a fixed factor $a$ of optimum, this polynomial-time algorithm returns an assignment within $a+o(1)$ of the minimum weight. An ordinary many-one reduction still needs to print one suitable completion on its own. [Gate optimum and exact assumptions](03-partial-tables-and-writers/page-2.md#writers-sharppartialoptimum) · [Assignment and description bounds](03-partial-tables-and-writers/page-2.md#writers-hybridassignmentextraction)

**How far affine extraction reaches on arbitrary rank-two systems.** At entropy $`\log_2(3/2)n+O(\log n)`$, a single uniform polynomial-time bit gives each color on at least $`30\%`$ of every sufficiently large rank-two variety, with an explicit finite size threshold. Near this rate from below, intersections of affine product equations can have no logarithmic-dimensional affine flat and can put vanishingly little mass under every logarithmic-entropy sumset source. Thus the leading rate for guaranteeing a large affine flat is sharp. For sublinear entropy, a random cubic works at $O(n^{2/3})$ entropy and the weighted equation budget with failure probability $2^{-\Omega(n^2)}$. A uniform selection of its coefficients is open. Any universal subexponential-support disperser at that budget requires at least $(2.136736358\ldots-o(1))n$ AND gates even with free affine operations. [Rank-two extractor and random cubic](06-quadratic-varieties/page-2.md#quad-ranktwoentropy) · [Sharp threshold and higher ranks](06-quadratic-varieties/page-2.md#quad-affinethreshold) · [AND bound](06-quadratic-varieties/page-2.md#quad-andinterpolation)

**An exact obstruction for the weighted two-biclique writer.** On the nine-point progression example, the extra swap control changes the optimum by exactly one gate. On the triangles of $`K_6`$, the two orientations have opposite SAT answers and equal minima. The stronger theorem takes *arbitrary and independent* formulas $A,B$ and constructs $R,S$ preserving their respective answers, with tables equal after permuting primary address inputs. If $A$ is YES and $B$ is NO, the two correct cutoffs obey $`s(R)\ge C(T_R)=C(T_S)\gt s(S)`$. Apply the construction to the two restrictions of each successive SAT variable, keep the branch with larger cutoff and check the final assignment. This proves that a correct deterministic polynomial-time formula-dependent cutoff for this writer implies $\mathrm P=\mathrm{NP}$. The proof accommodates fixed propagation width, a specified $O(\log\log M)$ range, first-occurrence naming, sorted literal positions and removal of duplicate clauses. It requires the paired block order. A bounded-error randomized cutoff with the stated acceptance gap would give $\mathrm{NP}=\mathrm{RP}$. [Finite swap rule](04-graph-encodings/page-1.md#selection-weighted-pair-swap-rule) · [Two-instance construction and proof](04-graph-encodings/page-1.md#selection-independentswapcutoffs)

**What one table read buys.** With independent $`L`$-bit element and set keys and a common anchor element, zero reads require $uL$ advice bits, one read requires exactly $\tau L$, and two nonadaptive reads require exactly $L$. Here $u$ is the number of elements and $\tau$ is the minimum cover size. This is a sharp positive result in a charged-access model. Coding both tables into one ordinary scalar table changes the minimization problem. Paired inputs with equal or nearly equal ordinary optima obstruct the corresponding cutoff, and independent keyed layers can be jointly synthesized at essentially their total information divided by its logarithm under the local decoding and padding hypotheses. [One-read theorem](03-partial-tables-and-writers/page-1.md#writers-one-read-set-cover) · [Tagged tables](03-partial-tables-and-writers/page-1.md#writers-tagged-incidence-tables) · [Independent layers](03-partial-tables-and-writers/page-1.md#writers-layered-tables)

**The exact quadratic frontier.** Let $V$ range over common zero sets of at most $K$ binary quadratic equations. A $`(K,s)`$-disperser takes both values on every $|V|\ge s$. A $`(K,s,b)`$-extractor takes each value at least $b$ times there. Flipping fewer than $b$ rows preserves dispersal. For $s\ge1$, $4s\le2^t$ and $50K\ge102n+50$, the kernel-checked weighted theorem gives

```math
61n\ \le\ 20C(f)+102t .
```

The specialized induction needs only equations $ab+c=0$ with $a,b,c$ affine, equivalently equations of polar rank at most two. At the displayed linear budget the optimum existence threshold for dispersal has order $n^2$ in this restricted class. In the unrestricted quadratic class it has order $n^3$, and order $n^3+b$ with multiplicity $b$, in the stated range. The larger counting threshold and the smaller specialized threshold refer to different families of sets. A uniform point evaluator with $s=2^{o(n)}$ for all eligible rank-two lists gives $3.05n-o(n)$ by this proof. [Checked theorem and rank-two counts](06-quadratic-varieties/page-1.md#quad-rank-two-gate-elimination) · [Unrestricted threshold](06-quadratic-varieties/page-3.md#quad-cubicthreshold)

For some classes the point evaluator is already explicit. Examples include systems with a small common space of factor directions, systems with small linear separators, and varieties whose fixed field-coordinate projection contains a bounded-degree curve. For a curve of degree at most $D$, the character construction guarantees at least $0.3q/D$ distinct points of each color at the stated field size. A relative guarantee on the entire variety additionally needs control of the projection fibers. The block protocol obstruction shows how combining separately computed summaries can leave a large monochromatic variety. These geometric conditions matter even when a function already has a strong ordinary gate lower bound. [Structured systems](06-quadratic-varieties/page-1.md#quad-structured-extractors) · [Linear separators](06-quadratic-varieties/page-1.md#quad-linear-separators) · [Character on curves](06-quadratic-varieties/page-3.md#quad-fieldcurvecriterion) · [Block obstruction](06-quadratic-varieties/page-3.md#quad-blockcombiner)

**The affine record is a separate benchmark.** Mishra and Santhanam’s revised preprint gives an explicit $4n-O(\log n)$ ordinary gate lower bound through affine dispersers. For the record-attempt plan, the creation and release inequalities imply $c\le2w+2u-p$ and $u\le2w+p$, hence $(c-u)/w\le4$ for the proposed reweighting with $`w\gt 0`$. Long tight sequences can occur in explicit circuits, including circuits computing an affine disperser at logarithmic dimension. The constructions allow redundant gates. A structural property of *minimum* circuits could therefore change what can be proved. [Revised preprint](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/) · [Record-attempt proofs](07-affine-record.md#record-affine-record-attempt)

**A tractable alternative to the decision question.** Let $`b_s(T)`$ be the fewest labeled rows of $T$ that together exclude every circuit of size at most $s$. At $s=q^2$, let $D(q,A)$ be the maximum such minimum over tables on $q$ inputs with $`C(T)\gt Aq^2`$. Uniformly for $1\le A\le q$, the proof gives $`\log_2 D(q,A)=\Theta(\log_2 q+q/A)`$. In particular, exponentially many labeled rows can be necessary even when a table exceeds a quadratic budget by a fixed factor. This restricts certificates whose evidence consists of individual rows. It gives an exact question with a quantitative answer that does not require first settling NP-hardness. [Margin law](05-alternative-questions/page-1.md#questions-marginlaw) · [Balanced examples](05-alternative-questions/page-1.md#questions-graphfingerprints)

**Equivalence at polynomial support.** Write $N=p+\binom p2$. Map $`x\in\mathbb F_2^p`$ to $`J(x)=(x,(x_ix_j)_{i\lt j})`$. Its image has $N-p$ defining rank-two equations, and every quadratic on $x$ becomes an affine form on $J(x)$. For any ordinary quadratic system, a basis of its span uses at most $N+1$ equations. Thus its lifted zero set has the same size and is cut out by at most $2N-p+1$ rank-two-or-affine equations. A universal rank-two disperser at the weighted budget pulls back to a disperser for unrestricted quadratic systems. The reverse follows by inclusion. Uniform explicit existence at **some polynomial support threshold** is therefore equivalent in the two models. An $O(N^d)$ rank-two threshold becomes $O(p^{2d})$. For a subexponential bound in $p$ this argument needs $`\log_2 s_R(N)=o(\sqrt N)`$ on the lifted lengths. The equivalence establishes neither construction. [Transfer proof](06-quadratic-varieties/page-3.md#quad-sidonpatch)

The same map gives a positive example and a counterexample for one explicit bit. Its image is a Sidon set, so altering a sumset extractor only there changes the error on the sum of two independent min-entropy-$`k`$ sources by at most $`\sqrt{3}\,2^{-k/2}`$. Using the field-curve bit on that image gives at least 30% of each color on every member of a family of $2^{\Omega(\sqrt n)}$ lifted BCH varieties, while preserving affine dispersal at logarithmic dimension. The resulting bit meets the published $4n-O(\log n)$ ordinary lower bound. An even-parity choice of field constants nevertheless gives a legal monochromatic variety of size $2^{\Omega(\sqrt n/\log n)}$ for precisely the same bit. [Construction, balance and explicit failure set](06-quadratic-varieties/page-3.md#quad-sidonpatch)

<a id="model-seed-selection"></a>

### Seed selection and entropy

**The remaining choice of a seed.** In the record construction the writer can use one $`O(\log m)`$-bit advice string for every source input of length $m$. This holds for $\mathrm{NP}\cap\mathrm{coNP}$ sources under the certified key, demi-bit and proof-system hypotheses. For SAT the proof additionally assumes exponential hardness in $\mathrm E$ against circuits with a $`\Sigma_2^{\mathrm P}`$ oracle. The independent hard hitting word is unnecessary for this advised version. Choosing a successful seed in deterministic polynomial time for the uniform SAT reduction remains open. [Length-advice theorem](02-conditional-reduction/page-2.md#records-globalseed)

**The quadratic target under one existing hypothesis.** The assumed exponentially secure demi-bit in H3 yields the nondeterministic circuit lower bound needed by Ball, Chattopadhyay, Gurumukhani, Shaltiel and Zhao. Their extractor gives a uniform polynomial-time bit and a constant $A$ such that each color occupies at least $3/8$ of every quadratic variety of size at least $n^A$ for all large $n$. It allows any number of equations of any polar rank. Unconditionally, a single sampled $`O(n^2)`$-bit key works simultaneously at $O(n^2)$ support for the weighted rank-two budget with probability $1-2^{-\Omega(n^2)}$. Its point evaluator takes polynomial time, and its Boolean degree is $O(\log n)$. The latter result still needs a good key for each length. [Conditional construction](06-quadratic-varieties/page-2.md#quad-postselection) · [Sampled construction](06-quadratic-varieties/page-2.md#quad-implicitseed)

**A single randomized query for entropy.** Given a sampling circuit, the writer prints the bits of independent samples as one ordinary scalar table. Its minimum circuit size distinguishes Shannon entropy at most $k$ from entropy at least $(1+\eta)k$, for any fixed $`\eta\gt 0`$ in the stated range, with high probability. The upper bound uses a small circuit for typical samples whose descriptions the writer never computes. The source is a statistical promise problem in SZK. A reduction from SAT to that promise is a separate open step for this approach. [Entropy-gap reduction and its source promise](03-partial-tables-and-writers/page-3.md#writers-canonicalcolumns)

<a id="model-finite-benchmarks"></a>

### Selected finite benchmarks

| Instance | Certified conclusion | Boundary |
|---|---|---|
| Five-bit trace cubic, `0xE25CCF42` | Optimal thresholds 14 for one point per color and 15 for two, for every $K\ge5$. | This is an optimum over all five-bit tables. [Classification](06-quadratic-varieties/page-5.md#quad-fivebitsearch) |
| Six-bit balanced cubic, `0xc2f161c47adf83b0` | Sharp thresholds 24 and 26 for this table for every $K\ge3$. | Three equations witness each failing predecessor. The six-bit weighted inequality at these thresholds gives no positive gate bound. [Proof and witnesses](06-quadratic-varieties/page-5.md#quad-six-bit-example) |
| The supplied 14-input cubic pair | Revision 5 gives equal unrestricted minima in the interval $`[25,84]`$ and rules out 267 of 364 nonlinear first-gate signatures at size 25 for each table. | An interval and a filter on candidate circuits. [Benchmark](01-foundations/page-2.md#rev5--benchmark) |
| Two-biclique swap controls | Nine-point row minus column is one gate. The $`K_6`$ difference is zero. | The replay compares 4,194,304 and 16,777,216 packed table entries respectively. [Finite certificates](04-graph-encodings/page-1.md#selection-weighted-pair-swap-rule) |
| BCH curve over $`\mathbb F_{65536}`$ | At least 8,849 points of each color on every invertible field-affine placement in four words for the specified bit. The identity placement has 21,860 ones. | The universal statement uses the character estimate. The replay counts the identity placement. [Field calculation](06-quadratic-varieties/page-3.md#quad-fieldcurvecriterion) |

The original Revision 5 text is preserved below with integrated navigation. Its source SHA-256 is `0609a0f99bd6519441dd37faa5e95aa76ba071c2932021158e120c526243e17f`. Its chapter and page references describe that edition. Later sections state the advances and narrower hypotheses explicitly.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[Contents](../README.md) · [Verification ledger](../verification.md) · [Background: the earlier monograph and the formal circuit model, page 1 →](01-foundations/page-1.md)

<!-- navigation:end -->
