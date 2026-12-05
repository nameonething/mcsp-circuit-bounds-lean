<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Research reports](10-research-reports.md) · [Contents](../README.md) · [Verification ledger](../verification.md) · [Replay record, driver and sources →](12-replay-and-sources.md)

<!-- navigation:end -->

<a id="open"></a>

# Open proof obligations

The table below records the obligations posed by the supplied eight-part edition. The current status of the single-budget graph writer, budget-dependent numbering, grammar hardness image, and cryptographic assumptions appears in [Part 9](09-current-results.md#current-results) and the [verification ledger](../verification.md).

| Problem | What the proofs supply | What would resolve the outstanding question |
|---|---|---|
| Deterministic many-one NP-hardness of ordinary MCSP | A polynomial table writer, a YES circuit and an unrestricted NO argument under quantified record assumptions. | Prove sufficient premises unconditionally or give a different unconditional writer with both directions at the same computable cutoff. The proof must handle every source input. [Record construction](02-conditional-reduction/page-1.md#records-conditional-reduction) |
| Choosing record slices | On a NO graph, a hard hitting word forces at least one difficult nonimage slice. Keeping an accessible image readout accurate on each YES edge allows a polynomial-time algorithm to extract a cover. | Derive the hitting property from the other premises, or give a writer with the proved YES cost and a guaranteed NO lower bound that survives this cover test. [Hitting argument](02-conditional-reduction/page-1.md#records-uniquehittingwitness) · [Cover extraction](02-conditional-reduction/page-2.md#records-seeddependentslices) |
| Completing a hard partial table | Proof-address search converts short circuits into short predicting programs. For the masked-share source the minimum over all completions is asymptotic to $`M/\log_2 M`$, and a near-minimum completion yields a near-minimum satisfying assignment. | Exhibit a uniform writer for one suitable total table or give a different representation with an unrestricted NO lower bound. [Proof search](03-partial-tables-and-writers/page-2.md#writers-proofindexedtables) · [Completion optimum](03-partial-tables-and-writers/page-2.md#writers-sharppartialoptimum) |
| Explicit quadratic dispersal | H3 gives a uniform bit at polynomial support for all ordinary quadratic systems. Without H3, a sampled $`O(n^2)`$-bit key attains the sharp order $O(n^2)$ of support for rank-two lists at the weighted budget. | Obtain an unconditional uniform polynomial-time evaluator at sublinear entropy, for example by choosing a successful key deterministically. The affine-flat threshold and polynomial-degree bounds delimit two proposed approaches. [H3 theorem](06-quadratic-varieties/page-2.md#quad-postselection) · [Shared key](06-quadratic-varieties/page-2.md#quad-implicitseed) · [Sharpness for flats](06-quadratic-varieties/page-2.md#quad-affinethreshold) |
| Reachability in gate elimination | Sufficient structural conditions for balanced colors and a mass bound on certified leaves. | Prove adequate balance on enough leaves of every relevant small minimum circuit, with a recurrence that charges each loss. An arbitrary system of equations may be unreachable. [Reachable example](06-quadratic-varieties/page-1.md#quad-reachable-leaves) · [Leaf mass](06-quadratic-varieties/page-2.md#quad-weighted-leaves) |
| Improving the affine coefficient | The weight inequalities, tight traces, and product-masked disperser barrier show that bounded-horizon local choices and promise-semantic wire deduplication saturate at four, whereas global anisotropic cubic-kernel cutwidth already gives $`s_n\gt 4.6177n`$ on Li's extractor (written proof + rational certificate). | Formalize global cubic-kernel cutwidth or Hilbert-placement invariants in Lean, or combine the constructive 4-way pincer with a global bilinear non-factorability invariant. [Record attempt](07-affine-record.md#record-affine-record-attempt) · [Product-mask barrier](../../../research/proofs/minimal-circuit-4n-analysis.md) · [Anisotropic cutwidth](../../../research/proofs/anisotropic-cutwidth-46177.md) |
| Going beyond row evidence | The margin law determines the worst-case order for certificates consisting of rows at a quadratic gate budget. | A proof system using global structure or other evidence is a different possibility. Its soundness, witness size and verification time require separate proofs. [Hardness evidence](05-alternative-questions/page-1.md#questions-hardnessevidence) |

For Levin’s question, the remaining logical gap is already visible on a single proposed output. On a NO formula, soundness ranges over **every** legal gate list. A distinction visible to a fixed decoder, a short refutation system, an oracle circuit or a bounded-width test becomes an ordinary MCSP lower bound only after proving it survives unrestricted sharing and minimization. Conversely, a barrier proved for one writer leaves the existence question over all writers open.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Research reports](10-research-reports.md) · [Contents](../README.md) · [Verification ledger](../verification.md) · [Replay record, driver and sources →](12-replay-and-sources.md)

<!-- navigation:end -->
