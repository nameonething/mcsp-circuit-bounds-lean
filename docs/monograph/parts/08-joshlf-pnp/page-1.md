<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← The affine record attempt](../07-affine-record.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 2 · [Page 2 →](page-2.md)

<!-- navigation:end -->

<a id="pnp"></a>

# Part 8. Related Lean work: the joshlf/pnp project

The applicable lemmas concern the full binary basis, ordinary circuit descriptions and proof interpolation. Several superficially similar claims change the basis, use a different quantity or carry a range-avoidance hypothesis. The pinned audits and counterexamples state what can transfer.

- [The ordering-principle update and an ordinary circuit for clause selection](#pnp-orderingupdate)
- [The Buss–Pudlák update and the scope of the source audit](#pnp-pnp-latest)
- [What the threshold-Frege update contributes to MCSP](#pnp-pnp-update)
- [What the linked repositories contribute](#pnp-earlier-results)
- [What the pinned repository proves for ordinary circuits](#pnp-repositoryaudit)
- [A constant affine flat for the 18-state candidate](#pnp-complementarypairs)
- [A direct range generator for ordinary scalar MCSP](#pnp-directrange)
- [Ordinary MCSP as membership in the direct generator's range](#pnp-paddedrange)
- [A single one-bit-stretch generator for ordinary MCSP](#pnp-taggedrange)
- [A linear-length reduction to the direct range family](page-2.md#pnp-linearpadding)
- [A quadratic extractor gives a robust $`4n`$ circuit bound](page-2.md#pnp-quadaffinebridge)
- [Padding the local potential witnesses inside a disperser](page-2.md#pnp-livedisperserbarrier)
- [The upstream Lean proof of the four-gate coefficient](page-2.md#pnp-upstreamfourn)
- [What the new algebraic modules prove](page-2.md#pnp-algebraicmodels)
- [What the new proof-complexity modules give MCSP](page-2.md#pnp-proofbarriers)
- [What transfers from joshlf/pnp](page-2.md#pnp-currentrevision)

<a id="pnp-orderingupdate"></a>

### 8.1  The ordering-principle update and an ordinary circuit for clause selection

Revision `84a0f269c2c8dd85e2f3df202723f4263c7c32e0` of joshlf/pnp adds an explicit separation between tree-like, regular and general DAG resolution. It gives a useful test case for any proposal that turns proof-search hardness into ordinary circuit-minimization hardness. Its falsified-clause *search relation* is hard for read-once branching programs on the guarded family, while an ordinary scalar circuit of size $O(k^3)$ can test whether a supplied clause index is the first falsified one under a given assignment. [Commit and changed files](https://github.com/joshlf/pnp/commit/84a0f269c2c8dd85e2f3df202723f4263c7c32e0)

**What the declarations say.** On any CNF, `regularRes_searchROBP_equiv` converts a regular-resolution proof into a falsified-clause search read-once branching program of at most the same size. The reverse conversion preserves size exactly. On the unguarded ordering-principle CNFs $`GT_n`$ the repository constructs a regular refutation of size at most $3n^3+n$ for $n\ge1$ and proves every tree refutation has at least $2^{n-1}$ leaves. Its guarded $GT'$ family on $(27k)^2$ variables has a general DAG refutation of size at most $300000k^3$ for $k\ge1$, while every search read-once branching program and every regular refutation have size at least $2^{\lfloor\max(k-4,0)/6\rfloor}$. The polynomial upper and exponential lower bounds here measure different models of a refutation or a search procedure. [Regular-resolution equivalence](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/PNP/RegularResAndROBP.lean#L1401-L1414) · [Unguarded regular upper bound](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/PNP/OrderingPrincipleSeparation.lean#L881-L891) · [Tree lower bound](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/PNP/OrderingPrincipleSeparation.lean#L1204-L1216) · [Guarded DAG upper bound](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/PNP/RegularVsDAGResolution.lean#L906-L910) · [Guarded lower bounds](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/PNP/RegularVsDAGResolution.lean#L1809-L1839)

**Ordinary scalar construction.** Take any unsatisfiable CNF with $m\ge1$ clauses in a fixed order and $L$ literal occurrences. On assignment $x$, compute one bit $`v_i`$ per clause saying that all its literals are false. This costs at most $2L$ gates including negations. An empty clause gives a constant output. Define $`p_0=0`$, $`z_i=v_i\land\neg p_{i-1}`$ and $`p_i=p_{i-1}\lor v_i`$ for $i=1,\ldots,m$. The $`z_i`$ form a one-hot representation of a valid answer to the search problem since some clause is false. These recurrences take at most $2m$ ordinary binary gates. Put $`t=\lceil\log_2 m\rceil`$. Padding with zeros, a binary multiplexer tree selects $`z_i`$ from the $`t`$-bit tag for $i-1$ at cost at most $3(2^t-1)$. The resulting single-output function takes the assignment and the tag as primary inputs and is one exactly at the first falsified clause. A binary-index multi-output circuit can also be obtained by OR-ing the relevant $`z_i`$ for each output bit at additional cost $O(m\log m)$. In either implementation the assignment bits may fan out and be read repeatedly.

In the guarded family there are $O(k^3)$ literal occurrences. The cubic number of cycle clauses have width four, the pair clauses have width two and the $27k$ no-maximum clauses have width $O(k)$. Thus the displayed ordinary scalar circuit has $O(k^3)$ gates at the very same parameters as the read-once lower bound. Equating these two circuit measures would give a false inference. Also, printing the assignment-indexed truth table directly would take at least $2^{(27k)^2}$ bits. A reduction from a polynomial-length formula would need a shorter addressing scheme as well as a new unrestricted soundness argument. [Guarded formula definitions](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/PNP/RegularVsDAGResolution.lean#L345-L376)

The same revision revises the cut-free first-order sequent calculus and its syntactic Herbrand witness extraction. The input for that extraction includes a proof object. The ordinary MCSP writer considered here receives a SAT instance and has to write entries without being supplied a refutation of a NO input. [Herbrand development](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/PNP/HerbrandAndCutFreeLKCore.lean)

**Verification.** Hashing the unmodified Git blobs against the two committed inventories gives 501 of 501 matching proof inputs and 547 of 573 matching release files. The 26 release discrepancies comprise four documentation and 22 source-inventory paths. The upstream record reports a successful build of 3,309 jobs and an axiom audit of 160,460 declarations. The local replay checks the inventories. These compilation and declaration totals are upstream reports. [Proof-input manifest](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/verification/check-stamp.json) · [Release inventory](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/docs/verification.json) · [Upstream build log](https://github.com/joshlf/pnp/blob/84a0f269c2c8dd85e2f3df202723f4263c7c32e0/verification/build.log)

<a id="pnp-pnp-latest"></a>

### 8.2  The Buss–Pudlák update and the scope of the source audit

This earlier audit covers revision `ad66f533be32f7469cd7b8918bb8a21591f101ea`. Its three new modules formalize Prover–Liar games and their relation to tree, DAG and bounded-depth Frege systems. They are relevant to attempts to extract computational objects from proof systems. A new step would be needed to turn such a proof-length or game-depth bound into a lower bound for every ordinary circuit computing a fixed total output table. The feasible-interpolation counterexample in the following section gives a concrete instance of that distinction. [Commit and changed modules](https://github.com/joshlf/pnp/commit/ad66f533be32f7469cd7b8918bb8a21591f101ea) · [New equivalence module](https://github.com/joshlf/pnp/blob/ad66f533be32f7469cd7b8918bb8a21591f101ea/PNP/BussPudlakFregeGameEquiv.lean)

I hashed the unmodified Git blobs against both manifests. All **498 of 498 proof inputs** matched. In the separate release inventory, **544 of 570** entries matched. The other 26 were four paths under `docs/` and 22 under `source/`. Upstream’s build log records 3,306 completed jobs, and its audit reports 159,562 declarations with the three permitted Lean axioms. This is a local check of file identity and the recorded upstream results. The independent local proof replays listed in this volume concern specific results. [Proof stamp](https://github.com/joshlf/pnp/blob/ad66f533be32f7469cd7b8918bb8a21591f101ea/verification/check-stamp.json) · [Release inventory](https://github.com/joshlf/pnp/blob/ad66f533be32f7469cd7b8918bb8a21591f101ea/docs/verification.json) · [Upstream build log](https://github.com/joshlf/pnp/blob/ad66f533be32f7469cd7b8918bb8a21591f101ea/verification/build.log)

<a id="pnp-pnp-update"></a>

### 8.3  What the threshold-Frege update contributes to MCSP

The update from `4848bcdd` to `0ed88338` adds one commit and three Lean modules on the size of propositional refutations. It supplies stronger ways to prove certain CNFs unsatisfiable. The commit contains no change to the QBF strategy, ordinary circuit size, MCSP or disperser lower-bound modules. The relevant open step for Levin's question is still to construct a complete scalar truth table in deterministic polynomial time and control its minimum ordinary circuit size on both outcomes of the source problem. [Pinned comparison](https://github.com/joshlf/pnp/compare/4848bcdd9c48362e5e1becac581828f7f8bee7b4...0ed883384ef2ab415f9c2c74daaa666a9198aab4)


<a id="pnp-pnp-update--the-new-theorems"></a>

#### The new theorems

- The pigeonhole CNF with $n+1$ pigeons and $n$ holes has a threshold-Frege refutation at alternation depth one with at most $10^6(n+2)^{11}$ proof symbols. The same CNF needs at least $2^n$ nodes in tree-like resolution. At every fixed AC⁰-Frege depth $d$, the file also gives a superpolynomial symbol lower bound once $n\ge 4^{5^{d+2}}$. The number measured in all three comparisons is the length of a refutation in its indicated proof system. [Threshold upper bound](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/TC0FregeCore.lean#L3425-L3430) · [Two lower bounds](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/TC0FregeSimulations.lean#L178-L195)
- Depth-$`d`$ AC⁰[2]-Frege admits a translation to depth-$`(3d+8)`$ threshold Frege. The direct parity-resolution translation has a $2^w$ term for maximum input-clause width $w$. The hierarchy theorem covers each fixed width and covers unary Cutting Planes. Its predicate `PSimulates` bounds the size of an existing target proof by a polynomial in source-proof size, CNF size and variable count. An efficient proof-finding algorithm would require a separate construction. [Parity and width bounds](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/TC0FregeParitySim.lean#L2920-L2943) · [System comparisons](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/TC0FregeSimulations.lean#L3472-L3484) · [Definition of simulation](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/BussFregePHPPolyProof.lean#L823-L828)


<a id="pnp-pnp-update--a-counterexample-to-transferring-refutation-lower-bounds"></a>

#### A counterexample to transferring refutation lower bounds

The repo's earlier feasible-interpolation theorem gives a genuine circuit upper bound. For a split CNF $A(x,z)\land B(y,z)$, a DAG-resolution refutation of $t$ steps gives an AND/OR/NOT circuit of size at most $3t+1$. Its output is zero wherever $A$ has a witness and one wherever $B$ has a witness. If the two projections cover every $z$, this fixes a complete scalar table. The earlier QBF module identifies the same separator with the relevant universal strategy. [Split and projections](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/BoundedDepthFregeAndInterpolation.lean#L126-L145) · [Circuit extraction](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/BoundedDepthFregeAndInterpolation.lean#L1542-L1552) · [QBF specialization](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/QBFStrategyAndSeparations.lean#L2052-L2062)

Take the four-dimensional grid Tseitin CNF as $A(z)$, the empty conjunction as $B(z)$, and designate every variable shared. Concatenation recovers the original CNF. $A$ is unsatisfiable and $B$ is true everywhere, so the unique separator is the constant-one truth table. It costs zero gates in the target B₂ model with signed constant output. Yet every DAG-resolution refutation has at least $2^{\lfloor m^2/4096\rfloor}$ steps, and the new depth-26 threshold-Frege refutation has at most $C m^{180}$ symbols for an explicit constant $C$, for each $m\ge2$. Thus even totality and an exponential refutation lower bound together permit the smallest possible scalar circuit. A hardness certificate using interpolation needs an independent lower bound on the separator, or an additional theorem for a specially chosen family of splits. [Unsatisfiability and resolution lower bound](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/DAGResolutionWidthSize.lean#L4631-L4658) · [New threshold-Frege upper bound](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/TC0FregeSimulations.lean#L343-L350)

The obstruction also holds with two nonempty projections of equal size. Write $H(w)$ for that grid CNF and add a shared bit $u$. Set $`A(u,w)=\bigwedge_{C\in H}(\neg u\lor C)`$ and $B(u,w)=(u)$. The unique separator is the input wire $u$, again zero gates. Restricting $u=1$ in any DAG-resolution refutation of $A\land B$ gives a refutation of $H$ with at most as many steps, so the same exponential lower bound holds. Half of all rows now carry each label, for arbitrarily large complete tables. [Restriction preserves refutations](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/DAGResolutionWidthSize.lean#L1250-L1255) · [Restriction cannot increase proof length](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/PNP/DAGResolutionWidthSize.lean#L992-L1001)


<a id="pnp-pnp-update--verification"></a>

#### Verification

I recomputed SHA-256 directly over the pinned Git blob bytes. **All 495 proof-input entries matched**, including the three new modules. The upstream log records Lean 4.34.0, 3,303 successful build jobs, and an audit of 156,325 declarations under the stated three-axiom allowlist. This review checked the sources, hashes and upstream build records. It did not rerun the Lean build. [Proof-input manifest](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/verification/check-stamp.json#L454-L456) · [Build log](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/verification/build.log#L1-L7) · [Environment and toolchain](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/docs/verification.json#L2-L12)

The broader release inventory had 541 exact matches out of 567 at the new pin and 538 out of 564 at the previous pin. The same 26 entries differed at both pins, with identical expected and actual hashes across the two commits. Four are under `docs/` and 22 under `source/`. For example the inventory's SHA-256 for `docs/FOLLOWUP.md` starts `0d3ee595`, while its canonical Git blob hashes to `478cee68`. Every newly listed module matched in both the proof manifest and the release inventory. [Inventory entries for the new modules](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/docs/verification.json#L525-L527) · [Example inventory discrepancy](https://github.com/joshlf/pnp/blob/0ed883384ef2ab415f9c2c74daaa666a9198aab4/docs/verification.json#L574)

<a id="pnp-earlier-results"></a>

### 8.4  What the linked repositories contribute

<a id="pnp-earlier-results--full-basis-circuit-lemmas-in-joshlf-pnp"></a>

#### Full-basis circuit lemmas in joshlf/pnp

We audited commit 5716b2a4c7b2c8344b2681bb6a739707248cbe29 of joshlf/pnp and its successor 4848bcdd9c48362e5e1becac581828f7f8bee7b4. All 489 hashes in the first build stamp and all 492 in the second matched the corresponding Git blobs. The five reviewed MCSP source files were byte-identical across these revisions. The authors report a successful Lean 4.34.0 build and axiom audit. Our check of that repository was source and manifest verification. The rank-two extension in these notes was compiled separately against nameonething/mcsp-circuit-bounds-lean using Lean 4.36.0. [Updated upstream verification record](https://github.com/joshlf/pnp/blob/4848bcdd9c48362e5e1becac581828f7f8bee7b4/docs/verification.json) · [Rank-two extension](../../sources/rank-two-lean.md#src-ranklean-rank-two-patch)

| Finding | Relevance |
|---|---|
| Weighted MOD 3 | The full binary basis gives a $2n-3$ lower bound. The $3n-5$ statement uses the unate basis. [Full-basis theorem](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ExplicitDisperserLinearBounds.lean#L1032-L1035) |
| XOR/XNOR prefix | When the suffix sees all the required exit wires and the output disperses on every dimension-$`d`$ affine flat, those wires have rank at least $n-d+1$. Agreement on the common nullspace gives the proof. [Prefix-rank theorem](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ExplicitDisperserLinearBounds.lean#L2726-L2754) |
| Circuit-list range | Escaping a particular enumerator is equivalent to exceeding a stated circuit cutoff. The displayed construction searches for a hard table exhaustively. An efficient avoider remains a separate algorithmic requirement. [Range equivalence](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/AvoidAndIntuitionisticBounds.lean#L865-L879) |
| Proposed explicit disperser | Requiring exactly one 1 per consecutive triple and zero on the leftover bits fixes the weight and precludes three consecutive ones. The function is constant on all $3^{\lfloor n/3\rfloor}$ such inputs. Each triple can be imposed with one affine odd-parity constraint and pairwise quadratic products requiring zero. [Candidate definition](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/NearMaxCircuitAndLinearBounds.lean#L3353-L3363) |
| Four-gate chain and the affine record | The chain's specified circuit contains four gates per block and outputs constant false. Its minimum is zero under the repository's free-constant convention. A separate formalization proves a $4n-9d$ lower bound for affine dispersers. [Chain definition](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ExplicitDisperserLinearBounds.lean#L3365-L3375) · [Formal affine bound](https://github.com/cslib-community/cslib-frontier/blob/f0da4a6cdef9451d741655c6c17af4192c4f439c/CslibFrontier/Computability/Circuit/Boolean/AffineDisperser4n.lean#L150-L169) |
| Reduction time | The relation named PolyPrimrecReduces requires a primitive-recursive function and bounds its output length by a polynomial. A Karp reduction also needs a polynomial running-time bound, and Levin's question requires the direction from SAT to ordinary MCSP. [Exact definition](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/SATCertificate.lean#L4374-L4377) |
| Algebraic and proof modules | IPS soundness supplies a finite refutation interface. The determinant circuit over the binary field also computes permanent parity, which is zero on the affine flat obtained by setting a row to zero. The Tseitin-family rank bound concerns refutation complexity of formulas whose Boolean function is constant false. [IPS soundness](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/IdealProofSystemCore.lean#L1654-L1658) · [Determinant circuit](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/JerrumSnirMonotoneSeparations.lean#L1977-L1987) · [Tseitin theorem](https://github.com/joshlf/pnp/blob/5716b2a4c7b2c8344b2681bb6a739707248cbe29/PNP/ChvatalGomoryRankBounds.lean#L2245-L2255) |


<a id="pnp-earlier-results--what-the-qbf-update-adds"></a>

#### What the QBF update adds

Suppose the projections of a split CNF $A(x,z)\land B(y,z)$ partition all the inputs $z$ of a total function $f$, with the $A$ side giving its zero inputs. A DAG-resolution refutation of $t$ lines yields an ordinary circuit of size at most $3t+1$ for $f$. Feasible interpolation gives the AND/OR/NOT circuit. The newer theorem identifies its value with a universal player's response in a quantified Boolean formula. This supplies an upper-bound certificate when such a partition and proof are available. [Interpolant size and semantics](https://github.com/joshlf/pnp/blob/4848bcdd9c48362e5e1becac581828f7f8bee7b4/PNP/BoundedDepthFregeAndInterpolation.lean#L1542-L1552) · [New strategy theorem](https://github.com/joshlf/pnp/blob/4848bcdd9c48362e5e1becac581828f7f8bee7b4/PNP/QBFStrategyAndSeparations.lean#L2052-L2062)

For a counterexample to the converse in the same proof system, put every variable in the shared block, use the unsatisfiable grid-Tseitin formula for $A$, and let $B$ be the empty conjunction. The unique total separator is constant one and costs zero ordinary gates. The combined formula still requires at least $2^{\lfloor m^2/4096\rfloor}$ DAG-resolution lines under the grid theorem's parameter conditions. The newer QParity family gives another illustration. Its universal strategy is parity, with exact ordinary cost $n-1$ for $n\ge1$, while its Q-resolution proof size grows superpolynomially. [Split CNF definition](https://github.com/joshlf/pnp/blob/4848bcdd9c48362e5e1becac581828f7f8bee7b4/PNP/BoundedDepthFregeAndInterpolation.lean#L127-L145) · [Grid lower bound](https://github.com/joshlf/pnp/blob/4848bcdd9c48362e5e1becac581828f7f8bee7b4/PNP/DAGResolutionWidthSize.lean#L4631-L4660) · [Parity strategy](https://github.com/joshlf/pnp/blob/4848bcdd9c48362e5e1becac581828f7f8bee7b4/PNP/QBFStrategyLowerBounds.lean#L1518-L1523) · [Q-resolution lower bound](https://github.com/joshlf/pnp/blob/4848bcdd9c48362e5e1becac581828f7f8bee7b4/PNP/QBFStrategyLowerBounds.lean#L1588-L1596)


<a id="pnp-earlier-results--exact-six-bit-data"></a>

#### Exact six-bit data

In the field defined by $z^6+z+1$, the cubic $\mathrm{Tr}((z+1)x^7+zx^3)$ has truth word 0xc2f161c47adf83b0. Every common zero set of quadratics of size at least 24 hits both colors. At size 26 each color occurs twice. Three-equation witnesses attain 23 points with one color and 25 with just one point of the minority color. Exhaustive linear algebra and four independently checked Lean LRAT refutations support the thresholds. The Markdown replay includes the complete linear-algebra calculation, certificate data and verifying scripts. [Six-bit proof](../06-quadratic-varieties/page-5.md#quad-six-bit-example) · [Replay](../12-replay-and-sources.md#verification)


<a id="pnp-earlier-results--why-the-previous-graph-table-resisted-completion"></a>

#### Why the previous graph table resisted completion

In the partial vertex-cover construction, put an independent $`L`$-bit key on each vertex. At position $r$ of edge $(u,v)$ label the pair $`(K_u(r),K_v(r))`$ zero, label its bitwise complement one, and leave the other two pairs unspecified. A small cover yields a small circuit by answering each edge from one covered endpoint. A *fixed total table* permits, on each four-row square, an empty set, a single pair of key bits, or the two pairs fixing one key bit. Hence its compatible key arrays form a coordinate subcube and its forced vertices give a cover at every position. A rank-free counting argument on these subcubes yields a perfect-YES randomized reduction to partial scalar MCSP. [Comparison with Hirahara's partial-MCSP result](https://eccc.weizmann.ac.il/report/2022/119/download/)

At the construction's cutoff, a polynomial-time procedure that cheaply and correctly fills the table with inverse-polynomial probability on every YES instance would reveal a small cover with inverse-polynomial probability. Verifying it gives an RP algorithm for the NP-hard source promise. Conversely, NP = RP supplies a randomized search for a small cover and therefore such a completion. These quantifiers refer to this particular table and cutoff. The new one-read construction writes every row and moves the difficulty into access to one supplied table. [Full partial-table proof](../03-partial-tables-and-writers/page-1.md#writers-partial-vertex-cover-tables) · [Exact theorem for the two total tables](../03-partial-tables-and-writers/page-1.md#writers-one-read-set-cover)

<a id="pnp-repositoryaudit"></a>

### 8.5  What the pinned repository proves for ordinary circuits

This source review uses commit `92be5649b3cf629dcd44003e55c549f080f81c7e`. The repository defines a scalar, full-basis, fan-in-two circuit size bound by quantifying over every well-formed circuit with at most a specified number of gates and requiring agreement on all inputs of the specified length. This is the size predicate relevant to ordinary MCSP. [Circuit semantics and size predicate](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L387-L392)


<a id="pnp-repositoryaudit--transferable-circuit-lemmas"></a>

#### Transferable circuit lemmas

- For weighted MOD 3 on $n$ bits, with every weight in $`\{1,2\}`$, every ordinary circuit computing a specified residue needs at least $2n-3$ gates. The separate $3n-5$ theorem requires a circuit over the unate basis $`U_2`$. [Full-basis proof](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/ExplicitDisperserLinearBounds.lean#L1032-L1035) · [Unate-basis proof](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/ExplicitDisperserLinearBounds.lean#L1675-L1678)
- Consider a circuit whose first $m$ gates are XOR or XNOR. Collect all input and prefix wires that reach the remaining gates, including the output wire if the output comes directly from the prefix. When the circuit computes a dimension-$`d`$ affine disperser on $n$ inputs, the coefficient vectors of those wires have rank at least $n-d+1$. The proof constructs a common nullspace and propagates agreement across the suffix. This gives a concrete condition to check at a circuit cut. [Prefix rank theorem and exit conditions](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/ExplicitDisperserLinearBounds.lean#L2726-L2754)
- On $2k$ inputs, paired inner product and the sum of products of adjacent bits are dispersers for affine flats of dimension $k+1$. Setting every even-indexed bit to zero gives a monochromatic $`k`$-flat for both. Each function is itself a degree-two polynomial, so its larger level set is a quadratic variety of size at least $2^{2k-1}$ on which it is constant. [Paired inner product](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/ExplicitDisperserLinearBounds.lean#L3071-L3079) · [Adjacent products](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/ExplicitDisperserLinearBounds.lean#L3332-L3340)


<a id="pnp-repositoryaudit--two-robustness-deductions"></a>

#### Two robustness deductions

The following deductions use the circuit semantics above. Both count disjoint affine flats.

**Low affine rank forces global errors.** Suppose $C(x)=h(L(x))$, where the affine map $L$ has rank at most $n-d$. This factorization holds at an XOR/XNOR prefix with the exit coverage described above, taking $L$ to list the frontier values. Choose a $`d`$-subspace of the kernel of the linear part of $L$. Its $2^{n-d}$ cosets partition the cube, and $C$ is constant on each. Thus $C$ disagrees with any dimension-$`d`$ affine disperser on at least $2^{n-d}$ inputs. If the proportion of ones on every $`d`$-flat is within $\varepsilon$ of one half, the global disagreement fraction is at least $1/2-\varepsilon$.

**Few nonlinear gates give the same error bound.** If a full-basis circuit has $t$ non-affine binary gates, it has a parity decision tree of depth at most $t+1$. Process the gates in topological order. On a current affine leaf the processed wires are affine. At each nonlinear gate, split on one of its affine operands. With that operand fixed, the gate is a unary affine function of the other operand. Split once more on the final affine output. Each nonempty leaf is a constant affine flat of codimension at most $t+1$. If $t\le n-d-1$, partition every leaf into $`d`$-flats. The preceding disagreement bounds hold across the whole cube, irrespective of the number or placement of affine gates.


<a id="pnp-repositoryaudit--gate-counts-and-range-avoidance"></a>

#### Gate counts and range avoidance

The repository's family `scalingFourGateChain n` contains four repeated AND gates per block and has its output fixed to false. The theorem counts $4n$ gates in the supplied circuit. The very same truth table has minimum size zero under the repository's circuit convention. [Family definition](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/ExplicitDisperserLinearBounds.lean#L3365-L3374) · [Gate-count theorem](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/ExplicitDisperserLinearBounds.lean#L3422-L3443) · [Zero-gate constant circuit](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/AvoidAndIntuitionisticBounds.lean#L832-L841)

For $n\ge2$, $G\le\lfloor 2^n/(8n)\rfloor$, and a full $`2^n`$-bit table $y$, escaping the generator on all seeds of length $2^n-1$ is equivalent to the minimum ordinary circuit size of $y$ exceeding $G$. This gives both directions of the semantic equivalence. The literal generator looks up an index in a list of circuits. The displayed hard-table construction exhaustively searches the list of all full tables. A further theorem equates a polynomial-time avoider on designated exponentially padded inputs with an $`E`$-time constructor of hard tables. Constructing an efficient avoider and mapping a SAT instance to a thresholded table are separate requirements. [Exact range equivalence](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/AvoidAndIntuitionisticBounds.lean#L865-L879) · [Generator implementation](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L2728-L2737) · [Hard-table search](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L1838-L1846) · [Padded equivalence](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/AvoidAndIntuitionisticBounds.lean#L1346-L1357)


<a id="pnp-repositoryaudit--reduction-time-and-clocked-descriptions"></a>

#### Reduction time and clocked descriptions

One theorem converts a program $p$, auxiliary word $a$, and running time $t$ for each of a table's addressed bits into a pure circuit of **encoded bit length** at most $`8[1323(|p|+|a|+n+t+2)^3]^2`$. The time appears numerically in the bound. Transferring a threshold for ordinary gate count requires an additional argument that controls the size measure and this overhead. [Fixed-clock generator](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/WindowCollapseAndMetaComplexity.lean#L1393-L1402) · [Tableau simulation](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/WindowCollapseAndMetaComplexity.lean#L1457-L1467)

The `meta_complexity_np_conp_polarity_barrier` theorem maps an NP language **to SAT** via `PolyPrimrecReduces`. This relation requires a primitive-recursive map and a polynomial bound on its **output length**. Its weakness is concrete. For any primitive-recursive language $A$ and any target with a fixed yes word and a fixed no word, decide membership in $A$ and output the corresponding word. The result meets the relation with constant output length. A Karp reduction also requires polynomial time to compute that word. Levin's question asks for the direction from SAT to ordinary MCSP. [Polarity theorem](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/WindowCollapseAndMetaComplexity.lean#L1574-L1589) · [Reduction definition](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/SATCertificate.lean#L4374-L4377)

<a id="pnp-complementarypairs"></a>

### 8.6  A constant affine flat for the 18-state candidate

At every input length $n$, the function named **explicitP3nFunc** in **joshlf/pnp** is constant on an affine flat of dimension $\lfloor n/2\rfloor$. More precisely, for every $d$ with $2d\le n$ the source's exact-dimensional disperser predicate fails. For every $d$ at which that predicate holds, its proposed circuit lower-bound expression $3n-6(d+1)$ equals zero under Lean's natural-number subtraction. The standalone Lean certificate proves both assertions. [Pinned definition of the candidate](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L3353-L3363) · [Pinned conditional theorem](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L8895-L8915)


<a id="pnp-complementarypairs--the-affine-restriction"></a>

#### The affine restriction

The candidate on the bit list $z$ is the XOR of $`[|z|_1\equiv0\pmod3]`$ and the parity of all occurrences of three consecutive ones. The second term scans the list from left to right, with two initial false bits, and counts overlapping occurrences. For $d\le\lfloor n/2\rfloor$, take all words of the form

```math
(y_0,1+y_0,\ y_1,1+y_1,\ \ldots,\ y_{d-1},1+y_{d-1},
\underbrace{0,\ldots,0}_{n-2d}).
```

All additions in the coordinate formula are over $`\mathbb F_2`$. Each pair contributes one to the Hamming weight. Every triple of consecutive positions inside the paired prefix contains a whole complementary pair, and a triple meeting the suffix contains zero. Hence the scan contributes false and the candidate equals $`[d\equiv0\pmod3]`$ everywhere on the flat. At even $n=2m$ choose $d=m$ with no suffix. At odd $n=2m+1$ choose $d=m$ with one trailing zero. At $n=0$ the construction produces the unique empty input with output true.

The shift in the repository's representation is $(0,1)$ repeated $d$ times followed by the zero suffix. Vector $j$ is $`e_{2j}+e_{2j+1}`$. Its list semantics pair the first basis vector with the first parameter bit, then recurse on both tails. XOR of the selected vectors and the shift gives the displayed word in that order. Recovering the parameters at positions $0,2,\ldots,2d-2$ proves the required injectivity. The upstream predicate quantifies over every injective map of exactly dimension $d$, so choosing $d$ pairs directly covers every smaller dimension as well. [Basis and linear combination](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L6167-L6173) · [Validity, evaluation, injectivity and the disperser predicate](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L6247-L6275)

If the disperser premise holds, necessarily $`2d\gt n`$. Therefore $3n\le6(d+1)$ and the natural-number lower bound on circuit size is zero. This conclusion holds regardless of the theorem's additional cycle-compression premise. The source separately proves membership in P by an 18-state automaton. That membership theorem and the generic conditional lower bound for other functions retain their stated content. [Automaton and membership theorem](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L3389-L3467) · [Generic bound and its specialization](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/NearMaxCircuitAndLinearBounds.lean#L8886-L8915)


<a id="pnp-complementarypairs--a-larger-quadratic-variety"></a>

#### A larger quadratic variety

Let $n=3m+r$, $0\le r\le2$. On each successive triple $(a,b,c)$ impose the two Boolean polynomial equations $a+b+c=1$ and $ab=0$. The allowed triples are exactly $100,010,001$. Set each of the last $r$ input bits to zero. The common zero set has **$`3^m`$ points** and uses **$`2m+r\le n`$ equations**, each of degree at most two. Every allowed word has weight $m$. Each block has one one, so a run of ones can cross a boundary with length at most two. The function is constant with value $`[m\equiv0\pmod3]`$ throughout.

Consequently, with equation budget $K\ge2m+r$, a quadratic disperser or positive-count quadratic extractor with this candidate requires $`s\gt 3^m`$. The argument applies to any function of the Hamming weight combined with a function of the number of runs $111$, because both statistics are fixed on this variety. Its support grows as $`2^{(\log_2 3)n/3-O(1)}`$, improving the paired support exponent $1/2$.


<a id="pnp-complementarypairs--replay"></a>

#### Replay

Run **lean -DwarningAsError=true ComplementaryPairs.lean** with Lean 4.36.0. The certificate uses the standard library; the upstream project pins Lean 4.34.0. It reproduces the twelve definitions needed for the affine result. The kernel accepts **not_disperser_of_two_mul_le**, **constant_flat_at_floor** and **conditional_numeric_bound_zero**. The axiom audit on the main theorems lists **propext**, **Classical.choice** and **Quot.sound**.

Run **python check_complementary_pairs.py** for an offline check of 1,515 affine parameter assignments over every $n\le16$ and every admissible $d$, and every ambient row of the one-hot construction through $n=14$. To verify the provenance of the Lean definitions, pass **--pnp-source PATH** pointing to the pinned checkout. The script compares the entire twelve declaration texts after normalizing line endings and checks the alias for the list-of-bits type. The standalone proof does not require the project's transitive dependencies or claim to reproduce its full build.

<a id="pnp-directrange"></a>

### 8.7  A direct range generator for ordinary scalar MCSP

For $n\ge2$, let $N=2^n$ and $0\le G\le\lfloor N/(8n)\rfloor$. There is a uniform polynomial-time map from $N-1$ seed bits to $N$ table bits whose image consists **exactly** of the functions with ordinary full-basis circuit size at most $G$. The program implements this characterization by decoding one circuit and evaluating it. The target model has all 16 binary operations, arbitrary reuse of earlier wires, and a free constant or optionally negated wire as its single output. [Target circuit definition](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L153-L173) · [Earlier range equivalence](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/AvoidAndIntuitionisticBounds.lean#L865-L879)


<a id="pnp-directrange--encoding-and-seed-budget"></a>

#### Encoding and seed budget

Set $`w=\lceil\log_2(n+G+1)\rceil`$. Read the payload from its least significant end. Each of the $G$ slots has four operation bits, then two $`w`$-bit wire indices. The four operation bits, in increasing significance, are $f(0,0),f(0,1),f(1,0),f(1,1)$. In slot $i$, both input indices must be below $n+i$, and its output wire is $n+i$. The last fields select a $`w`$-bit output index and a polarity bit. Here $n+G$ selects the constant zero before applying the polarity. An invalid index anywhere maps the entire seed to the all-zero table, including when the polarity bit is one. Any surplus high seed bits are free.

The payload takes $L=G(2w+4)+w+1$ bits. For $n=2,3$, we have $G=0$, $w=2$, and $L=3$. For $n\ge4$, $n+1\le N/2$ and $G\le N/2$, hence $n+G+1\le N$ and $w\le n$. Now $2n+4\le3n$, giving

```math
L\le 3nG+n+1\le 3N/8+N/2=7N/8\le N-1.
```


<a id="pnp-directrange--exact-range-and-running-time"></a>

#### Exact range and running time

Every valid seed computes its specified circuit with exactly $G$ slots. The all-zero fallback has size zero. Conversely, take any circuit with $g\le G$ gates. Copy its gates in topological order, preserve the selected output, and fill the last $G-g$ slots with unused constant-zero gates whose two operands both read input wire 0. A constant output uses the reserved output index and its polarity. The resulting seed returns exactly the original table. Thus a word escapes the generator precisely when its minimum gate count exceeds $G$.

The evaluator decodes $G$ slots and evaluates all gates on each of $N$ rows. Its bit-parallel implementation computes one $`N`$-bit column per wire. It emits row $r$ with input $`x_i`$ equal to bit $i$ of $r$, in increasing row order, matching the target's assignment enumeration. [Target row order](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/LevinHardness.lean#L358-L362)

A polynomial-time uniform Boolean circuit for the generator can also be written directly. For each table row and each gate slot, two binary multiplexer trees select the operands, and a four-entry multiplexer selects the operation's value. Each operand tree has $O(2^w)=O(n+G)$ gates. Compare the indices with their bounds once, share that single validity flag across rows, and use one final output selector per row. This uses $O(N(G+1)(n+G))$ fan-in-two gates. Loops over rows, slots, and tree positions generate the connections. Finding an escaping word or deriving a SAT-to-MCSP reduction would require an additional algorithm.


<a id="pnp-directrange--reproduction"></a>

#### Reproduction

Run both commands from this directory.

```text
python b2_range.py
python b2_range.py generate 2 0 100
```

The example returns `1010`, the complement of input wire zero in increasing row order. The default run compares the decoder against an independently enumerated set of reachable wire functions. It covers every short payload at $(n,G)=(2,0),(3,0),(2,1),(3,1),(6,1)$ and every valid circuit encoding at $(2,2),(3,2)$. The latter two checks enumerate 92,160 and 442,368 encodings, yielding 16 and 152 distinct functions. Some small arities use the raw payload interface to exercise gates beyond the public seed budget. At the public interface the tests cover every seed at $n=2,3$, every one-gate payload at $n=6$, high padding, malformed seeds, both output polarities, and 128 larger circuits checked row by row. The finite tests supplement the all-parameter proof above.

<a id="pnp-paddedrange"></a>

### 8.8  Ordinary MCSP as membership in the direct generator's range

Let $T$ be a complete $`n`$-input scalar truth table of length $N=2^n$, and let $s$ be a binary gate cutoff. A deterministic polynomial-time transformation produces one direct-generator membership instance $(m,G,T')$ satisfying

```math
C_{B_2}(T)\le s
\quad\Longleftrightarrow\quad
T'\in\mathrm{range}(\mathrm{Gen}_{m,G}),
\qquad |T'|\le128N.
```

For $n\ge64$, the stronger bound is $|T'|\le16N$. Here $`C_{B_2}`$ counts ordinary fan-in-two gates from the full Boolean basis with arbitrary fan-out, free constant outputs, and free output polarity. Every valid generator-membership instance maps back to ordinary MCSP by the identity. Thus NP-hardness of this parameterized range language under deterministic polynomial-time many-one reductions is equivalent to Levin's question. [Circuit model](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L153-L173) · [Direct generator and exact range proof](#pnp-directrange)


<a id="pnp-paddedrange--construction-and-correctness"></a>

#### Construction and correctness

Take the minimum of $s$, $3(N-1)$, and the synthesis cap in the table below. For $n\ge16$, also take the minimum with $\lfloor18N/n\rfloor$. Denote the result by $G$. Each cap upper-bounds the complexity of every table of this arity, so $`C_{B_2}(T)\le s`$ is equivalent to $`C_{B_2}(T)\le G`$.

Take the smallest $m\ge\max(n,2)$ with $8mG\le2^m$. Copy $T$ exactly $2^{m-n}$ times consecutively. With input coordinate 0 as the low address bit, this defines $T'(x,z)=T(x)$ on $m$ inputs. A circuit for $T$ computes $T'$ by ignoring the new inputs. Conversely, for $n\ge1$, take any circuit computing $T'$ and replace each new input with the first old input $`x_0`$. Gate ordering and count are preserved, and the result computes $T$. For $n=0$ both tables are constant with minimum size zero. Thus $`C_{B_2}(T')=C_{B_2}(T)`$. The direct generator's exact range at the admissible pair $(m,G)$ proves the equivalence. [Target assignment enumeration](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/LevinHardness.lean#L358-L362)


<a id="pnp-paddedrange--gate-caps-and-linear-output-length"></a>

#### Gate caps and linear output length

For every $n$, the Shannon decision tree has $N-1$ internal nodes. A selector $(\neg x\land a)\lor(x\land b)$ costs three full-basis gates. At a constant leaf the corresponding AND gate can use the selector wire twice and use the appropriate unary or constant operation. Thus every circuit operand is an ordinary earlier wire. This gives $`C_{B_2}(T)\le3(N-1)`$, including zero gates at $n=0$.

For $n\ge16$, put $`k=\lfloor\log_2 n\rfloor-1`$ and $t=2^k$, so $n/4\lt t\le n/2$. Using the same selector trees, precompute every one of the $2^t$ functions of the first $k$ inputs, at a total cost at most $3t2^t$ gates. Each assignment to the other $n-k$ inputs chooses one of these previously computed functions. A selector tree over those inputs costs at most $3N/t$ additional gates. Reused functions can feed arbitrarily many selectors. Since $n^2\le2^{n/2}$ for $n\ge16$, the first cost is at most $3N/(2n)$, and the second is less than $12N/n$. The numerical inequality starts at equality for $n=16$ and persists because $((n+1)/n)^2\le(17/16)^2\lt \sqrt2$. In particular $`C_{B_2}(T)\le\lfloor18N/n\rfloor`$.

These elementary caps already guarantee $m\le n+10$. For $n\lt 16$, $8(n+10)G\le24(n+10)N\le600N$. For $n\ge16$, $8(n+10)G\le144(1+10/n)N\le234N$. Both fit in $2^{n+10}=1024N$.

The implementation additionally takes the following synthesis caps.

| Arity | Gate cap |
| --- | --- |
| $0,1$ | $0$, since a constant or signed input computes every table |
| $2\le n\le14$ | $3(H-1)+\min(H,16)$, where $H=N/4$ |
| $15\le n\le32$ | $3(H-1)+3(D-1)2^D$, where $`D=8,\ H=N/D`$ |
| $33\le n\le63$ | The same expression with $D=16$ |
| $n\ge64$ | $\lfloor2N/(n+4)\rfloor$ |

In the second row, each distinct two-input cofactor costs one gate, and there are at most $\min(H,16)$ of them. In the next two rows, compute the $2^D$ possible low-input cofactors and select among them with an $`H`$-leaf tree. For each $2\le n\le63$, direct integer comparison gives $`(n+7)\,\mathrm{cap}\le16N`$. For $n\ge64$, partition low input minterms into blocks, precompute their subset unions, and use each high-input assignment to select one union per block. The construction costs at most $89N/(48n)\le2N/(n+4)$ gates. The selected arity therefore satisfies $m\le n+7$ for $n\lt 64$ and $m\le n+4$ thereafter. [Synthesis proof and integer comparisons](page-2.md#pnp-linearpadding)


<a id="pnp-paddedrange--encodings-running-time-and-checks"></a>

#### Encodings, running time, and checks

The script accepts three nonempty binary strings, separated by single ASCII spaces, in the order arity, cutoff, table. Leading zeros are allowed in the two numeric fields. It derives the arity from the actual table length and checks the supplied arity against it. It compares normalized cutoff lengths and digits with the cap before converting a cutoff to an integer. Thus copying the table and parsing the entire record take polynomial time in its complete encoded length even for cutoffs with arbitrarily many digits. The output table has at most $128N$ entries and its metadata has $O(\log(2N))$ bits. Malformed source records and malformed or inadmissible reverse-direction records map to a fixed valid no-instance, two-input AND with gate budget zero.

Run these commands from the directory containing both Python files.

```text
python -B pad_mcsp.py
python -B pad_mcsp.py forward 10 1 0001
python -B pad_mcsp.py reverse 10 0 0001
```

The forward example maps two-input AND at cutoff one to six inputs at the same cutoff and repeats its four truth bits 16 times. The default checks compare source and target memberships for every table with $0\le n\le3$ and $0\le s\le2$, using an independent exhaustive enumeration of reachable wire functions. The 834 comparisons include yes and no instances. Further checks cover 256 circuit lifts and 256 projections of arbitrary circuits, the numerical bound through $n=512$, malformed records, and a 100,000-bit cutoff on a complete 16-input table.

<a id="pnp-taggedrange"></a>

### 8.9  A single one-bit-stretch generator for ordinary MCSP

There is a fixed deterministic polynomial-time function $`U:\{0,1\}^*\to\{0,1\}^*`$ with $|U(x)|=|x|+1$ whose image is polynomial-time many-one equivalent to ordinary scalar $`B_2`$-MCSP. The same program runs at every input length. The gate threshold is part of its input and its output. The target MCSP model allows all 16 binary operations, arbitrary earlier wires as operands, and a free constant or optionally complemented output wire. [Target circuit model](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/B2Circuit.lean#L153-L173)


<a id="pnp-taggedrange--the-function"></a>

#### The function

For a binary seed $x$, set $L=|x|+1$. A *tagged length* has the form $L=2^m+m$ for $m\ge2$. This representation is unique, and at a tagged length $`m=\lfloor\log_2 L\rfloor`$. Compute that candidate $m$ and test the equality.

- At any other length return $0^L$.
- At a tagged length split $x=aw$, where $a$ has $m$ bits and $w$ has $2^m-1$ bits. Read $a$ as a big-endian unsigned integer $G$.
- When $`G\gt \lfloor 2^m/(8m)\rfloor`$, return $0^L$.
- Otherwise, return $`a\,V_{m,G}(w)`$, where **b2_range.py** computes $`V_{m,G}`$. Its image is exactly the $`2^m`$-bit tables of gate complexity at most $G$, as proved in **DirectRange.md**. A malformed native circuit description gives the all-zero table with its *valid* tag retained.

The table bits follow the tag in increasing address order. The first bit is the value at the all-zero input, and input coordinate $i$ is bit $i$ of the row address. All steps are polynomial in $|x|+1$, including the native evaluation and output. In particular $U$ maps the empty input to the one-bit word $0$.


<a id="pnp-taggedrange--exact-image-and-reverse-reduction"></a>

#### Exact image and reverse reduction

At a tagged length, a word $aT$ belongs to $`\mathrm{im}\,U`$ precisely when its tag represents a valid $G$ and $`C_{B_2}(T)\le G`$. For a valid nonzero tag, only seeds carrying the same tag can produce the output. For tag zero the invalid-tag fallback can additionally produce $0^L$. The native generator already covers this word because the zero table has a zero-gate circuit. An invalid output tag has no preimage.

At every positive untagged length the sole image point is $0^L$. The empty output has no preimage because $U$ increases length.

To reduce image membership to ordinary MCSP, send any target with a valid tag to the ordinary $(m,G,T)$ instance. Send a positive untagged all-zero word to the fixed YES instance $(2,0,0000)$. Send the empty word, every invalid tag, and every other untagged word to the fixed NO instance $(2,0,0001)$. The latter table is two-input AND. A zero-gate circuit can output only a constant or a literal.


<a id="pnp-taggedrange--forward-reduction"></a>

#### Forward reduction

Apply **pad_mcsp.py** to the original explicit MCSP record $(n,s,T)$. Its exact reduction clips the binary threshold at a sufficient synthesis bound and appends ignored coordinates, yielding $(m,G,T')$ with $m\ge2$, $G\le \lfloor2^m/(8m)\rfloor$, and identical YES/NO status. With the row convention above, $T'$ is the concatenation of copies of $T$. It has at most $128|T|$ bits at every arity and $16|T|$ bits for $n\ge64$, by the padding argument in **LinearPadding.md**. Output the fixed-width $`m`$-bit representation of $G$ followed by $T'$. The exact image test gives the required equivalence. The same implementation maps malformed source records to a known no-preimage string. [Exact dummy-input padding theorem](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/DisjointnessBarrier.lean#L2067-L2071)

Levin's MCSP question can therefore be asked of this particular function: **is deciding whether a given string has a preimage under $U$ NP-hard under deterministic polynomial-time many-one reductions?** A reduction proving NP-hardness for either language would transfer to the other. Image membership has the ordinary NP certificate consisting of a seed one bit shorter than the target. Whether every language in NP reduces to this range remains open.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← The affine record attempt](../07-affine-record.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 2 · [Page 2 →](page-2.md)

<!-- navigation:end -->
