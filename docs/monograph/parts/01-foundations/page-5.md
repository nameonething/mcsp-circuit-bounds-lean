<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 4](page-4.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 5 of 5 · [A conditional reduction to one ordinary MCSP instance, page 1 →](../02-conditional-reduction/page-1.md)

# Part 1. Background: the earlier monograph and the formal circuit model

<!-- navigation:end -->

<a id="rev5--reproducing-the-nonlinear-first-gate-exclusions"></a>

##### Reproducing the nonlinear first-gate exclusions

Number coordinates from zero, least-significant bit first. For the nine-cover table, take the two certified cofactor lower bounds $`H[i,0],H[i,1]`$ in coordinate order to be $(22,23),(23,22),(23,22),(23,21),(23,19),(22,18),(22,23),(23,22),(23,22),(23,21),(23,18),(22,17),(21,23),(22,23)$. Enumerate $i\lt j$ and $`a,b\in\{0,1\}`$ with $`\max(H[i,1-a],H[j,1-b])\le22`$. These are the 118 exceptional corners remaining after the absorbing-input test. Exchange indices 0 and 6 in $H$ for the ten-cover table. Use the two explicit tables and the functions in the benchmark certificate archive.

For each candidate generate two 14-input tables. On rows with $`(x_i,x_j)=(a,b)`$ flip $`x_i`$ before lookup in the first table and $`x_j`$ before lookup in the second. On other rows copy the original value. Generate the 15-input selector table by using its high bit $u$ to choose between forcing $`x_i`$ to $1-a$ and forcing $`x_j`$ to $1-b$, respectively. For each full-support transformed table $g$ of arity $n$ set $`k=\max(n-1,2n-2-\mathtt{partition\_savings}(g,n)[0])`$. Its recorded lower bound is $k+1$ if $`\mathtt{possible\_final}(g,n,k,d)`$ is empty and $k$ otherwise. Here $d$ denotes recursion depth. For a table lacking full support, recording zero suffices for this check.

| Check | Choice of depth | Histogram of certified lower bounds, written as bound × number of signatures |
|---|---|---|
| Larger of the two fold bounds | 1 | 20 × 1, 21 × 5, 22 × 3, 23 × 21, 24 × 85, 25 × 3 |
| Larger of the two fold bounds | 3 for a fold with $k\ge24$, 1 otherwise | 20 × 1, 21 × 5, 22 × 3, 23 × 21, 24 × 68, 25 × 20 |
| Selector bound | 1 | 21 × 1, 22 × 5, 23 × 3, 24 × 15, 25 × 82, 26 × 12 |

Record the signatures whose deeper fold bound reaches 25 or whose selector bound reaches 26. The two sets have sizes 20 and 12, intersection 11, and union 21. The nine-cover signature in the selector set alone is $(5,11,1,1)$. [Proof of the two tests](page-3.md#rev5--nonlinear-folds)

<a id="rev5--share-replay"></a>


<a id="rev5--reproducing-the-share-bit-profile-census"></a>

##### Reproducing the share-bit profile census

For the access rule $A\lor(B\land C)$, valid plaintexts obey $`s_A=b`$ and $`s_B\oplus s_C=b`$. With four equiprobable seeds, every plaintext has five possible mean outputs. Each of the $5^8$ profiles is attainable because the seed and ciphertext identify their plaintext. In the code the means are integers in units of $1/4$. A change of exactly one unit leaves the party unmarked. If the marked set is unauthorized, flipping $A$ and one unmarked party among $B,C$ couples the two secrets in two steps, giving the $3/4$ upper bound reported above.

```python
from itertools import product

valid = [[s for s in range(8) if (s & 1) == b and
          (((s >> 1) ^ (s >> 2)) & 1) == b] for b in (0, 1)]
exact = unauthorized = best_gap = 0
for q in product(range(5), repeat=8):
    marked = [any(abs(q[s] - q[s ^ (1 << i)]) > 1 for s in range(8))
              for i in range(3)]
    wins = marked[0] or (marked[1] and marked[2])
    gap = sum(q[s] for s in valid[1]) - sum(q[s] for s in valid[0])
    if gap == 8:
        exact += 1
        assert wins
    if not wins:
        unauthorized += 1
        best_gap = max(best_gap, gap)
assert (exact, unauthorized, best_gap) == (625, 8925, 4)
```

<a id="rev5--compression-census"></a>


<a id="rev5--reproducing-the-public-compression-census"></a>

##### Reproducing the public-compression census

For $A\lor(B\land C)$ the four valid words satisfy $a=b\oplus c$. The other four words form the other translate. A map that gives each translate a bijection to the same four addresses is a pair of permutations, so there are $(4!)^2=576$ maps. At address $y$, let $`c_{0,y}`$ and $`c_{1,y}`$ be the two ciphertext representatives, one per translate. For an auxiliary pad $p$ in translate $k$, the decoded secret at $y$ is the $A$ bit of $`c_{k,y}+p`$. If the two representatives have equal $A$ bits, its sign as a function of $p$ is $`\pm(-1)^{p_A}`$. If they differ, the sign acquires the translate parity $`(-1)^{p_A+p_B+p_C}`$ and becomes $`\pm(-1)^{p_B+p_C}`$. Each address thus assigns its quarter of the mass in (9.13) to exactly one of the two parities.

Each translate has two representatives with $A$ bit one. Fix the first permutation. There are six choices for the two addresses receiving such representatives from the other translate. One choice matches all four $A$ bits, four choices match two and one choice matches none. Each choice admits $`2!\,2!=4`$ permutations within the two bit values. Multiplying by the 24 choices for the first permutation gives the $96,384,96$ histogram. Direct enumeration checked this count, the Fourier projection and Cauchy–Schwarz steps of (9.14) on every party subset, and the additional one-bit maps in the verification table. The histogram is a check of the finite Fourier calculation. Theorem 9.10 derives the polynomial-time source algorithm separately. Public-compression note, §6

<a id="rev5--private-pad-checks"></a>


<a id="rev5--reproducing-the-private-pad-cut-calculation"></a>

##### Reproducing the private-pad cut calculation

Take one formula $(A\land B)\lor(C\land D)$. In a valid four-bit plaintext $v$, the common parity $`\ell(v)=v_A\oplus v_B=v_C\oplus v_D`$ is the secret. Use the three compact coordinates $`J(v)=(\ell(v),v_A,v_C)`$. For each of the sixteen four-bit masks $u$, number a record at pad $p$ by $`J(v)+e_1\langle u,p\rangle`$. Enumeration of the sixteen pads and eight valid plaintexts verified bijectivity for each mask, covering 2,048 records. An exact Walsh transform at each compact address evaluated 2,048 coefficients in total. In every case the sole nonzero frequency was $u$. Seven masks contain an accepting term, since nine avoid containing either of the two disjoint pairs.

To test a nonintegral authorized mass, give all parties unit weight, set $g=16$, $\theta=2$ and $W=32$, and use a four-valued public record seed. Use mask $u$ on three seeds and mask $v$ on the fourth. For all 256 ordered pairs $(u,v)$, compute the integer-capacity minimum cut and compare its value with direct evaluation on all sixteen party sets. This gives 4,096 subset comparisons. In every case the minimizing set was the union of the two supports. Omitting either support would cost at least $1/4$ in lost mass, while including all four parties costs only $40/(16\cdot32)$.

| Outcome of the finite check | Count |
|---|---:|
| Packings with authorized mass $`0,\ 1/4,\ 3/4,\ 1`$ | $`81,\ 63,\ 63,\ 49`$ |
| Packings meeting both sufficient inequalities of Proposition 9.12 | 112 |
| Verified certificates among those 112 | 112 |
| Verified certificates among all 256 packings | 207 |

The threshold $10/g=5/8$ is exceeded precisely when the first mask is authorized, giving $7\cdot16=112$ cases. The union fails to contain a specified two-party term on seven of the sixteen ordered pairs of two-bit masks. The two terms are disjoint, so exactly $7^2=49$ unions fail both, explaining $256-49=207$ verified passes. With both masks empty the search fails for every key. With singleton supports $`\{A\}`$ and $`\{B\}`$ it passes despite $a=0$. These finite checks exercise the Fourier calculation, strict inequalities and cut optimization. The asymptotic concentration and the sampler equivalence have their proofs in Chapter 9. [Verified-cut proof](page-4.md#rev5--cut-certificate) · Private-pad companion’s separate census for three parties

<a id="rev5--open-questions"></a>


<a id="rev5--open-questions-in-order-of-their-bearing-on-levins-question"></a>

##### Open questions in order of their bearing on Levin’s question

| Question | Decisive next result |
|---|---|
| Can a changed encoding yield a randomized reduction to ordinary exact MCSP? | Give a polynomial-time writer, a circuit computing the entire YES table and an unrestricted NO lower bound at the same cap. For private-pad encodings, account for possible joint recovery of the original secret from all compact labels. [Whole-vector test](page-4.md#rev5--private-pad-blocks) |
| Can an ordinary total reduction be deterministic? | Prove YES completeness and NO soundness for a deterministic single-output writer on every input. A short public seed lets an unrestricted-time program decode all original valid records. Any gate-based replacement must establish its own ordinary-circuit bound. |
| Can one find a SAT certificate on every satisfiable formula with inverse-polynomial probability? | Construct a uniform polynomial-time sampler satisfying (9.21), or a different verified search with the same worst-case success guarantee. Theorem 9.13 proves the sampler target equivalent to $\mathrm{NP}=\mathrm{RP}$. The degree condition (9.22) covers a restricted family, and Proposition 9.14 gives the ETH limitation of the short-transcript search. |
| Can a graph writer still work at the exact square-root budget? | For the original writer, construct an exact label-dependent cutoff with only the required integer separation, or rule one out under a stated assumption. The paired tables differ by a known inexpensive correction, and the sign and magnitude of its effect on the minimum remain unresolved. The control-bit writer already has a complete characterization. [Paired tables and cutoffs](page-2.md#rev5--fixed-perturbation) |
| How small are the fixed-degree masked graph tables? | Close the degree-one gap between $\Omega(r)$ and $r^{2+o(1)}$. For the stated labellings, improve the quadratic exponent $2/3$ or the bounds using linear denominators for $h\ge3$, or prove stronger lower bounds. [Current exponents](page-2.md#rev5--linear-denominator) |
| What is the best additive allowance for incidence sketches? | Determine the one-bit coefficient on cubic cores. The same infimum applies to affine decoders on $O(\log N)$ address bits. For arbitrary decoders the optimal coefficient is still open. |
| Which hard NO outputs can a polynomial-time algorithm find? | For each original hypothetical reduction, obtain infinitely many high-cutoff NO outputs whose essential tables have length polynomially related to the generator index. Separately, obtain the stronger ETH-scale cutoff without the $`\Sigma_2^P`$ search oracle. The new deterministic theorem controls source length and gives the essential-table length guarantee for the parity-padded reduction. [Generator proof](page-2.md#rev5--source-honest-generator) |
| Can the finite benchmark or general synthesis algorithm be completed? | For the cubic pair, exclude the remaining 97 nonlinear first-gate signatures and eligible affine cases at size 25, or find a smaller upper-bound witness. The unbounded linear-size and low-Fourier-dimension problems still require accounting for shared operands. |
| Does an eight-data De Morgan multiplexer need more than 18 gates? | Exclude an 18-gate circuit or construct one. A 19-gate lower bound would propagate another one-gate improvement to every larger power of two through the same recurrence. [Gate model and current interval](page-1.md#rev5--multiplexer-bound) |


<a id="rev5--guide-to-the-project-record"></a>

##### Guide to the project record

| Read to recover | Project source |
|---|---|
| Circuit synthesis, restrictions, sharing and early evidence on equality | General MCSP dossier · Joint computation and Fourier research · v23/v24 results |
| The decorated sample, four-mode tables and early cutoff counterexamples | v30 · v38 cumulative report |
| The general polynomial-range obstruction, distance writers, and restriction trees | Universal incidence sketches · v41 |
| The all-budget theorem, the proposed seeded construction and its counterexamples | Totalization note · v42 roadmap · v43 proofs |
| The proposed partial-to-total strategy and the separate circuit-decision manuscripts | Research strategy · [GitHub repository, pinned revision](https://github.com/chris-ai1/ai-research/tree/a08f53a9458e4cf03122e010dba2048c9b558fe3) |
| Valid-record obstructions, batched graph bounds, swap sensitivity and the affine first-gate check | Research addendum · Benchmark tables and certificate routines |
| Exact completion and correlation, the short-seed bound, exponential multiplicity under ETH, and the affine-mask and first-gate checks | Exact completion of encrypted MCSP records and hard NO outputs |
| Weak YES agreement, the public-compression theorem, deterministic recovery, quantitative bounds and the finite map census | Public compression of encrypted records and ordinary MCSP |
| Local private-pad compression, minimum cuts, short predictors, advice and the conditional description-length gap | Private-pad compression and ordinary MCSP · [Verified-cut derivation](page-4.md#rev5--cut-certificate) · [Sampler and its converse](page-4.md#rev5--packing-sampler) |
| Propagation, local supports, the degree criterion, transcript enumeration and conditional failures under ETH | A one-sided SAT algorithm from short lists of proof symbols · Can the certificate search succeed on every satisfiable formula? |
| Fixed correction, cutoff equivalence, selector lists, reduction-dependent generators, private-pad vectors, higher-degree masks and 267 nonlinear exclusions | Fixed perturbations, cutoffs and companion proofs |
| Four-data multiplexer lower bound, complete cofactor verifier and propagation to larger De Morgan circuits | Multiplexer base case and uniform bound |

For the original polynomial–Hadamard writer, the open case allows a NO table to exceed its own cutoff by a single gate. The paired construction identifies a specific comparison. A polynomial-time algorithm for the signed change in minimum circuit size under its explicit correction, together with a correct polynomial-time cutoff, would give a deterministic SAT algorithm. In the encrypted-record approach, the outstanding task is to construct a whole-table YES circuit and rule out every circuit at the same cutoff on NO. A bounded-error construction would settle the randomized intermediate question. Levin’s question requires a deterministic polynomial-time reduction correct on every source input. [Cutoff comparison](page-2.md#rev5--fixed-perturbation) · [Whole-table requirements](page-4.md#rev5--completion-roadmap)

<a id="foundations-repository-model"></a>

### 1.2  The public Lean library and the project extensions

At revision `1c384431ff03f7da04b871dcadd7f33128e42f59`, the public project pins Lean 4.36.0. Its 27 modules implement circuits as shared directed acyclic graphs over all sixteen binary Boolean operations. The library exposes a computable decision procedure for an explicit table. Its unrestricted structural reduction predicates express logical equivalence of YES and NO answers. Running time belongs to the mathematical reduction statement and must be proved separately. The repository reports 1,135 theorem declarations and audits 90 headline declarations against Lean’s standard axioms. The archived version-17 roadmaps in its documentation add historical context. The executable declarations and the hypotheses in their types determine the formal results. [Public source and scope](https://github.com/nameonething/mcsp-circuit-bounds-lean/tree/394c54ac464d51823a5c2a801081b895d94c9444) · [Historical documents](https://github.com/nameonething/mcsp-circuit-bounds-lean/tree/394c54ac464d51823a5c2a801081b895d94c9444/docs)

| Modules | Mathematical content and boundary |
|---|---|
| `B2Circuit`, `AndPadding`, `CircuitCounting` | Gate semantics, size, padding, finite enumeration, an exact decider and a Shannon counting bound. Enumeration can take exponential time in the length of a table. |
| `AffineMaps`, `AffinePairTest`, `AffineGateElim` | Affine restrictions and the $`R_t`$ pair test imply $C(f)\ge 2n+t-2$ under its hypotheses. |
| `FiniteR0Impossibility`, `SharpR0Boundary`, `FiniteWitness` | Small-arity obstructions, the six-input parity-deficit example and a seven-input witness with at least twelve gates. The global six-input optimum reported by a search has separate evidentiary status. |
| `GF2Field`, `GF2_18`, `InvTraceBound`, `ReciprocalShifts`, `PackedWalsh`, `InverseTraceCertificate`, `InverseTraceFlat` | Reciprocal identities and a Walsh certificate give an unconditional 38-gate bound at 18 inputs. The asymptotic inverse-trace statement imports a character-sum hypothesis. The same 18-input function fails $`R_7`$. |
| `ParamSpaceElim`, `GroupedRMRank` | Affine dispersal at dimension $d$ gives $3n-4d+1$ gates. Additional period hypotheses give $3n-2d-1$. Inner product on $2m$ bits costs exactly $2m-1$ gates. The Reed–Muller declarations verify the implication from a rank certificate. |
| `WeightedQuadElim`, `KraftLimit` | Counting gives dispersers, balanced extractors and hard Hamming balls. The weighted reduction gives the integer inequality in this volume. The symmetric drop in the specified potential limits what changing its split alone can achieve. |
| `LevinHardness`, `LocalReductionBarrier`, `KarpDichotomy`, `NonLocalDegreeBarrier`, `DisjointnessBarrier` | Bit-flip and one-clause bounds, a PPZ-based locality obstruction with a baseline-complexity premise, uniform-parameter alternatives, degree and rank tradeoffs and fixed-count embeddings of set disjointness. Each barrier names a restricted representation or parameter regime. |
| `PartialMultioutput`, `AsconMultiplicative` | Completion and component statements for a shared multi-output circuit model. The Ascon S-box has multiplicative complexity exactly five under the specified cost for Boolean multiplication. |

The early local extension for partial completion, orthogonal-array counting and separated functions was built at revision `bcd11d606f432034c64e1f567e94d9e3237081d8`. It added three modules with 35 public theorems. The clean build and the extension audit recorded only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. Later local extensions cover literal repair, table composition, row evidence, encoded-pair symmetries, finite quadratic examples, the rank-two elimination theorem and finite double-counting identities. Each is labeled where it is used. The proof appendix supplies the executable rank-two patch, the upstream license, its exact base commit, a reconstruction program and the recorded verification boundary. [Early base revision](https://github.com/nameonething/mcsp-circuit-bounds-lean/tree/8d84d222ee845f26f2c399592d60c9f344b74050)

<a id="foundations-initial-research"></a>

### 1.3  Early results on completion, separated gates and polynomial denominators

<a id="foundations-initial-research--completing-partial-truth-tables"></a>

#### Completing partial truth tables

Let <i>p</i> have <i>q</i> ≥ 1 address bits, <i>L</i> = 2<sup>q</sup> rows and <i>h</i> unspecified rows. Write <i>C</i>*(<i>p</i>) for the minimum over total completions. A flip at one row costs at most <i>q</i> gates. An equality test for that address uses <i>q</i> − 1 gates, and a final XOR toggles the answer. Input polarities can be absorbed into the binary gates.


<a id="foundations-initial-research--one-randomized-query-under-an-additive-gap"></a>

##### One randomized query under an additive gap

Put <i>r</i> = ⌈<i>h</i>/2⌉ + ⌊√<i>h</i>⌋ and <i>k</i> = <i>s</i> + <i>qr</i>. Keep the specified rows. Fill the others with independent fair bits and submit the resulting table to ordinary MCSP at budget <i>k</i>.

> <i>C</i>*(<i>p</i>) ≤ <i>s</i>   ⇒   Pr[accept] ≥ 3/4<br><i>C</i>*(<i>p</i>) > <i>k</i>   ⇒   Pr[accept] = 0

On YES, take a completion of size at most <i>s</i>. The distance <i>X</i> of the random fill from it on the holes is binomial with mean <i>h</i>/2 and variance <i>h</i>/4. The squared deviation of 2<i>X</i> − <i>h</i> has mean <i>h</i>. Failure requires <i>X</i> ≥ <i>r</i> + 1 and hence a squared deviation of at least 4<i>h</i>. This gives the first bound for <i>h</i> > 0. A table without holes is already total. On NO, every completion exceeds the queried budget. Writing one query takes polynomial time in <i>L</i>.

Two deterministic complementary fills yield a disjunction of two queries at budget <i>s</i> + <i>q</i>⌊<i>h</i>/2⌋. Their distances to a fixed good completion sum to <i>h</i>. With one missing row, the two queries use the original budget.


<a id="foundations-initial-research--why-independent-filling-fails-at-the-original-budget"></a>

##### Why independent filling fails at the original budget

Let <i>M</i>(<i>q</i>,<i>k</i>) count distinct functions of size at most <i>k</i>. Each fair tape gives a different table, so the acceptance probability is at most <i>M</i>(<i>q</i>,<i>k</i>)/2<sup>h</sup>, on every input. The library bounds <i>M</i> by (<i>k</i>+1)·2(<i>q</i>+<i>k</i>+1)·[16(<i>q</i>+<i>k</i>)²]<sup>k</sup>.

Hirahara’s Theorem 8.7 gives <i>h</i> ≥ <i>L</i>/2 and <i>s</i> log <i>s</i> = <i>o</i>(<i>L</i>) for his source parameters. Thus log₂ <i>M</i>(<i>q</i>,<i>s</i>) = <i>o</i>(<i>L</i>). For <i>s</i> ≥ <i>q</i> use the gate count above. For <i>s</i> < <i>q</i> its logarithm is at most <i>O</i>(<i>q</i> log(<i>q</i>+2)). The exact YES probability is at most 2<sup>−L/2+o(L)</sup>. Hirahara obtains hardness for agreement on a fraction of the rows in this construction. [Theorem 8.7](https://eccc.weizmann.ac.il/report/2022/119/download/#page=33)


<a id="foundations-initial-research--an-exact-counterexample-with-one-missing-row"></a>

##### An exact counterexample with one missing row

Put <i>s</i> = <i>q</i>−3 for any <i>q</i> ≥ 3. Write <i>A</i> for the conjunction of the first <i>q</i>−1 bits and <i>u</i> for the last bit. Leave the row <i>A</i>=1, <i>u</i>=0 missing. The all-zero specified table has minimum 0. A second table specified by <i>A</i> ∧ <i>u</i> has completions <i>A</i> and <i>A</i> ∧ <i>u</i>, so its minimum is <i>q</i>−2 > <i>s</i>. Replacing the missing label by a new input <i>w</i> gives <i>A</i> ∧ ¬<i>u</i> ∧ <i>w</i> and <i>A</i> ∧ (<i>u</i> ∨ <i>w</i>). Each costs exactly <i>q</i> gates. The displayed formulas attain that size and all <i>q</i>+1 inputs are essential. No common cutoff depending on <i>q,s</i> distinguishes the two selector tables.


<a id="foundations-initial-research--how-much-independence-can-a-fill-retain"></a>

#### How much independence can a fill retain?

Fix the specified rows and allow any joint distribution on the <i>h</i> missing labels. The next bound applies even when these labels are produced with a short common seed. For any integer 0 ≤ <i>t</i> ≤ <i>h</i>, define

> <i>V</i>(<i>h</i>,<i>t</i>) = ∑<sub>j=0</sub><sup>t</sup> binom(<i>h</i>,<i>j</i>).

**Bound.** If every set of at most 2<i>t</i> distinct missing labels has the uniform marginal, the probability that a completion has size at most <i>k</i> is at most

> min{1, <i>M</i>(<i>q</i>,<i>k</i>)/<i>V</i>(<i>h</i>,<i>t</i>)}.

For a given partial table one may replace <i>M</i> by the number of affordable completions of that table. A success probability α forces at least α<i>V</i> distinct affordable completions.


<a id="foundations-initial-research--proof"></a>

##### Proof

For a subset <i>J</i> of the holes, let χ<sub>J</sub>(<i>u</i>) be +1 when the parity of those bits is even and −1 otherwise. Fix a missing-label string <i>y</i>. Set

> <i>K</i><sub>y</sub>(<i>u</i>) = ∑<sub>|J| ≤ t</sub> χ<sub>J</sub>(<i>y</i>)χ<sub>J</sub>(<i>u</i>).

If <i>I</i> and <i>J</i> differ, their product character uses the nonempty symmetric difference, of size at most 2<i>t</i>. Its expectation is zero. Every diagonal term has value one. Hence E[<i>K</i><sub>y</sub>(<i>U</i>)²] = <i>V</i>. At <i>U</i> = <i>y</i> the square is <i>V</i>², so Pr[<i>U</i> = <i>y</i>] ≤ 1/<i>V</i>. Sum over affordable completions. This applies a classical bound on atom probabilities to counting circuits. [Rao](https://doi.org/10.2307/2983576) · [Benjamini, Gurel-Gurevich and Peled](https://arxiv.org/abs/1201.3261)

More generally, if all the nonempty parity expectations through order 2<i>t</i> have absolute value at most ε, the off-diagonal terms contribute at most ε<i>V</i>(<i>V</i>−1). Each atom has mass at most 1/<i>V</i> + ε(1−1/<i>V</i>). The same union bound applies.


<a id="foundations-initial-research--a-concrete-parameter-regime"></a>

##### A concrete parameter regime

Suppose <i>h</i> ≥ <i>L</i>/2 and <i>k</i> ≤ <i>L</i><sup>1−η</sup> for a fixed 0 < η < 1. For large <i>L</i>, choosing <i>t</i> = ⌈<i>A</i>(<i>k</i>+1)⌉ for a sufficiently large constant <i>A</i> depending on η gives log₂ <i>V</i> ≥ <i>t</i> log₂(<i>h</i>/<i>t</i>) ≥ (η/2)<i>t</i> log₂ <i>L</i>. The gate-count logarithm is <i>O</i>((<i>k</i>+1) log <i>L</i>). Thus the exact-fit probability is 2<sup>−Ω((k+1) log L)</sup>. This conclusion requires the stated marginal condition for each fixed partial input.

Small degrees of independence are attainable. On an entirely unspecified table a uniformly random affine function has uniform marginals on every three distinct addresses, since those addresses are affinely independent over the binary field. Each such table costs at most <i>q</i>−1 gates.

For the global <i>M/V</i> bound, zero bias on the nonempty even parities through order 2<i>t</i> suffices. Randomly complement the entire table with probability one half. This preserves minimum size and even parities and makes every odd parity unbiased.


<a id="foundations-initial-research--a-sharp-bound-from-three-yes-corners"></a>

#### A sharp bound from three YES corners

On the repository’s fixed-count 3-SAT family, a formula is satisfiable exactly when two subsets <i>A</i>, <i>B</i> of [<i>K</i>] intersect. Write <i>T</i>(<i>A</i>,<i>B</i>) for the output table at common arity <i>q</i>. Normalize a table by XORing its value at the zero address into every row. Write <i>Z</i> for this normalization, which preserves gate complexity. For each <i>A</i>, record the following function of <i>B</i> and the output address

> Δ<sub>A</sub>(<i>B</i>) = <i>Z</i>(<i>A</i>,<i>B</i>) ⊕ <i>Z</i>(<i>A</i>,[<i>K</i>]) ⊕ <i>Z</i>(∅,<i>B</i>) ⊕ <i>Z</i>(∅,[<i>K</i>]).

**Theorem.** Suppose every intersecting pair has a table of size at most <i>s</i> and every disjoint pair requires more than 3<i>s</i> + 2 gates. Then all 2<sup>K</sup> − 1 nonempty choices of <i>A</i> have distinct functions Δ<sub>A</sub>. Any representation of those functions by <i>r</i> bits needs <i>r</i> ≥ <i>K</i> for <i>K</i> ≥ 2. On the formal 3-SAT family <i>K</i> = <i>t</i>³ with <i>t</i> ≥ 3.


<a id="foundations-initial-research--the-fourth-corner"></a>

##### The fourth corner

Assume two different nonempty sets <i>A</i> and <i>A′</i> have the same function Δ. Take an element <i>i</i> on which they differ, say <i>i</i> ∈ <i>A′</i> and <i>i</i> ∉ <i>A</i>. The pairs (<i>A</i>,[<i>K</i>]), (<i>A′</i>,[<i>K</i>]) and (<i>A′</i>,{<i>i</i>}) all intersect. Cancellation of the two common terms in Δ gives the normalized table at the disjoint pair (<i>A</i>,{<i>i</i>}) as the XOR of those three YES tables.

Concatenate the three gate lists and use two XOR gates. This costs at most 3<i>s</i> + 2, contradicting the NO requirement. With distinct YES budgets <i>a</i>, <i>b</i>, <i>c</i>, the same proof gives <i>a</i> + <i>b</i> + <i>c</i> + 2. A writer with normalized tables of the form <i>U</i>(<i>A</i>) ⊕ <i>V</i>(<i>B</i>) ⊕ <i>W</i> has the same zero function Δ on every row.


<a id="foundations-initial-research--sharpness-and-the-exact-threshold"></a>

##### Sharpness and the exact threshold

For an isolated rectangle take three parities on disjoint blocks of <i>s</i> + 1 inputs. Each costs exactly <i>s</i>. Their XOR is parity on 3<i>s</i> + 3 inputs and costs exactly 3<i>s</i> + 2. A fan-in-two output cone with <i>g</i> gates has at most <i>g</i> + 1 essential input bits, and a parity tree attains this count. This gives equality in the three-corner bound.

The empty set can share a profile with a nonempty row. Fix a nonempty <i>A</i>* and parities <i>g,h</i> on disjoint blocks of 3<i>s</i>+4 bits each. On all nonempty rows use 0 on intersection and <i>g</i> on disjointness. Define the empty row by <i>T</i>(∅,<i>B</i>) = <i>h</i> ⊕ <i>T</i>(<i>A</i>*,<i>B</i>). Every NO costs more than 3<i>s</i>+2, and the row difference <i>h</i> is independent of <i>B</i>. Thus Δ<sub>∅</sub> = Δ<sub>A*</sub> and the count 2<sup>K</sup>−1 is attainable.

An unrestricted exact reduction only needs NO size above its chosen cutoff. The theorem assumes a common <i>s</i> and the stated larger gap. [Repository’s set-intersection construction](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/8d84d222ee845f26f2c399592d60c9f344b74050/McspLean/DisjointnessBarrier.lean)


<a id="foundations-initial-research--polynomial-masks-of-higher-degree"></a>

#### Polynomial masks of higher degree

For the consecutive labellings of the double subdivisions of repeated copies of K₄ and of the connected diamond necklace, Chapter 4 reduces the graph table to constantly many translated edge runs, plus a bounded seam. One such run uses a prime <i>N</i>² < <i>p</i> < 2<i>N</i>², a polynomial <i>f</i> of degree at most <i>h</i>, 0 ≤ <i>k</i>, <i>m</i> ≤ <i>N</i>, and a binary-field element <i>w</i>. Its value is

> ∑<sub>0 ≤ j < m</sub> [<i>f</i>(<i>j</i>) mod <i>p</i> < <i>k</i>] <i>w</i><sup>j</sup>.

**Theorem.** Fix integers <i>h</i> ≥ 2 and <i>d</i> ≥ 0. Write <i>T</i>(<i>a</i>) = <i>a</i>(<i>a</i>+1)/2 and set

> β = (<i>d</i>+1) / [<i>T</i>(<i>d</i>) + <i>T</i>(<i>h</i>+<i>d</i>)].

For the two graph families, the complete degree-<i>h</i> writer has an unrestricted, nonuniform circuit of size <i>N</i><sup>1−β+o(1)</sup>. All row inputs, including the mask seed, are evaluated exactly by the same circuit at each order. Revision 5 uses <i>d</i> = 1 in §4.6. Allowing <i>d</i> = 2 improves that exponent for every <i>h</i> ≥ 5, since 3/[3 + <i>T</i>(<i>h</i>+2)] > 2/[1 + <i>T</i>(<i>h</i>+1)] is then equivalent to (<i>h</i>−4)(<i>h</i>+3) > 0. Larger <i>d</i> can improve it further. Chapter 4


<a id="foundations-initial-research--construct-a-short-denominator-on-each-block"></a>

##### Construct a short denominator on each block

Take blocks of length <i>B</i> = ⌊<i>N</i><sup>β</sup>⌋. Shift <i>f</i> to the local block coordinate <i>x</i>. Seek integer polynomials <i>D</i> of degree at most <i>d</i> and <i>P</i> of degree at most <i>h</i>+<i>d</i>, with <i>P</i> ≡ <i>Df</i> coefficientwise modulo <i>p</i>. Choose the constant coefficient of <i>P</i> last. The lattice on the <i>d</i>+1 denominator coefficients and the <i>h</i>+<i>d</i> nonconstant numerator coefficients has index <i>p</i><sup>h+d</sup>, since the latter coefficients realize all constraint residues independently.

Divide the coordinate of <i>D</i><sub>j</sub> by <i>N</i>/<i>B</i><sup>j</sup>, and that of <i>P</i><sub>i</sub> by <i>p</i>/<i>B</i><sup>i</sup> for <i>i</i> ≥ 1. The scaled determinant is <i>B</i><sup>T(d)+T(h+d)</sup>/<i>N</i><sup>d+1</sup> ≤ 1. Fixed-dimensional LLL yields a nonzero vector of bounded scaled length in polynomial time in log <i>N</i>. If <i>D</i> were zero, each nonconstant <i>P</i><sub>i</sub> would be a multiple of <i>p</i> of magnitude < <i>p</i> for large <i>N</i>. This would give the zero vector. Set <i>P</i><sub>0</sub> to the least residue of (<i>Df</i>)(0). On the block, |<i>D</i>(<i>x</i>)| = <i>O</i>(<i>N</i>) < <i>p</i> and |<i>P</i>(<i>x</i>)| = <i>O</i>(<i>p</i>). Constants depend on <i>h,d</i>. [LLL lattice reduction](https://doi.org/10.1007/BF01457454)


<a id="foundations-initial-research--evaluating-each-lift"></a>

#### Evaluating each lift

For <i>k</i> = 0 the sum is empty. At the at most <i>d</i> integer zeros of <i>D</i>, evaluate the original mask directly. At every other index, retention is equivalent to the existence of an integer ℓ such that (<i>P</i>(<i>x</i>)+ℓ<i>p</i>)/<i>D</i>(<i>x</i>) is an integer in [0,<i>k</i>). The quotient must be the least residue of <i>f</i>(<i>x</i>) by invertibility modulo <i>p</i>. It determines ℓ uniquely. The block bounds give only <i>O</i>(1) possible lifts.


<a id="foundations-initial-research--cancel-common-factors-before-enumerating-candidates"></a>

##### Cancel common factors before enumerating candidates

For one lift put <i>Q</i> = <i>P</i>+ℓ<i>p</i>. On the non-pole indices reduce <i>Q/D</i> over the rationals to <i>U/V</i>, clearing denominators so <i>U,V</i> are integer polynomials coprime over the rationals. When <i>Q</i> = 0 use <i>U/V</i> = 0/1. Fixed degree gives coefficients with <i>O</i>(log <i>N</i>) bits, by polynomial Euclid or bounded-size minors.

**Nonconstant V.** Clear denominators in a Bézout identity to obtain integer polynomials <i>A,E</i> with <i>AU</i> + <i>EV</i> = <i>R</i> for a nonzero integer <i>R</i> of size <i>N</i><sup>O(1)</sup>. At a retained index, <i>V</i>(<i>x</i>) divides <i>U</i>(<i>x</i>) and hence <i>R</i>. Enumerate signed divisors <i>v</i> of |<i>R</i>| and all integer roots of <i>V</i>(<i>X</i>)−<i>v</i>. Factor out any power of <i>X</i> first. Every nonzero integer root divides the remaining constant coefficient. Check the block, the original pole exclusion, divisibility and range. Each retained index specifies one divisor.

**Constant V.** Normalize it to a positive integer. Intersect the range 0 ≤ <i>U</i>(<i>x</i>) < <i>kV</i> with the congruence <i>U</i>(<i>x</i>) ≡ 0 modulo <i>V</i>. Use the prime-power root classes and Chinese remaindering from Chapter 4.4. The number of classes is <i>N</i><sup>o(1)</sup> at fixed degree. Fixed-degree inequalities give constantly many intervals. Remove the original poles. Sum each resulting arithmetic progression by binary powering, maintaining both a power and its geometric sum. This includes <i>w</i> = 0 or 1.

Each factorization on <i>O</i>(log <i>N</i>)-bit operands has exact nonuniform circuits of size <i>N</i><sup>o(1)</sup>. Truncate the Las Vegas factoring algorithm at a constant multiple of its expected bound. Hardwire <i>O</i>(log <i>N</i>) tapes so one completes on every integer through <i>N</i><sup>O(1)</sup>, by a union bound. The divisor count also is <i>N</i><sup>o(1)</sup>. Summing <i>O</i>(<i>N/B</i>+1) blocks proves the claimed exponent. [Lenstra and Pomerance](https://doi.org/10.1090/S0894-0347-1992-1137100-0)

| Mask degree | Revision 5 exponent | Chosen d | New exponent |
|---|---|---|---|
| 5 | 10/11 | 2 | 28/31 |
| 6 | 27/29 | 3 | 47/51 |
| 7 | 35/37 | 4 | 71/76 |

The included program checked 1,200 rational lifts and 240 complete modular blocks against direct evaluation. These finite checks exercise cancellation, negative denominators and poles. The asymptotic result uses the proof above.


<a id="foundations-initial-research--the-original-square-root-budget-writer"></a>

#### The original square-root-budget writer

Chapter 5 encodes two independently chosen SAT formulas by two labelled graphs of the same order <i>N</i>. Each has the prescribed cover answer for its own formula at the common budget <i>N</i>/2 + ⌊√<i>N</i>⌋. The Boolean tables satisfy <i>T</i>₂ = <i>T</i>₁ ⊕ Δ<sub>N</sub>. Applying this fixed correction, including the last XOR, costs at most <i>D</i><sub>N</sub> gates. Thus |<i>C</i>(<i>T</i>₂) − <i>C</i>(<i>T</i>₁)| ≤ <i>D</i><sub>N</sub>. Fixed perturbation in Chapter 5


<a id="foundations-initial-research--a-relative-gap-that-can-shrink-with-graph-order"></a>

##### A relative gap that can shrink with graph order

Suppose a polynomial-time cutoff satisfies <i>C</i><sub>Y</sub> ≤ <i>s</i><sub>Y</sub> on YES and <i>C</i><sub>U</sub> > (1+γ<sub>N</sub>)<i>s</i><sub>U</sub> on NO. Its existence implies NP = RP whenever (1+1/γ<sub>N</sub>)<i>D</i><sub>N</sub> ≤ <i>N</i>/8 for all sufficiently large constructed orders. This includes γ<sub>N</sub> = <i>A</i>(log <i>N</i>)²/<i>N</i> for a sufficiently large constant <i>A</i> using Chapter 5’s schoolbook gate allowance.

On a mixed pair a wrong ranking gives <i>s</i><sub>U</sub> ≥ <i>s</i><sub>Y</sub> ≥ <i>C</i><sub>Y</sub> ≥ <i>C</i><sub>U</sub>−<i>D</i><sub>N</sub>. Together with the NO margin this forces <i>C</i><sub>U</sub> < (1+1/γ<sub>N</sub>)<i>D</i><sub>N</sub>. Under a synchronized random permutation of the remaining labels, the monograph’s orbit count puts <i>C</i><sub>U</sub> above <i>N</i>/8 with overwhelming probability. Amplify each comparison of the two children in SAT self-reduction and check the final assignment. A true formula succeeds with probability at least one half. A false formula never passes verification.


<a id="foundations-initial-research--which-input-symmetries-can-equate-the-tables"></a>

##### Which input symmetries can equate the tables?

The writer has <i>T</i>(<i>x,z</i>) = ⟨<i>z,P</i>(<i>x</i>)⟩ over <i>F</i><sub>2ʳ</sub>, with field bits <i>x</i> and mask bits <i>z</i>. For every graph in Chapter 5 the mask subspace is the unique <i>r</i>-dimensional subspace on whose every coset <i>T</i> is affine. Consequently an invertible affine input symmetry must preserve the mask directions. On the canonical switched pairs, polynomial-time padding can arrange odd <i>r</i> and 2<sup>r</sup>/12 < <i>N</i> < 2<sup>r</sup>/8. At those orders the paired tables cannot be obtained from one another by permuting or complementing inputs and optionally complementing the output.

The full proof in WriterRigidity.tex uses the mandatory nonzero coefficient at exponent 2<sup>r−2</sup>−1. Its binary cyclotomic orbit gives degree <i>r</i>−2 for every nonzero scalar projection of <i>P</i>. At the selected orders the highest derivative also constrains permutations of the field coordinates. These are paper proofs with finite checks on field widths 7 through 11.

The correction itself needs at least 2<i>r</i>+⌈<i>r</i>/2⌉−2 gates. The proof uses two-variable restrictions to count distinct branching wires. A circuit modifying an existing graph table may share gates with the original computation.

The one-gate NO margin only promises <i>C</i><sub>U</sub> ≥ <i>s</i><sub>U</sub> + 1. The ranking argument can fail inside the correction allowance. Distinct functions outside the same symmetry class can also have equal minimum size. Both facts leave room for the exact cutoff in the original writer.


<a id="foundations-initial-research--generating-hard-no-outputs"></a>

#### Generating hard NO outputs

This characterization concerns Chapter 6’s generator question at logarithmic excess. Assume P ≠ NP and assume a deterministic polynomial-time reduction to ordinary MCSP exists. A set is <i>P-printable</i> if all its strings of length at most <i>m</i> can be printed on input 1<sup>m</sup> in polynomial time in <i>m</i>.

**Equivalence.** For every such SAT reduction and every fixed <i>A</i> > 0, there is a polynomial-time unary generator of UNSAT formulas of length <i>m</i> between its index <i>n</i> and poly(<i>n</i>). Infinitely often its original output has essential table length at least <i>n</i><sup>δ</sup> for some δ > 0, and its budget excess over essential arity minus one exceeds <i>A</i> log₂ <i>m</i>/log₂ log₂ <i>m</i>. This assertion is equivalent to the following property

> Every NP-complete language has an infinite<br>P-printable subset of its complement.


<a id="foundations-initial-research--from-a-generator-to-printability"></a>

##### From a generator to printability

For an arbitrary NP-complete language <i>L</i>, compose SAT → <i>L</i> → MCSP. Every generated formula maps at the intermediate step to a string <i>y</i><sub>n</sub> outside <i>L</i>. The second reduction writes at most polynomially many rows in |<i>y</i><sub>n</sub>|. Therefore |<i>y</i><sub>n</sub>| ≥ <i>n</i><sup>η</sup> infinitely often for some positive rational η. Retain indices meeting this computable inequality. To print all retained strings through length <i>b</i>, run only indices through <i>b</i><sup>1/η</sup>, filter by output length, and remove duplicates. Their lengths are unbounded.


<a id="foundations-initial-research--from-printability-to-an-original-reduction"></a>

##### From printability to an original reduction

Fix a reduction <i>R</i> and choose a small rational δ > 0. Mark well-formed formulas for which <i>R</i>’s essential table length is at least <i>m</i><sup>δ</sup> and excess exceeds a polynomial-time computable integer threshold of order <i>A</i> log <i>m</i>/log log <i>m</i>, rounded up sufficiently to imply the desired inequality. Define a language accepting every unmarked string and exactly the satisfiable marked formulas. It is in NP and is NP-hard under the standing assumptions.

To see hardness, run <i>R</i> on the presented formula. Decide trivial budgets and low excess by the monograph’s polynomial-time enumeration. On a small essential table, encode its clipped MCSP instance as SAT. The encoding is polynomial in the essential table length, so choosing δ small gives length at most √<i>m</i>. Repeat. An undecided marked formula is already a valid output. Map directly decided answers to fixed YES and NO strings. If there were no marked NO formula, the same procedure would decide SAT in P. The small lengths can be hardwired.

Printability for this auxiliary language now supplies an infinite set of marked UNSAT formulas. On index <i>n</i> take a printed string of exact length <i>n</i> if one exists, otherwise emit a padded contradiction. The required bounds hold infinitely often. This proof establishes the equivalence. Proving its printability condition under the stated assumptions remains open here. Chapter 6 · [Uniform length-increasing reductions under extra hypotheses](https://cse.buffalo.edu/faculty/selman/properties.pdf)


<a id="foundations-initial-research--a-conditional-lower-bound-in-e"></a>

#### A conditional lower bound in E

Assume that ordinary MCSP is NP-hard under deterministic polynomial-time many-one reductions, and that there is no subexponentially optimal propositional proof system. Under these two assumptions a language in E requires at least 2<sup>cℓ</sup> gates on infinitely many input lengths ℓ, for some <i>c</i> > 0. Here E means deterministic time 2<sup>O(ℓ)</sup>. The construction uses the original output of any fixed SAT-to-MCSP reduction <i>R</i>.


<a id="foundations-initial-research--a-hard-sequence-for-one-proof-system"></a>

##### A hard sequence for one proof system

For a fixed SAT decider, take a proof to be a formula and a unary time allowance. The proof system outputs that formula if the decider rejects within the allowance, and a fixed contradiction otherwise. The system is polynomial-time in its input length and its range is exactly the unsatisfiable formulas. The hard-sequence theorem now gives a deterministic polynomial-time unary generator of unsatisfiable formulas of length <i>n</i> whose shortest proofs have length at least 2<sup>n<sup>ε</sup></sup> infinitely often, for some ε > 0. [Goldberg, Juvekar and Kabanets, Theorem 10](https://eccc.weizmann.ac.il/report/2026/091/download/#page=16)

Use the decider that computes <i>R</i>, deletes dummy inputs, handles trivial outputs, then enumerates and checks all gate lists up to its cutoff <i>s</i>. Its running time is at most poly(<i>n</i>)·2<sup>O((s+1) log n)</sup>. A rejecting run gives a proof of length linear in its time plus source length. Thus on the hard indices, <i>s</i> ≥ Ω(<i>n</i><sup>ε</sup>/log <i>n</i>). A NO cutoff also lies below a synthesis bound <i>O</i>((<i>p</i>+1)2<sup>p</sup>), with essential arity <i>p</i> = <i>O</i>(log <i>n</i>). Consequently the essential row count and original cutoff are simultaneously at least <i>n</i><sup>σ</sup>, for some σ > 0.


<a id="foundations-initial-research--put-the-original-hard-table-inside-a-language"></a>

##### Put the original hard table inside a language

Choose a constant integer <i>d</i> so every sufficiently large <i>h</i>-bit index has at most <i>dh</i> address bits. On length ℓ set <i>h</i> = ⌊ℓ/(<i>d</i>+1)⌋. Decode the first <i>h</i> bits as an index <i>n</i> with leading one, generate its table, and return the entry selected by the next <i>p</i> bits. Use zero on malformed inputs. The writer takes poly(<i>n</i>+ℓ) time, hence the language belongs to E. Fixing the index bits and all surplus address bits at length (<i>d</i>+1)<i>h</i> restricts this function to the essential table. Its size exceeds <i>s</i> ≥ <i>n</i><sup>σ</sup> at every hard index. Unbounded indices give infinitely many distinct hard lengths.

The stronger assumption excluding an infinitely-often subexponentially optimal proof system gives hard formulas at every sufficiently large index. At each sufficiently large length ℓ choose <i>n</i> = 2<sup>h−1</sup> and apply the same restriction. This gives an exponential lower bound at every such length. Neither assumption supplies a reduction from SAT to ordinary MCSP. [Theorem 11](https://eccc.weizmann.ac.il/report/2026/091/download/#page=16)


<a id="foundations-initial-research--rounding-the-public-lists-in-chapter-9"></a>

#### Rounding the public lists in Chapter 9

There are ν formulas. Their public lists consist of terms of fixed width <i>D</i>, each with <i>D</i> distinct parties and a nonnegative mass. A formula is satisfied if the chosen parties contain a listed term. The mass in each formula is at most one. Party costs are positive integers at most <i>W</i>/(2<i>D</i>). Suppose an unknown set of cost ≤ <i>W</i> contains terms of total mass ≥ <i>x</i>ν, where 0 < <i>x</i> ≤ 1.

**Rounding theorem.** A deterministic algorithm using only the public lists and costs finds a set of cost ≤ <i>W</i> that satisfies at least the following fraction of the formulas.

> <i>x</i> / [2(2<i>D</i>+1)(1+4<i>D</i>²/<i>x</i>)<sup>D−1</sup>] ≥ <i>c</i><sub>D</sub><i>x</i><sup>D</sup>.

Here <i>c</i><sub>D</sub> = 1/[2(2<i>D</i>+1)(1+4<i>D</i>²)<sup>D−1</sup>]. The running time is polynomial in the public input length and <i>W</i> for fixed <i>D</i>. Hirahara’s source has <i>W</i> polynomially bounded. Revision 5, equation (9.16), gives exponent <i>D</i>+1. Monograph, Chapter 9 · [Hirahara, Theorem 5.2](https://eccc.weizmann.ac.il/report/2022/119/download/)


<a id="foundations-initial-research--use-the-last-party-of-a-term-as-a-knapsack-item"></a>

##### Use the last party of a term as a knapsack item

For each party divide its incident mass by its cost. Retain parties with ratio ≥ <i>x</i>ν/(2<i>W</i>). Removing the others from the unknown set loses mass ≤ <i>x</i>ν/2. The retained parties together cost ≤ 2<i>DW</i>/<i>x</i>. Pack them by next fit into public bins of capacity <i>W</i>/<i>D</i>. Each closed bin is more than half full, so their number is at most 1+4<i>D</i>²/<i>x</i>. Packing the retained part of the unknown set separately gives at most 2<i>D</i>+1 private bins.

Order the parties in each term. Partition the surviving mass by the public bins of the first <i>D</i>−1 parties and the private bin of the last. Some class has at least the displayed fraction times ν in mass. For every ordered tuple of <i>D</i>−1 public bins take its union. For a potential last party its profit is the mass of terms ending there whose other parties lie in that union. Count existing parties automatically and solve a zero–one knapsack of capacity ⌊<i>W</i>/<i>D</i>⌋ for additional parties. Each term contributes to a single profit, and the class’s private bin is a feasible choice. Each formula contributes at most one unit of mass, so the number satisfied is at least the captured mass. Trying every ratio threshold removes the dependence on the unknown <i>x</i>.

In the monograph’s gap-<i>g</i> source, no feasible set satisfies more than 1/<i>g</i> on a NO instance. Thus a uniform YES mass guarantee with <i>x</i>·<i>g</i><sup>1/D</sup> tending to infinity suffices for this deterministic test. The inference begins with the monograph’s public lists and hypotheses on the encoder.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 4](page-4.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 5 of 5 · [A conditional reduction to one ordinary MCSP instance, page 1 →](../02-conditional-reduction/page-1.md)

<!-- navigation:end -->
