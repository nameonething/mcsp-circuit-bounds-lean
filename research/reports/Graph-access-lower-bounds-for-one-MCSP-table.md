# How much of a graph must an exact MCSP cutoff read?

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/graph-cutoffs/README.md)

## Contents

- [1. Main results](#section-1)
- [2. The table and the cutoff](#section-2)
- [3. A switch at the square-root boundary](#section-3)
- [4. A cheap labeling of the NO graph](#section-4)
- [5. Indistinguishable labels](#section-5)
- [6. Error on both sides](#section-6)
- [7. Evaluating a sparsely changed polynomial](#section-7)
- [8. Sharing partial row sums](#section-8)
- [9. The costly YES also needs linear access](#section-9)
- [10. An endpoint table with an exact optimum](#section-10)
- [11. Why ten gates are impossible](#section-11)
- [12. Generating hard negative instances](#section-12)

<a id="page-1"></a>
<a id="section-1"></a>

## 1. Main results

*Research finding*

The monograph encodes the labeled adjacency list of a graph into one Boolean truth table. It asks whether an algorithm can write a cutoff s for which that table has a circuit of size at most s precisely on the YES graphs. We keep its table, its square-root cover budget and its ordinary two-input circuit basis.

> At infinitely many explicit orders N, any correct deterministic cutoff reads at least N/8 − 6⌊√N⌋ distinct adjacency rows on a designated NO input. The bound allows unlimited computation between reads. An algorithm that inspects every row could still run in polynomial time.

### Which information carries the lower bound?

Start from an odd prism whose table has a small circuit in a regular labeling. One local change puts the graph exactly on the YES boundary. If few rows have been queried, enough labels remain free that some consistent YES table requires linearly many gates. The two inputs demand different cutoffs despite having the same transcript.

The estimate also has a converse use. If two encodings differ in o(N) adjacency rows, their minimum ordinary circuit sizes differ by o(N). Combining this with the prism construction gives a linear lower bound on an expensive YES for randomized cutoffs that are perfectly sound. For algorithms with error on both sides we obtain a near-linear lower bound.

### A second exact size calculation

The endpoint-index table from the preceding rank-one feasibility study has exactly 2$`r_{L}`$ + 2$`r_{R}`$ + 3 gates for every pair of endpoint widths at least two. At the smallest widths the optimum is eleven. A constructive upper bound and two exhaustive searches close the one-gate interval. Identical endpoint tables arise on both feasibility sides, so this computation calibrates the encoding without separating them.

<a id="page-2"></a>
<a id="section-2"></a>

## 2. The table and the cutoff

*Graph model*

Let H have N vertices labeled 0 through N−1. H is obtained from a connected simple cubic graph by replacing each edge with a path of length three. Let τ(H) be the minimum size of a vertex cover. A graph is YES when τ(H) ≤ N/2 + ⌊√N⌋, and NO otherwise.

Use the first power Q = $2^{r}$ at least 6N, and the writer’s public polynomial basis of K = GF(Q). For each label u, put the codes of its neighbors, sorted by label, into coefficient slots 3u, 3u+1 and 3u+2. A code is the neighbor’s integer label plus one written as a field word. Unused slots are zero. These D = 3N words define $`P_{H}`$(X) of degree less than D. The table entry for two r-bit strings x,z is the binary inner product of z with the field coordinates of $`P_{H}`$(x).

The table determines the entire labeled graph. Coordinate masks recover each evaluation, and polynomial interpolation recovers all coefficients since D < Q. We write C(T) for the minimum number of arbitrary Boolean gates of fan-in two computing the full table, with unrestricted fanout. Free input or output negations can be absorbed into the full basis for these nontrivial outputs.

> A correct cutoff gives s ≥ C($`T_{H}`$) on YES inputs and s < C($`T_{H}`$) on NO inputs. To contradict correctness it suffices to preserve the transcript of a cheap NO on an expensive YES.

The algorithm knows N. One probe to a vertex label returns its full sorted adjacency row, including its degree. Later probes may depend on every previous answer. Randomized guarantees are per input, with probability over the algorithm’s coins. Graph-dependent advice or preprocessing supplied without charge would change the access model.

<a id="page-3"></a>
<a id="section-3"></a>

## 3. A switch at the square-root boundary

*Graph construction*

Take an odd t ≥ 3. The cubic prism consists of two t-cycles of rails joined by one rung in each column. Its independence number α is t−1. Taking a vertex at every rung would force alternation around an odd cycle. Skipping one rung permits alternation everywhere else. Cross the two rail edges at any one seam and the ladder becomes bipartite, with α = t by its rung matching. More generally, exchanging the two side names successively along the strip reduces any even number of switches to the straight prism. The initial side names can be kept fixed at rung zero.

In place of rung zero insert b copies in series of the monograph’s 12-vertex positive block. The block has adjacent ports, each joined to the subdivision vertex of a copy of $`K_{4}`$ with one edge subdivided. In each five-vertex cap the independent optimum is two even if that subdivision vertex is forbidden. The whole block therefore contributes five when at most one port is forbidden, and four when both are forbidden.

Replacing an edge by the block increases α by exactly five. An independent set of the original graph extends by five. If both old endpoints are used in the expanded graph, at most four block vertices are used and dropping one endpoint gives a legal original set. Each copy thus adds one to n/2−α for the cubic core of order n.

After double subdivision, N = 4n and τ(H)−N/2 = n/2−α. Indeed, if S is the chosen set of old vertices, the new internal vertices contribute at most one per old edge except for edges internal to S. Removing one endpoint per internal edge gives an independent old set of size at least |S|−e(S). An optimal old independent set attains equality in the total bound.

> For sufficiently large integers b, take the least odd t with 8t+48b ≥ b². Then N = 8t+48b lies in [b²,b²+16), so ⌊√N⌋ = b. The straight graph has excess b+1. Each one-switch graph has excess b.

### Straight and switched seams

Each of the two rows has one hollow subdivision vertex on the left and one on the right. Only the matching between these hollow vertices changes.

| Left hollow vertex | Right neighbor with straight seam | Right neighbor with switched seam |
| --- | --- | --- |
| Upper | Upper | Lower |
| Lower | Lower | Upper |

The four subdivision vertices keep their old outer endpoints. The vertical edges at the two ends of the drawing also persist.

<a id="page-4"></a>
<a id="section-4"></a>

## 4. A cheap labeling of the NO graph

*Circuit upper bound*

Attach each subdivision vertex to the same old endpoint before and after a seam switch. The switch replaces just the two edges connecting middle vertices, so precisely four vertex rows change. Each of the t seams uses a disjoint set of four rows.

For the straight prism, number the ordinary columns consecutively in width-eight blocks. A block contains two old vertices and two subdivision vertices for each of the rung and the two outgoing rails. Number the padding copies consecutively in width-48 blocks. Each copy has twelve old vertices, seventeen internal edges and an outgoing connector to subdivide. At rung zero the connector to the padding uses the positions allocated to that rung. A fixed number of boundary blocks handles joins and wraparound.

Within a run of width w, each neighbor slot at position i has exponent 3wi+c and neighbor code zero or wi+c′. The constants absorb the run origin. Away from the end blocks the order of neighbors stays fixed. For coordinate bit a, the value of bit a of wi+c′ repeats with period $`2^{a+1}`$/gcd(w,$`2^{a+1}`$). In one period a progression of step w crosses only O(w+1) of the intervals on which this bit is constant after wrapping. Here w is either eight or 48.

With Y = $X^{3w}$, the terms contributed by one interval and its repetitions are a power of Y times two geometric sums. A truncated last interval contributes one more. Repeated doubling computes a power and the corresponding geometric sum in O(r) field operations. The polynomial recurrence works also at Y = 0 and 1. There are r coefficient bits and a constant number of slot types. Multiplication and reduction in a polynomial basis use O(r²) binary gates per field operation.

> The designated NO table has an ordinary circuit of size B = O(r⁴), where r = Θ(log N). This is an upper bound on its unknown optimum. The finite replay reconstructs the actual label orders and compares affine rows at three padded graph sizes.

<a id="page-5"></a>
<a id="section-5"></a>

## 5. Indistinguishable labels

*Deterministic and one-sided bounds*

Run any correct deterministic cutoff on the designated straight NO. If q < t distinct rows were queried, some seam has all four of its changed rows unqueried. Switch that seam to obtain a YES graph. Fix the labels of all queried vertices and all their reported neighbors. This fixes at most 4q labels. Any permutation of the remaining labels preserves every answer, including the order in which this adaptive execution asks for them.

There are more than N/2 free labels. A connected graph of maximum degree three has at most N·$`6^{N}`$ automorphisms. Choose the image of a root, then the local order of its incident edges at each vertex to propagate images along a spanning tree. Hence at least (N−4q)!/(N·$`6^{N}`$) distinct labeled tables realize the same transcript. The binary logarithm of this count is Ω(N log N).

Circuits of size at most g on 2r inputs have at most O((g+1)log(g+2r+2)) bits of description, by specifying a gate function and two earlier wires per gate, then an output. Some consistent YES table therefore needs at least cN gates for a fixed c > 0. The cutoff returned on the NO must be below its own optimum, which is at most B. For large N this contradicts correctness on that YES.

> Every correct deterministic cutoff makes at least t = N/8−6⌊√N⌋ distinct probes on this NO. An always-correct randomized algorithm obeys the same bound almost surely.

For a randomized algorithm with perfect completeness, the coins give a correct cutoff simultaneously on every YES at this order with probability one, since there are finitely many such inputs. On those tapes that are also correct on the designated NO, the preceding argument applies. Thus if soundness there is at least 2/3, the probability of at least t probes is at least 2/3, and the expected count is at least 2t/3.

<a id="page-6"></a>
<a id="section-6"></a>

## 6. Error on both sides

*Randomized probes*

Start with the designated NO. Choose a uniform seam and switch it. Independently choose a uniform k-subset of the t−1 rungs away from the padding and transpose the labels of their two internal subdivision vertices. For a fixed seam, the old rung endpoints reveal which labels were transposed. Thus the resulting YES inputs give exactly binom(t−1,k) distinct tables for that seam.

Let L = O((B+1)log(B+2r+2)) be an upper bound on the logarithm of the number of circuits through size B, with B any positive polylogarithmic integer upper bound for the straight table. Put k = max(1,⌈c(L+1)/log N⌉) for a sufficiently large absolute c. Since k is polylogarithmic and t = Θ(N), binom(t−1,k) ≥ $((t-1)/k)^{k}$ exceeds 16·$`2^{L}`$ for all sufficiently large N. Consequently a random YES has complexity greater than B with probability at least 15/16.

Each rung transposition changes only its two middle rows and its two old endpoint rows. The rung footprints are pairwise disjoint. The seam footprints are also pairwise disjoint. Any fixed row therefore differs from the NO with probability at most 1/t+k/(t−1).

Couple the same coins on the NO and on the independent random YES. Given the coins, the NO query sequence is fixed. Its first discrepancy with the YES can occur only at a row on that sequence. A union bound gives a divergence probability of at most (1/t+k/(t−1)) times the expected number of distinct probes on the NO. On the NO the event s > B has probability at most 1/3. On the random YES its probability is at least 1−1/3−1/16. This constant difference forces a divergence with constant probability.

> For per-input success at least 2/3, the expected NO probe count is Ω(N/(1+(B+1)log(B+2r+2)/log N)). The run compiler gives Ω(N/((log N)³ log log N)).

<a id="page-7"></a>
<a id="section-7"></a>

## 7. Evaluating a sparsely changed polynomial

*Continuity of the ordinary minimum*

Let D field words describe a polynomial P. Work over GF($2^{r}$) in a polynomial basis, with r = Θ(log D). Exactly k of the D coefficients are nonzero. The scalar output is $`T_{P}`$(x,z) = 〈z,P(x)〉 in binary coordinates. For 1 ≤ k ≤ D, an ordinary circuit of the following size always exists.

> $`C(T_P)=O\!\left(k\log(2D/k)+\sqrt{D}(\log D)^2\right)`$. For k = 0 the scalar output is constant zero.

Set h = ⌈√D⌉, a = ⌈D/h⌉ and write the exponent as ih+j. Pad the last row with zero coefficients $`c_{ij}`$. Compute $x^{j}$ for 0 ≤ j ≤ h by successive field multiplication. Once the row sums $`V_{i}`$ = $`\sum_{j}`$ $`c_{ij} x^{j}`$ are available, Horner’s rule in $x^{h}$ combines them. This preparatory and final work costs O(√D r²) gates, including the mask dot product.

Field multiplication has binary bilinear rank t = O(r). Thus uv = $`\sum_{\ell}`$ $`A_{\ell}`$(u)$`B_{\ell}`$(v)$`c_{\ell}`$, with binary linear forms $`A_{\ell}`$, $`B_{\ell}`$ and fixed field outputs $`c_{\ell}`$. The all-extension linear rank theorem is used only for existence of nonuniform circuits. We charge O(r²) ordinary gates per input or output word for the linear coordinate maps. [Ballet, finite-field multiplication](https://doi.org/10.1006/ffta.1999.0255) · [Ballet and Pieltant, Theorem 1.1](https://arxiv.org/pdf/1003.1864)

For each ℓ form the binary input signals $`B_{\ell}`$($x^{j}$) and the public a-by-h binary matrix with entries $`A_{\ell}`$($`c_{ij}`$). This matrix has at most k ones, since zero field coefficients map to zero. Its row parities, recombined with the $`c_{\ell}`$, give every $`V_{i}`$. It remains to charge the t sparse binary matrices.

### A binary layer of a sparse field matrix

| Row | Coefficient words in $\mathrm{GF}(4)$ | Binary layer for the low bit |
| --- | --- | --- |
| 1 | $(0,3,0,0,1)$ | $(0,1,0,0,1)$ |
| 2 | $(2,0,0,0,0)$ | $(0,0,0,0,0)$ |
| 3 | $(0,0,1,2,0)$ | $(0,0,1,0,0)$ |

A binary linear form on each coefficient can remove nonzero entries. It cannot introduce a new one.

<a id="page-8"></a>
<a id="section-8"></a>

## 8. Sharing partial row sums

*Sparse matrix bound*

When k ≤ $D^{15/16}$, directly add the k entries of each binary layer. All t layers together cost O(kr), which is O(k log(2D/k)) because log(2D/k) ≥ (log D)/16. The square-root term already pays for field-coordinate conversion.

For larger k put L = ⌈D/k⌉ and m = ⌊log D/(4 log(4eL))⌋. For sufficiently large D we have 1 ≤ L ≤ 2$`D^{1/16}`$, m ≥ 1 and 1/m = O(log(2L)/log D). Partition the h signals into consecutive blocks of at most Lm. Precompute in every block the XORs of all subsets of size at most m. Removing one member gives a previously computed sum. The number of entries in a block is at most $(4eL)^{m}$ ≤ $D^{1/4}$, including the case L = 1. There are O(√D) blocks, even without using their full width.

In each row and block split its selected inputs into chunks of at most m. The number of lookups across the matrix is at most k/m + a⌈h/(Lm)⌉. Combining these partial sums costs no more than their number. Summed over t = O(log D) layers, this is O((k+D/L)log(2L)+√D log D). The lookup preparation costs O($D^{3/4}$ log D) across the layers. Since k > $D^{15/16}$, k absorbs that cost. Together with the field maps this proves the estimate.

For any two arrays P,Q at word distance k, the binary sum of their tables is the table of their coefficient difference. One final XOR works in either direction, giving |C($`T_{P}`$)−C($`T_{Q}`$)| ≤ C($`T_{P+Q}`$)+1. Since x log(2/x) tends to zero as x tends to zero, k = o(D) gives a uniform o(D) bound on the change of minimum size.

On same-order graph encodings, m changed sorted rows give k ≤ 3m, and moving s labels changes at most 4s rows in maximum degree three. A fixed linear circuit-size gap consequently requires a fixed positive fraction of the rows or labels to change. The estimate counts changes to the polynomial description. A correction can still affect many truth-table entries.

<a id="page-9"></a>
<a id="section-9"></a>

## 9. The costly YES also needs linear access

*Perfect soundness*

Choose a canonical one-switch prism $`Y_{0}`$ at the same order. Its full labeling orbit contains a fixed π($`Y_{0}`$) with minimum circuit size at least $`c_{0}`$N, by injectivity and the automorphism and circuit counts. Here $`c_{0}`$ is an absolute positive constant and π may depend on N.

Suppose a correct cutoff on this expensive YES queries q labels. Pull those labels back along π. When q < t some seam’s four middle rows avoid them. Toggle that seam in $`Y_{0}`$. There are now zero or two switched seams, so the graph $`G_{s}`$ is a NO. It differs from the regular straight NO in at most eight canonical rows. Direct evaluation of the constant number of changed monomials costs O(r³) extra gates, keeping its table at O(r⁴).

Prescribe π on the preimages of all queried labels and all their reported neighbors. These are at most 4q arguments. A partial bijection on a finite set extends to a permutation σ supported on its domain and image, for example by closing its directed paths. Hence σ moves at most 8q labels. The graph σ($`G_{s}`$) is NO and has exactly the expensive YES transcript. Its circuit size is at most O(r⁴ + q log(2N/q) + √N (log N)²), using the comparison to the canonical straight NO and the sparse bound. At q = 0 use just the sublinear remainder.

Choose c > 0 so small that q ≤ cN makes this upper bound strictly below $`c_{0}`$N for large N and still gives q < t. A cutoff high enough on the chosen YES then accepts this cheaper NO. Every correct deterministic cutoff consequently reads at least cN rows on that YES as well.

> Under perfect soundness, fix coins correct on every NO at this order, a probability-one event. On the fixed expensive YES, every tape that also gives a correct answer must make at least cN probes. Completeness 2/3 therefore gives Ω(N) probes in expectation.

<a id="page-10"></a>
<a id="section-10"></a>

## 10. An endpoint table with an exact optimum

*Ordinary gate count*

This independent calculation resolves the one-gate interval in the earlier rank-one endpoint construction. Four fields i,j,k,l name endpoints, the first two using $`r_{L}`$ bits and the last two $`r_{R}`$ bits. All bit strings are legal addresses. In binary arithmetic put $`A_{t}`$ = [i=t]+[j=t] and $`B_{t}`$ = [k=t]+[l=t]. The block has ones at (0,0), (0,1), (1,0). Its total Boolean function is

> T = $`A_{0} B_{0}`$ + $`A_{0} B_{1}`$ + $`A_{1} B_{0}`$ = ($`A_{0}`$+$`A_{1}`$)($`B_{0}`$+$`B_{1}`$) + $`A_{1} B_{1}`$.

At two bits per endpoint, denote the bits by h and x. Four gates compute x AND NOT h = [endpoint=1]. Four XORs form the two high-bit parities and the two parities of these four indicators. Two ANDs and one XOR complete the displayed expression. All eight primaries are essential. The next page gives the exhaustive lower bound of eleven.

At larger widths the effective valid bit for an endpoint is the conjunction of the negations of all its high bits. Splitting an essential bit into a conjunction of two fresh literals increases the minimum by exactly one. The conjunction gives the upper bound. For the lower bound pin one fresh literal to the value that transmits the other. It was essential, so at least one gate read it directly. Pinning makes that gate unary or constant, and full-basis gates can absorb its sign. This deletes at least one gate while computing the original function. All subsequent high-bit conjunctions remain essential.

Thus C(T) = 11 + (2$`r_{L}`$+2$`r_{R}`$−8) = 2$`r_{L}`$+2$`r_{R}`$+3 for $`r_{L}`$,$`r_{R}`$ ≥ 2. The measured scalar table is specified by the same block on both feasibility sides at equal index widths. Its exact minimum, including its additive constant, is common to both.

<a id="page-11"></a>
<a id="section-11"></a>

## 11. Why ten gates are impossible

*Finite proof*

Prune a minimum circuit to the ancestors of its output. Each gate uses two distinct signals and depends on both. After absorbing complements, it computes XOR or one of the four functions that indicates a single corner of the two-bit square. Follow a topological order and keep exactly those signals with an outstanding use. The eight primaries start live and a single output is left at the end. A gate that retains c of its two operands for subsequent use changes the live count by c−1. A g-gate realization therefore has total retention g−7. Ten gates allow at most three retentions.

The exhaustive state is a positive and a negative set of rows on the current live signals, initially the 256 labeled inputs. For each pair, each operation and each retained operand choice, project every reachable row to its new live signal values. If a positive and negative row coincide, no circuit suffix could distinguish them. Otherwise use the two projected image sets as the child state. A single live wire may use either output sign. Every minimum circuit follows one of these choices, including every fanout of intermediate gates. Each accepting path gives a circuit within the budget.

The C# search took all 204 consistent first-gate choices and applied no endpoint symmetry. Its counts by depth, starting at zero gates, are 1, 204, 33,392, 640,508, 11,036, 6,400 and 48, then zero. None of the 691,589 states reached a legal output. At the eleven-gate cap the same search found a witness.

The Python verifier uses a different collision test, translating bit-packed row sets by each single and double coordinate flip. It found no ten-gate circuit after 250,536 memoized states, agreed with unrestricted forward synthesis on 218 three-input threshold checks, and tested the eleven-gate schedule on every input. Both programs, their replay instructions and the defining expression are included in the archive.

### Reproducing the finite proof

The archive’s standard Python replay checks the lower bound without external solvers. Its optional C# replay builds the independent search from source, repeats both gate-cap decisions, and checks the synthesized witness against the unrestricted specification.

<a id="page-12"></a>
<a id="section-12"></a>

## 12. Generating hard negative instances

*A conditional consequence*

The monograph asks what a hypothetical deterministic SAT-to-MCSP reduction R must output on efficiently generated unsatisfiable formulas. A separate conditional result gives a randomized generator with large cutoffs and large essential tables at every sufficiently large index. This statement assumes both the reduction and the following distributional hardness.

Let two polynomial-time samplers at parameter k give equal-length strings. All outputs of the first belong to some language in NP and all outputs of the second lie outside it. Suppose every circuit of size at most 2<sup>$`k^{\eta}`$</sup> has distinguishing advantage at most 1/4 for some fixed η > 0 and all sufficiently large k. This is a security premise about the source pair.

Reduce the NP language to SAT, pad the formulas by tautologies to length at least k, and apply R. All intermediate strings have length poly(k). Put t = ⌊c $`k^{\eta}`$/log(k+2)⌋ for a small constant c. A distinguishing circuit flags malformed outputs and well-formed NOs with s ≤ t. For the latter it enumerates gate lists through size t, checking all rows and comparing the size to the supplied s. This costs $`2^{O((t+1)\log (k+2))}`$poly(k), within the distinguishing budget. It never flags a positive sample, so it flags at most 1/4 of the negative samples.

For the other negative samples C(T) > s > t. If p variables are essential, direct disjunctive normal form gives C(T) ≤ (p+2)$`2^{p}`$+2, and explicitness gives p = O(log k). Both s and $2^{p}$ exceed $k^{\eta /2}$ for large k. Sample negatives until those two public tests pass. The original formula is always unsatisfiable, its length is between k and poly(k), and the expected trial count is at most 4/3. This conditional generator preserves R’s actual cutoff and table.

### Remaining questions

A polynomial-time cutoff using all labeled adjacency rows for the original square-root writer remains open. A deterministic generator under the monograph’s baseline assumptions also remains open. The unconditional reduction from SAT to a single explicit ordinary MCSP instance remains an open problem. [Hirahara and Ilango, discussion of ordinary MCSP](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

### Proof notes and reproducibility

The [replay guide](../replays/graph-cutoffs/README.md) describes the programs and their scope. The [verification transcript](../replays/graph-cutoffs/verification.md) records the finite checks.

- [The graph-access report](../replays/graph-cutoffs/graph-access.md)
- [Adjacency probes and square-root cutoffs](../replays/graph-cutoffs/ordinary-forward/adjacency-probe-cutoffs.md)
- [The exact endpoint circuit and the ten-gate exclusion](../replays/graph-cutoffs/endpoint-exact/endpoint-exact.md)
- [The related index-table proof](../replays/graph-cutoffs/bilinear-next/index-table-proof.md)
- [Open questions for ordinary MCSP](../replays/graph-cutoffs/research-questions.md)
