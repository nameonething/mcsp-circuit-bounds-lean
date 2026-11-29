[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-13-section-8"></a>

#### 8. Sharing partial row sums

*Sparse matrix bound*

When k ≤ $D^{15/16}$, directly add the k entries of each binary layer. All t layers together cost O(kr), which is O(k log(2D/k)) because log(2D/k) ≥ (log D)/16. The square-root term already pays for field-coordinate conversion.

For larger k put L = ⌈D/k⌉ and m = ⌊log D/(4 log(4eL))⌋. For sufficiently large D we have 1 ≤ L ≤ 2$`D^{1/16}`$, m ≥ 1 and 1/m = O(log(2L)/log D). Partition the h signals into consecutive blocks of at most Lm. Precompute in every block the XORs of all subsets of size at most m. Removing one member gives a previously computed sum. The number of entries in a block is at most $(4eL)^{m}$ ≤ $D^{1/4}$, including the case L = 1. There are O(√D) blocks, even without using their full width.

In each row and block split its selected inputs into chunks of at most m. The number of lookups across the matrix is at most k/m + a⌈h/(Lm)⌉. Combining these partial sums costs no more than their number. Summed over t = O(log D) layers, this is O((k+D/L)log(2L)+√D log D). The lookup preparation costs O($D^{3/4}$ log D) across the layers. Since k > $D^{15/16}$, k absorbs that cost. Together with the field maps this proves the estimate.

For any two arrays P,Q at word distance k, the binary sum of their tables is the table of their coefficient difference. One final XOR works in either direction, giving |C($`T_{P}`$)−C($`T_{Q}`$)| ≤ C($`T_{P+Q}`$)+1. Since x log(2/x) tends to zero as x tends to zero, k = o(D) gives a uniform o(D) bound on the change of minimum size.

On same-order graph encodings, m changed sorted rows give k ≤ 3m, and moving s labels changes at most 4s rows in maximum degree three. A fixed linear circuit-size gap consequently requires a fixed positive fraction of the rows or labels to change. The estimate counts changes to the polynomial description. A correction can still affect many truth-table entries.

<a id="supplement-13-page-9"></a>
<a id="supplement-13-section-9"></a>

#### 9. The costly YES also needs linear access

*Perfect soundness*

Choose a canonical one-switch prism $`Y_{0}`$ at the same order. Its full labeling orbit contains a fixed π($`Y_{0}`$) with minimum circuit size at least $`c_{0}`$N, by injectivity and the automorphism and circuit counts. Here $`c_{0}`$ is an absolute positive constant and π may depend on N.

Suppose a correct cutoff on this expensive YES queries q labels. Pull those labels back along π. When q < t some seam’s four middle rows avoid them. Toggle that seam in $`Y_{0}`$. There are now zero or two switched seams, so the graph $`G_{s}`$ is a NO. It differs from the regular straight NO in at most eight canonical rows. Direct evaluation of the constant number of changed monomials costs O(r³) extra gates, keeping its table at O(r⁴).

Prescribe π on the preimages of all queried labels and all their reported neighbors. These are at most 4q arguments. A partial bijection on a finite set extends to a permutation σ supported on its domain and image, for example by closing its directed paths. Hence σ moves at most 8q labels. The graph σ($`G_{s}`$) is NO and has exactly the expensive YES transcript. Its circuit size is at most O(r⁴ + q log(2N/q) + √N (log N)²), using the comparison to the canonical straight NO and the sparse bound. At q = 0 use just the sublinear remainder.

Choose c > 0 so small that q ≤ cN makes this upper bound strictly below $`c_{0}`$N for large N and still gives q < t. A cutoff high enough on the chosen YES then accepts this cheaper NO. Every correct deterministic cutoff consequently reads at least cN rows on that YES as well.

> Under perfect soundness, fix coins correct on every NO at this order, a probability-one event. On the fixed expensive YES, every tape that also gives a correct answer must make at least cN probes. Completeness 2/3 therefore gives Ω(N) probes in expectation.

<a id="supplement-13-page-10"></a>
<a id="supplement-13-section-10"></a>

#### 10. An endpoint table with an exact optimum

*Ordinary gate count*

This independent calculation resolves the one-gate interval in the earlier rank-one endpoint construction. Four fields i,j,k,l name endpoints, the first two using $`r_{L}`$ bits and the last two $`r_{R}`$ bits. All bit strings are legal addresses. In binary arithmetic put $`A_{t}`$ = [i=t]+[j=t] and $`B_{t}`$ = [k=t]+[l=t]. The block has ones at (0,0), (0,1), (1,0). Its total Boolean function is

> T = $`A_{0} B_{0}`$ + $`A_{0} B_{1}`$ + $`A_{1} B_{0}`$ = ($`A_{0}`$+$`A_{1}`$)($`B_{0}`$+$`B_{1}`$) + $`A_{1} B_{1}`$.

At two bits per endpoint, denote the bits by h and x. Four gates compute x AND NOT h = [endpoint=1]. Four XORs form the two high-bit parities and the two parities of these four indicators. Two ANDs and one XOR complete the displayed expression. All eight primaries are essential. The next page gives the exhaustive lower bound of eleven.

At larger widths the effective valid bit for an endpoint is the conjunction of the negations of all its high bits. Splitting an essential bit into a conjunction of two fresh literals increases the minimum by exactly one. The conjunction gives the upper bound. For the lower bound pin one fresh literal to the value that transmits the other. It was essential, so at least one gate read it directly. Pinning makes that gate unary or constant, and full-basis gates can absorb its sign. This deletes at least one gate while computing the original function. All subsequent high-bit conjunctions remain essential.

Thus C(T) = 11 + (2$`r_{L}`$+2$`r_{R}`$−8) = 2$`r_{L}`$+2$`r_{R}`$+3 for $`r_{L}`$,$`r_{R}`$ ≥ 2. The measured scalar table is specified by the same block on both feasibility sides at equal index widths. Its exact minimum, including its additive constant, is common to both.

<a id="supplement-13-page-11"></a>
<a id="supplement-13-section-11"></a>

#### 11. Why ten gates are impossible

*Finite proof*

Prune a minimum circuit to the ancestors of its output. Each gate uses two distinct signals and depends on both. After absorbing complements, it computes XOR or one of the four functions that indicates a single corner of the two-bit square. Follow a topological order and keep exactly those signals with an outstanding use. The eight primaries start live and a single output is left at the end. A gate that retains c of its two operands for subsequent use changes the live count by c−1. A g-gate realization therefore has total retention g−7. Ten gates allow at most three retentions.

The exhaustive state is a positive and a negative set of rows on the current live signals, initially the 256 labeled inputs. For each pair, each operation and each retained operand choice, project every reachable row to its new live signal values. If a positive and negative row coincide, no circuit suffix could distinguish them. Otherwise use the two projected image sets as the child state. A single live wire may use either output sign. Every minimum circuit follows one of these choices, including every fanout of intermediate gates. Each accepting path gives a circuit within the budget.

The C# search took all 204 consistent first-gate choices and applied no endpoint symmetry. Its counts by depth, starting at zero gates, are 1, 204, 33,392, 640,508, 11,036, 6,400 and 48, then zero. None of the 691,589 states reached a legal output. At the eleven-gate cap the same search found a witness.

The Python verifier uses a different collision test, translating bit-packed row sets by each single and double coordinate flip. It found no ten-gate circuit after 250,536 memoized states, agreed with unrestricted forward synthesis on 218 three-input threshold checks, and tested the eleven-gate schedule on every input. Both programs, their replay instructions and the defining expression are included in the archive.

##### Reproducing the finite proof

The archive’s standard Python replay checks the lower bound without external solvers. Its optional C# replay builds the independent search from source, repeats both gate-cap decisions, and checks the synthesized witness against the unrestricted specification.

<a id="supplement-13-page-12"></a>
<a id="supplement-13-section-12"></a>

#### 12. Generating hard negative instances

*A conditional consequence*

The monograph asks what a hypothetical deterministic SAT-to-MCSP reduction R must output on efficiently generated unsatisfiable formulas. A separate conditional result gives a randomized generator with large cutoffs and large essential tables at every sufficiently large index. This statement assumes both the reduction and the following distributional hardness.

Let two polynomial-time samplers at parameter k give equal-length strings. All outputs of the first belong to some language in NP and all outputs of the second lie outside it. Suppose every circuit of size at most 2<sup>$`k^{\eta}`$</sup> has distinguishing advantage at most 1/4 for some fixed η > 0 and all sufficiently large k. This is a security premise about the source pair.

Reduce the NP language to SAT, pad the formulas by tautologies to length at least k, and apply R. All intermediate strings have length poly(k). Put t = ⌊c $`k^{\eta}`$/log(k+2)⌋ for a small constant c. A distinguishing circuit flags malformed outputs and well-formed NOs with s ≤ t. For the latter it enumerates gate lists through size t, checking all rows and comparing the size to the supplied s. This costs $`2^{O((t+1)\log (k+2))}`$poly(k), within the distinguishing budget. It never flags a positive sample, so it flags at most 1/4 of the negative samples.

For the other negative samples C(T) > s > t. If p variables are essential, direct disjunctive normal form gives C(T) ≤ (p+2)$`2^{p}`$+2, and explicitness gives p = O(log k). Both s and $2^{p}$ exceed $k^{\eta /2}$ for large k. Sample negatives until those two public tests pass. The original formula is always unsatisfiable, its length is between k and poly(k), and the expected trial count is at most 4/3. This conditional generator preserves R’s actual cutoff and table.

##### Remaining questions

A polynomial-time cutoff using all labeled adjacency rows for the original square-root writer remains open. A deterministic generator under the monograph’s baseline assumptions also remains open. The unconditional reduction from SAT to a single explicit ordinary MCSP instance remains an open problem. [Hirahara and Ilango, discussion of ordinary MCSP](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

##### Proof notes and reproducibility

The [replay guide](../../../research/replays/graph-cutoffs/README.md) describes the programs and their scope. The [verification transcript](../../../research/replays/graph-cutoffs/verification.md) records the finite checks.

- [The graph-access report](../../../research/replays/graph-cutoffs/graph-access.md)
- [Adjacency probes and square-root cutoffs](../../../research/replays/graph-cutoffs/ordinary-forward/adjacency-probe-cutoffs.md)
- [The exact endpoint circuit and the ten-gate exclusion](../../../research/replays/graph-cutoffs/endpoint-exact/endpoint-exact.md)
- [The related index-table proof](../../../research/replays/graph-cutoffs/bilinear-next/index-table-proof.md)
- [Open questions for ordinary MCSP](../../../research/replays/graph-cutoffs/research-questions.md)

<a id="supplement-14"></a>

### 10.14  Recovering covers from nonlinear addresses

[Standalone Markdown edition](../../../research/reports/Extracting-covers-from-nonlinear-addresses.md)



#### Contents

- [1. Main results](#supplement-14-section-1)
- [2. One representative per address](#supplement-14-section-2)
- [3. Saturating addresses before solving the graph](#supplement-14-section-3)
- [4. An encoder that defeats fixed training sets](#supplement-14-section-4)
- [5. Why the same cycle separates the algorithms](#supplement-14-section-5)
- [6. Recovering a large subgroup with exceptions](#supplement-14-section-6)
- [7. Two nonzero coordinates over a prime field](#supplement-14-section-7)
- [8. Dense columns that occur in repeated directions](#supplement-14-section-8)
- [9. A shared list of physical Fourier characters](#supplement-14-section-9)
- [10. One linear encoder for all sparse decoders](#supplement-14-section-10)
- [11. Replacing normalized functions by disjunctions](#supplement-14-section-11)
- [12. The same range lower bound at the exact cubic threshold](#supplement-14-section-12)
- [13. Exactly how many addresses are necessary?](#supplement-14-section-13)
- [14. Consequences and reproducibility](#supplement-14-section-14)

<a id="supplement-14-page-1"></a>
<a id="supplement-14-section-1"></a>

#### 1. Main results

*Research finding*

A public encoder reads the indicator vector of a subset of graph vertices and returns an address. A hidden decoder labels the addresses. The only given labels are zero on the empty input and one on the endpoints of every edge. A vertex is ignored when toggling its input never changes the decoded value. The other, essential vertices form a cover. The algorithm must return a verified cover no larger than this hidden support.

> Three different promises give deterministic recovery. The encoder may be arbitrary when maximal false inputs induce tractable graphs. For prime-field sums, two nonzero coordinates per column suffice at bounded graph degree. For decoders whose composed functions have sparse physical Walsh expansions, one can construct a single short linear description shared by all compatible functions.

For the first result, saturation produces a list with a locally maximal false set containing every ignored vertex. A graph solver inside this set recovers the required cover. When every false set is independent, a single prefix pass takes at most 1+NM address queries for N vertices and M addresses.

A fixed list of training sets behaves differently. An explicit construction on a 1,539-cycle lets none of 378 honest training sets recognize more than nine of the 769 ignored vertices. On that very encoder, the prefix algorithm returns a minimum cover of 770. The distinction is in how the algorithm uses the same address evaluations.

There is a further limit at the exact gate allowance. On a connected double subdivision of a cubic graph, a linear-size public address range supports optimal read-once witnesses. A common encoder for the disjunctions on all their supports needs $2^{\Omega ((\log  N)^{2})}$ addresses. An arbitrary bounded-degree nonlinear extractor could still return one verified cover. For unrestricted graph degrees the previous continuation gave an ETH lower bound for universal exact extraction.

<a id="supplement-14-page-2"></a>
<a id="supplement-14-section-2"></a>

#### 2. One representative per address

*Nonlinear evaluators*

Let G = (V,$`E_{G}`$) be a simple graph on N vertices. A public function E takes at most M values. For a hidden decoder d, F(X) = d(E(X)), F(∅) = 0 and F({u,v}) = 1 for every edge. Let J be the ignored coordinates and S = V outside J. Two ignored endpoints would give the edge the value of the empty set, so J is independent. Every neighbor of J has positive singleton value.

First assume all false inputs are independent. This includes every monotone fitting F. In a fixed vertex order, keep one largest independent subset of the processed prefix per represented address. Start with the empty set. Copy the old candidates, extend each by the next vertex if independent, and keep a largest representative per new address. Equal-size ties are arbitrary. Only the address and the graph are used.

Inductively there is a retained false subset of size at least the number of ignored vertices in the prefix. When the next vertex is essential the old candidate suffices. When it is ignored, add it. Ignorance preserves falsity and the promise makes the extension independent. Replacing a candidate by a larger one of the same address preserves its hidden label. At termination the largest verified independent set has size at least |J|. The complement has size at most |S|. Cached skip transitions give at most 1+NM forward queries.

For a disjunction on S the candidates include the exact ignored part of every prefix. Each false subset is contained in that ignored part, so equality in size forces the identical set. Without the independence filter the final list of at most M thus contains the ignored set of every disjunction compatible with the evaluator. Independently, two such complete ignored sets cannot share an address, since the two decoders would certify containment in both directions.

The earlier archive established the all-false-independent theorem by iterating independent extensions. The prefix pass gives its query bound directly. The next result removes the independence filter and strengthens the graph promises that iteration can handle.

<a id="supplement-14-page-3"></a>
<a id="supplement-14-section-3"></a>

#### 3. Saturating addresses before solving the graph

*Exact recovery with a residual solver*

Start from the empty set. Each stored representative X proposes X∪{v} for every v outside X, regardless of graph edges. Keep one representative per address, updating only on a strict size increase or at a new address. Process each updated representative until none changes. At most M(N+1) updates can occur. Testing the one-vertex extensions costs at most 1+NM(N+1) forward queries.

At termination, some stored address still decodes to zero. Let Y be a largest representative among all zero addresses, solely for the proof. If F(Y∪{v}) = 0 for a missing vertex v, the representative at its address must be at least |Y|+1, a contradiction. Thus Y is a locally maximal false input under single-vertex addition. In particular it contains every ignored vertex, since adding an ignored vertex would preserve zero.

> If every locally maximal false Y induces a graph with vertex-cover number at most b, exact recovery relative to |S| takes $`2^{O(b)}`$·poly(N,M) time plus the cost of the forward queries. No restriction on graph degree or support surplus is required.

For each final representative run the bounded vertex-cover algorithm in its induced graph, branching on the endpoints of an uncovered edge for at most b deletions. If a cover within budget exists, select the smallest found. Removing it leaves a maximum independent subset of that representative. The hidden Y contains J, so the size of its independent optimum is at least |J|. Take the largest verified independent set across all successful trials and return its complement. A supplied b = O(log N) allows polynomial time. The guarantee depends only on locally maximal false inputs, even if other candidates exceed the budget.

The same proof applies whenever a polynomial algorithm recognizes a graph class containing the induced graphs of all locally maximal false sets and finds a maximum independent set in that class. For example one may test for bipartiteness and solve by matching. Earlier bounds on the number of edges inside every false input gave an additive error. Here a false input can contain arbitrarily many edges and the returned cover still meets |S| exactly.

On a graph with an edge, seed the search with both the empty input and one edge. A largest representative of either hidden label contains J by the same extension proof. The label opposite to F(V) gives a proper subset. Thus the list always contains a proper induced subgraph containing all of J, even without a graph-class promise.

<a id="supplement-14-page-4"></a>
<a id="supplement-14-section-4"></a>

#### 4. An encoder that defeats fixed training sets

*Scope of the lower bound*

For a training set T, the face test marks a vertex v outside T when the images E(X), X⊆T, and E(X∪{v}), X⊆T, are disjoint. Unmarked vertices are predicted ignored. If T⊆J, every truly positive singleton receives a mark. This predictor underlies the randomized approximate-recovery argument in the preceding continuation.

Fix constants C,a > 0, integer r ≥ 1 and 0 < η < 1. Prescribe any list of at most $N^{C}$ training sets of size at most $(\log  N)^{a}$. The list can use the graph and all public answers on inputs of weight at most r. There is an actual polynomial-time evaluator with at most $`\sum_{i\le r}`$ binom(N,i)+N+2 addresses, fitting the disjunction on a chosen nonempty cover. For every listed row $`T_{i}`$ and every honest T⊆$`T_{i}`$∩J, the face test recognizes at most $N^{\eta +o(1)}$ ignored vertices. For r = 1 the range is linear.

For the construction give the low-weight input sets separate public labels. Among the other inputs, those meeting the cover get a common positive label. A negative set contained in a training row gets a color determined by a short subset of its elements. All remaining negative sets share a default label. The decoder marks the positive label and the appropriate low-weight labels. It therefore realizes precisely the disjunction.

To obtain the short subset, start at the empty fingerprint f. Among the dictionary rows containing f, collect in $`B_{f}`$ the vertices appearing with frequency at least $N^{-\eta}$. For a set X contained in a row, append the least member of X outside $`B_{f}`$ until X⊆$`B_{f}`$. Each addition cuts the number of containing rows by a factor strictly below $N^{-\eta}$, so at most ⌈C/η⌉ additions occur. Each $`B_{f}`$ has size at most $(\log  N)^{a} N^{\eta}$.

<a id="supplement-14-page-5"></a>
<a id="supplement-14-section-5"></a>

#### 5. Why the same cycle separates the algorithms

*An actual evaluator*

Fix a training row $`T_{i}`$. There are polylogarithmically many possible fingerprints inside it. Put their containers and the row itself in an exceptional set $`W_{i}`$ of size $N^{\eta +o(1)}$. If j lies outside $`W_{i}`$ and X⊆$`T_{i}`$, then a fingerprint assigned to X∪{j} must contain j. Otherwise that fingerprint’s container would already contain j. Different outside vertices thus use disjoint possible extended keys.

Color fingerprints using a 2t-wise independent polynomial hash followed by reduction into N colors. For t fixed outside vertices, a union bound over polylogarithmically many key choices per vertex gives collision probability at most $(2L^{2}/N)^{t}$, where L bounds the possible keys in one row. Conditioning on the chosen old key colors leaves the t distinct extended keys independent. A factorial-moment bound puts the probability of at least $N^{\eta}$ spoiled vertices in a row below (4L²/$`N^{\eta}`$)<sup>t</sup>. Taking t > (C+1)/η covers all rows. The finite polynomial hash family permits deterministic seed search in polynomial time for these fixed constants. The archive gives the integer construction and the complete bounds.

An unspoiled j outside $`W_{i}`$ has a new address on every extended face. Its low-weight addresses are distinct, and any larger input uses the default or a color that the old face lacks. Thus the predictor marks it even if it is ignored. On odd cycles the archive also checks the usual edge-endpoint and double-cover matching repairs on wrong training guesses.

> On the 1,539-cycle, the 378 maximal honest trainings each identify at most 9 of 769 ignored vertices. Running the prefix algorithm on exactly the same order, label function and graph takes 1,916,038 forward calls and returns a minimum cover of 770. On the 99-cycle the same comparison gives an exact cover of 50 in 7,652 calls.

A separate adaptive bound applies before enough addresses have been seen. If a deterministic algorithm uses at most M−1 distinct queries, answer each new query with a fresh address. Afterward use any minimum cover to label the transcript by its disjunction, adding at most one address if a label was missing. This extends the transcript to a polynomial-range evaluator. A guaranteed oracle algorithm in this query regime can therefore be simulated by a graph-only algorithm with the same cover guarantee. The prefix algorithm queries beyond this regime.

<a id="supplement-14-page-6"></a>
<a id="supplement-14-section-6"></a>

#### 6. Recovering a large subgroup with exceptions

*Additive encoders*

Now let the address be a fixed offset plus $`\sum_{v\in X}`$ $`g_{v}`$ in an explicitly represented finite abelian group of order M. Encode J using its difference set $`D_{J}`$ = Σ(J)−Σ(J), where Σ(J) is the set of Boolean subset sums of the physical ignored columns. Any physical column in $`D_{J}`$ is ignored. If an essential v had such a column, two ignored-only subsets would equalize the before and after addresses on every assignment of the other essential bits.

Suppose there is a subgroup H whose physical columns are all ignored and at most b ignored vertices have columns outside H. The subgroup and the exceptional vertices are hidden. In a graph of maximum degree Δ, a verified cover of size at most |S| can be found in $M^{O((\Delta +1)^{3})}$ $2^{O((\Delta +1)b)}$ poly(N,M) time given the numerical bound b.

Use the heavy-subgroup search from the preceding continuation, reproduced in the archive. At each node contract a proposed subgroup, take the remaining zero-labeled vertices if independent, and delete them and their neighbors. Record a greedy maximal independent set on the residual of order n′. When n′ ≤ 2b(Δ+1), also solve that entire residual exactly. The heavy-subgroup search publicly enumerates children, one nontrivial child inside any subgroup carrying at least p′ = 1/(2(Δ+1)) of the residual label mass. Its tree-size bound is $M^{O((p′)^{-3})}$.

Along a path inside H, all committed vertices belong to J and their deleted neighbors do not. If greedy is still too small, more than n′/(Δ+1) residual vertices belong to J. Unless exact residual solution already applies, more than p′n′ have labels inside H. Continue inside H. The contracted subgroup strictly grows and the incumbent is always verified. Some path gives an independent set of size at least |J|.

For bounded exponent e, the previous aperiodic signed-sum bound supplies a public b = O(e log M log log(2M)) for a suitable stabilizer. The new residual step gives exact deterministic time $N^{O(\log  \log  N)}$ for fixed e and Δ and polynomial M. The next special case reduces this to polynomial time.

<a id="supplement-14-page-7"></a>
<a id="supplement-14-section-7"></a>

#### 7. Two nonzero coordinates over a prime field

*Exact polynomial-time extraction*

Fix a prime p and Δ. Suppose each input column in GF$`(p)^{r}`$ has at most two nonzero entries in some common basis. The basis need not be supplied. For M = $p^{r}$ polynomial in N, deterministic exact extraction at |S| is possible for every fitting decoder and every input multiplicity. For p = 2,3 the earlier signed-span theorem already covers arbitrary columns. Consider p ≥ 5.

Let c = 8 binom(p,2)(3p−4)+p−1 and k = ⌈c/2⌉. Any c bases of two-coordinate vectors in a common ambient coordinate system have all vectors of their space as Boolean subset sums. [Esperet, de Joannis de Verclos, Le and Thomassé, Corollary 4](https://arxiv.org/pdf/1701.03366)

Start with the zero subgroup and pass repeatedly to quotients. In quotient dimension d, let A be the multiset of nonzero ignored columns. If |A| ≥ kd, a nonzero subspace U maximizes |A∩U|−k dim U among all subspaces, including zero. Then for every W⊆U that is a subspace, |(A∩U) outside W| ≥ k(dim U−dim W). Applying the matroid union rank formula to k copies of the vector matroid gives k bases of U on pairwise disjoint physical positions. [Edmonds and Fulkerson, matroid partition](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf)

Project U isomorphically onto pivot coordinates, which preserves two-sparsity. The k bases and their negatives give at least c two-coordinate bases. Their subset sums cover U, equivalently the original positions have all of U as signed sums since selecting both signs cancels. Add the lifted subgroup to the existing signed-sum subgroup. The physical positions used at this stage were nonzero after quotienting and thus disjoint from the positions already used.

Contract U one chosen basis vector at a time. To quotient by v eliminate a coordinate i with $`v_{i}`$ ≠ 0 by subtracting ($`x_{i}`$/$`v_{i}`$)v and dropping i. A vector that loses one nonzero coordinate gains at most one other. Every later column stays two-sparse. When the process stops, fewer than kr ignored nonzero positions remain outside the constructed subgroup, or the quotient is trivial. The preceding theorem with b = kr applies. The extraction algorithm never searches for that hidden basis.

<a id="supplement-14-page-8"></a>
<a id="supplement-14-section-8"></a>

#### 8. Dense columns that occur in repeated directions

*A second prime-field case*

There is also an exact bounded-degree result for dense prime-field columns. Fix a prime p ≥ 5 and put m = ⌈(p+1)/4⌉. Suppose each occurring nonzero type {g,−g} has at least m physical positions. Then a verified cover of size at most |S| can be recovered in polynomial time for M = $p^{r}$ polynomial in N. Previously, filling each individual cyclic subgroup by signed sums needed (p−1)/2 copies. For p = 7 this reduces three copies to two.

The signed coefficient interval A = {−m,…,m} modulo p is arithmetic in the following sense. Each member is the midpoint of two distinct members. An interior point uses its immediate neighbors. For the endpoint m take −m and 3m−p. These are distinct, in the interval, and sum to 2m modulo p. Negate this pair for the other endpoint. A theorem of Nagy, Pach and Tomon states that the union of p linear bases spans the entire vector space using one coefficient from any fixed arithmetic set A for each position. [Nagy, Pach and Tomon, Lemma 7.1](https://cs.bme.hu/~ppp/publications/Coset_covers.pdf)

Coordinates with equal labels have the same essential status by permutation symmetry. For inverse labels, the transformation (x,y) ↦ (1−y,1−x) preserves their summed contribution, so they also have the same status. Partition each ignored nonzero inverse type into bundles of sizes between m and 2m−1. Its signed physical choices include ag for every a in A regardless of the individual orientations.

Work in a quotient of dimension d. If at least pd ignored bundles have nonzero images, the preceding subspace maximization and matroid-union argument with k = p yields p position-disjoint bases in a common nonzero subspace U. The arithmetic-set theorem fills U using bundle coefficients from A. Lift and accumulate the subgroup using disjoint physical positions. At termination fewer than pr nonzero bundles remain, so at most (2m−1)pr ignored physical vertices are exceptional. The residual solver gives exact recovery. If at most h physical positions lie in deficient types, simply add h to the exception bound. In particular h = O(log N) is admissible.

The replay tests the exact arithmetic-interval threshold at every prime through 211. It also expands physical signed choices and checks the resulting dense basis sums in dimension two over four fields. No coordinate sparsity is needed in this argument.

<a id="supplement-14-page-9"></a>
<a id="supplement-14-section-9"></a>

#### 9. A shared list of physical Fourier characters

*Arbitrary nonlinear addresses*

For x,u in GF$`(2)^{N}`$, let $`χ_{u}`$(x) = $(-1)^{u\cdot x}$, with values in GF(3). These characters form a basis of all functions to GF(3) because their Gram matrix has nonzero diagonal $2^{N}$. Regard the decoded Boolean value as 0 or 1 in GF(3). Its sparsity s counts nonzero Walsh coefficients in this field. This assumption concerns the composed function on physical inputs. The public evaluator can be arbitrary.

> For supplied s ≥ 1, construct in poly(N,M,s) time a public list of O(M(1+Ns)²) characters containing every nonzero Fourier term of every compatible function of sparsity at most s. The list may include other characters.

Choose q, a power of two, greater than (s−1)(N−1), with q ≥ 2. Use all shifts w(a,b) for a,b in GF(q), whose ith bit is the field trace Tr($ba^{i}$), i = 0,…,N−1. For each u put U(T) = Σ $`u_{i} T^{i}`$. Given a term u in an s-sparse polynomial, some a separates U(a) from the values for all its other terms by the polynomial root bound. For this a, summing the translates F(x+w(a,b)) with weights $(-1)^{Tr(bU(a))}$ over b isolates a nonzero multiple of $`χ_{u}`$(x) by character orthogonality. The scalar q is invertible in GF(3).

Every translate of F lies in the span of the public functions 1[E(x+w) = address], one for each shift w and address. Thus every genuine $`χ_{u}`$ lies in a shared feature space of dimension at most Mq². The algorithm can use the distinct address columns actually seen in each finite evaluation matrix. It need not enumerate unreachable address names.

To construct the list, grow frequency strings one bit at a time. For a provisional list of h distinct prefix characters choose h physical prefix inputs where their h-by-h evaluation matrix is nonsingular. One deterministic method builds the row of ones and closes its span under coordinatewise multiplication by the sign pattern for each single input-bit flip. Gaussian elimination keeps an independent basis of actual evaluation rows. The row space is full by orthogonality. Set future input bits to zero and keep the candidates whose restricted signatures lie in the span of the public feature signatures. Every true prefix survives. At most Mq² signatures survive, since the tested character signatures are independent. This inductive procedure needs only polynomially many forward queries.

<a id="supplement-14-page-10"></a>
<a id="supplement-14-section-10"></a>

#### 10. One linear encoder for all sparse decoders

*Entropy and constructive compression*

Let $`F_{1}`$,…,$`F_{h}`$ be any collection of compatible Boolean functions, each with at most s nonzero GF(3) characters. The joint binary rank of all their frequency vectors is at most s H(E(X)) ≤ s $`\log_{2}`$ M for uniform X. One can construct a public linear map of rank at most ⌊s $`\log_{2}`$ M⌋ through which every compatible s-sparse Boolean function factors.

To prove the entropy bound, consider a new function after earlier frequencies have spanned B. Select at most s shifts for which the translate-sign matrix on its distinct terms is invertible. Such rows exist by character independence. The values of the new function at these shifts recover every supported character at X by linear inversion over GF(3). If m new frequency directions extend B, their independent parity bits have conditional entropy m given B(X). Here B(X) records the parities for any basis of B.

The conditional entropy of all the selected shifted outputs is at most the sum of their conditional entropies. Under uniform X, translating X also translates B(X) by a constant, so each summand equals H($`F_{j}`$(X) given B(X)). Earlier functions are determined by B(X). Thus m ≤ s H($`F_{j}`$ given earlier functions). The chain rule summed over j bounds the total rank by s times the joint entropy, at most s H(E(X)).

For the algorithm, enumerate all polynomials on at most s frequencies of the public list from the preceding page. Test whether they are Boolean using all patterns on a basis of their at most s frequency vectors. Keep the Boolean candidates. If their joint rank exceeds s $`\log_{2}`$ M, greedily choose a subfamily first crossing that bound. Its joint rank R is at most s $`\log_{2}`$ M + s. The entropy inequality applied with its joint value as the encoder shows it assumes more than M different joint patterns.

Enumerate all $2^{R}$ patterns on a frequency basis and lift them to physical inputs by binary linear algebra. Query E at witnesses for M+1 distinct joint outputs. Some pair has the same address, so every candidate separating that pair can be deleted. At least one is deleted and all genuinely compatible functions survive. Repeating eventually leaves a joint frequency basis of rank at most s $`\log_{2}`$ M. It is the promised public linear map. The runtime is $(NM)^{O(s)} 2^{O(s \log (s+1))}$ up to polynomial preprocessing, and is polynomial for fixed s.

<a id="supplement-14-page-11"></a>
<a id="supplement-14-section-11"></a>

#### 11. Replacing normalized functions by disjunctions

*What the range must remember*

A normalized fitting function has positive singleton value at every essential vertex. This holds automatically if its essential set is a minimum cover. Each such vertex has an ignored neighbor, and the corresponding edge gives the singleton’s value. Write K for the number of different singleton addresses and d = ⌊log₂ M⌋.

For any X one can compute B⊆X of size at most d satisfying X⊆J if and only if B⊆J, simultaneously for every normalized compatible decoder. Process the elements of X in order, adding one to the current B. If its size reaches d+1, two distinct subsets U,W have the same address. Drop one v in their symmetric difference. If every remaining vertex of B were ignored but v essential, the two decoded outputs would be zero and the positive singleton value at v. Their equal address rules this out. Dropping v thus preserves the equivalence. At most 2M evaluations per added vertex find a collision.

Use the set of singleton addresses in B as the new address of X. For each compatible normalized F, the disjunction on its support is one exactly when one of these singleton addresses decodes positively. The new common range has at most $`\sum_{i\le d}`$ binom(K,i) values. Complementing the final prefix representatives from page [2](#supplement-14-page-2) gives a list containing all such supports, possibly with extraneous candidates. All computations use the original forward evaluator.

> In the worst case a single public encoder representing all these disjunctions needs $2^{\Omega ((\log  M)^{2})}$ addresses. This matches the exponent order of the construction and holds even if all of the relevant supports are minimum covers, when degree is unrestricted.

Use the earlier coset-clique example. Give each word of GF$`(2)^{r}`$ one vertex and sum the selected words to obtain M = $2^{r}$ addresses. Fix a subspace U of dimension h = ⌊r/2⌋ and make each coset a clique. For every complement W of U, let the decoder test whether the sum lies outside W. It fits all edges. Its ignored vertices are exactly W, one per clique. There are $2^{h(r-h)}$ such complements, graphs of the linear maps from a fixed complement to U. On input X = W the disjunction for W is zero, whereas every other complement’s disjunction is one. The common encoder must distinguish all these X.

For a connected degree-two example, interleave the word vertices around a cycle with separator vertices all carrying one new independent column. Keep the same decoders with W in the old space. All edge sums have a nonzero new coordinate and the complements remain distinguishable, with 2M available original addresses. Here the example allows support surplus. Both lower bounds concern a common re-encoding of all disjunctions. Returning any one good cover is easier on these graph families.

<a id="supplement-14-page-12"></a>
<a id="supplement-14-section-12"></a>

#### 12. The same range lower bound at the exact cubic threshold

*Connected double subdivisions*

The worst-case range is already necessary on the monograph’s connected twice-subdivided cubic graphs when every hidden support is a minimum cover. Every witness below is a read-once formula using exactly τ−1 gates. The original public encoder has only O(N) addresses.

Let m = $2^{d}$, d ≥ 2. For every g in GF$`(2)^{d}`$ form a triangle on variable vertices (g,0),(g,1) and a hub. Join each hub to its own vertex on a common m-cycle. Attach one five-vertex cap to each variable vertex by its port. The cap is $`K_{4}`$ with one edge subdivided, using its subdivision vertex as port. This makes a connected simple cubic core with 14m vertices and 21m edges.

For a hidden parameter a in GF$`(2)^{d}`$, choose as ignored (g,t) with t = a·g, alternate cycle vertices, and the two old endpoints of the removed edge in each cap. This is an independent set meeting the maximum within each triangle, the cycle and each cap, so α = 11m/2. The hubs and ports are fixed essential vertices. Every core edge except the variable pair in each triangle has a fixed essential endpoint.

Double subdivide. On a variable-pair edge give its new vertices the opposite endpoint’s variable labels, so statuses alternate along the path. On any other edge, choose the new vertex next to a fixed essential endpoint as fixed ignored and make the other fixed essential. Each old edge contributes one new ignored vertex. The subdivision identity from the companion report proves maximal size α(H) = 53m/2 on N = 56m vertices. Its complement has size τ(H) = 59m/2.

The public address stores the OR of the fixed-essential input bits and the sum in GF$`(2)^{d+1}`$ of the selected variable labels (g,t). On this sum the hidden decoder applies t+a·g and ORs it with the fixed flag. Every edge is positive. On physical inputs this is the OR of one disjunction and one parity on disjoint essential sets. It uses |S|−1 = τ−1 gates, optimal by the essential-input bound.

For a k-dimensional subspace U, query the input consisting of original (g,0) vertices for a basis of U. The disjunction on $`S_{a}`$ returns zero exactly when a is orthogonal to U. Distinct U give distinct profiles over the m decoders, forcing distinct common addresses even on weight-k inputs. The graphs of linear maps from k fixed coordinates to the other d−k give $2^{k(d-k)}$ such U. At k = ⌊d/2⌋ this proves the quasipolynomial lower bound with M ≤ 4m. The construction allows any individual minimum cover to be recovered directly.

<a id="supplement-14-page-13"></a>
<a id="supplement-14-section-13"></a>

#### 13. Exactly how many addresses are necessary?

*Counting all disjunction profiles*

Fix the m hidden parameters in the preceding cubic example. Two physical inputs can share an address in a common disjunction encoder precisely when all m support disjunctions give them the same output. The smallest possible range is therefore the exact number of distinct output profiles. For these witnesses the profiles are indexed by all affine subspaces of GF$`(2)^{d}`$ and one additional empty set.

An input that includes a fixed essential vertex has no parameter on which the disjunction returns zero. Otherwise, each selected variable with label (g,t) imposes the equation a·g = t for that disjunction to be zero. The simultaneous solution set is empty or affine. Conversely, for any affine subspace, choose a basis of its normal space and the corresponding right-hand sides. The original endpoint with each of those labels is present. The selected endpoints realize exactly that subspace. A fixed essential vertex realizes the empty set of parameters.

Let [d choose k]<sub>2</sub> denote the Gaussian binomial coefficient, the number of k-dimensional linear subspaces in GF$`(2)^{d}`$. Each has $2^{d-k}$ affine translates. Thus the exact minimum common range for the displayed m functions is

```math
1+\sum_{k=0}^d 2^{d-k}\genfrac{[}{]}{0pt}{}{d}{k}_{2}=2^{\lfloor(d+1)^2/4\rfloor+O(1)}.
```

The product formula for [d choose k]<sub>2</sub> bounds it between $2^{k(d-k)}$ and a constant times that quantity, since the product of (1−$`2^{-j}`$) over positive integers j is positive. The maximum exponent in the displayed sum is (k+1)(d−k) at a middle dimension. The other terms decay quadratically in the displacement in their exponents, so their total is within a constant multiple of the maximum. Storing a reduced system of equations or a single inconsistency code attains the exact range. All 4m addresses of the original encoder are reachable.

For d = 6, the original graph has 3,584 vertices and the encoder has 256 addresses. Across 64 minimum-support witnesses the replay obtains exactly 26,388 disjunction profiles. Listing the 64 witnesses or returning one minimum cover has a different output requirement.

##### Placing the examples exactly at the square-root cover budget

The core excess n/2−α is B = 3m/2. Insert copies of $`K_{3,3}`$ with one edge removed in series along a fixed spine edge, using the missing edge’s endpoints as ports. Its independent optimum is three if at most one port is forbidden and two if both are forbidden. The edge-replacement argument from the companion report therefore adds six core vertices and three independent vertices per copy. Choose one entire side as fixed ignored, oriented to avoid the old ignored endpoint. All new statuses are fixed. Double subdivision adds 24 vertices per copy and preserves excess. For all d ≥ 5 take the first order N′ ≥ B². Then B² ≤ N′ < B²+24 and τ(H′) = N′/2 + ⌊√N′⌋. The disjunction profiles still include every original system and no additional types. At d = 6 this gives N′ = 9,224, τ = 4,708 and the same 26,388 profiles. Since log N′ = Θ(d), the exponent-order obstruction also holds at this exact budget.

<a id="supplement-14-page-14"></a>
<a id="supplement-14-section-14"></a>

#### 14. Consequences and reproducibility

*Reading the guarantees*

A shift z is a period of F precisely when it is orthogonal to each nonzero frequency vector of F. Indeed translation multiplies a term by $`χ_{u}`$(z) and the character basis is independent over GF(3). The essential coordinates are the union of the supports of those vectors. If their binary span has dimension at most t, some t of the listed vectors, allowing repeats or zero, already give that union. Enumerate these choices and return the smallest verified cover. The empty support is also tested. Running time after the list is built is $`(1+Mq^{2})^{O(t)}`$poly(N). Taking s = $2^{t}$ suffices for any function of t physical parities.

An earlier archive already proved recovery for a fixed number of physical parities using vectors of many translated addresses. The present construction tests individual translated indicators in one shared linear span. It also supplies a single public linear map for all compatible sparse functions. It allows nonlinear evaluators and does not assume that Walsh coefficients over the reals coincide with those over GF(3).

##### Independent checks in the archive

The representative checker verifies 892 fitting-function/encoder cases on up to three vertices, branches on induced cover budgets, and runs the two cited odd-cycle comparisons using the exact encoder from the static-list construction. In paired stars the locally maximal false input can span all 58 edges while a cover budget of two recovers the exact independent optimum.

The sparse prime-field checker verifies quotient kernels and coset shifts for 19,662 two-supported column/vector pairs in dimension three over GF(5) and GF(7). A separate 32-vertex incidence case returns an independent set of 24, where greedy alone finds eight. The character checker compares public lists with complete small Walsh spectra, tests the entropy inequality and exercises candidate removal by address collisions. The disjunction checker compares the compressed tests with hidden supports and distinguishes all 512 complementary subspaces in its largest example.

##### Remaining boundary

An arbitrary fitting function can have many Fourier terms and can be false on induced graphs whose independent-set problems remain difficult. Dense columns without a multiplicity promise over GF(p) for fixed p ≥ 5 also go beyond the two positive additive theorems. A dimension-independent signed additive-bases theorem at that prime would extend the proof to all such columns. The general label-dependent square-root cutoff for ordinary MCSP is addressed separately in the companion report.

##### Proof notes and reproducibility

The [replay guide](../../../research/replays/graph-cutoffs/README.md) describes the programs and their scope. The [verification transcript](../../../research/replays/graph-cutoffs/verification.md) records the finite checks.

- [The nonlinear-address report](../../../research/replays/graph-cutoffs/nonlinear-addresses.md)
- [Fixed sampling on a cycle](../../../research/replays/graph-cutoffs/nonlinear-phase2/static-sampling-obstruction.md)
- [Adaptive queries on the same family](../../../research/replays/graph-cutoffs/nonlinear-phase2/adaptive-query-barrier.md)
- [Exact sparse prime-field extraction](../../../research/replays/graph-cutoffs/nonlinear-phase2/sparse-prime-exact.md)
- [Physical Fourier characters and a common linear encoder](../../../research/replays/graph-cutoffs/nonlinear-phase2/physical-parities.md)
- [Signed spans for finite groups](../../../research/replays/graph-cutoffs/nonlinear-next/nonbinary-signed-spans.md)
- [Stabilizers and additive exceptions](../../../research/replays/graph-cutoffs/nonlinear-next/aperiodic-stabilizer-followup.md)
- [Structured wide encoders](../../../research/replays/graph-cutoffs/directions/wide-structured.md)

<a id="supplement-15"></a>

### 10.15  What can a cutoff learn from the whole graph?

[Standalone Markdown edition](../../../research/reports/Global-graph-queries-and-polynomial-mask-bounds.md)



#### Contents

- [1. Main results](#supplement-15-section-1)
- [2. The graph writer and the test family](supplements-11.md#supplement-15-section-2)
- [3. Putting the cover boundary at the required order](supplements-11.md#supplement-15-section-3)
- [4. Why short global transcripts have cheap and costly labelings](supplements-11.md#supplement-15-section-4)
- [5. Consequences for exact cutoffs](supplements-11.md#supplement-15-section-5)
- [6. Allowing mistakes on both sides](supplements-11.md#supplement-15-section-6)
- [7. From parity bias to an expected-query bound](supplements-11.md#supplement-15-section-7)
- [8. Improving the cubic and quartic masks](supplements-11.md#supplement-15-section-8)
- [9. The exponent and its numerical consequences](supplements-11.md#supplement-15-section-9)
- [10. Computing every surviving contribution](supplements-11.md#supplement-15-section-10)
- [11. What a local cover selector must remember](supplements-11.md#supplement-15-section-11)
- [12. A constraint on the 14-input benchmark](supplements-11.md#supplement-15-section-12)
- [13. A smaller allowance on triangle-rich cubic cores](supplements-11.md#supplement-15-section-13)
- [14. Two routes to the unrestricted cutoff](supplements-11.md#supplement-15-section-14)

<a id="supplement-15-page-1"></a>
<a id="supplement-15-section-1"></a>

#### 1. Main results

*Research supplement*

The monograph encodes a labeled graph as a Boolean truth table. Its cutoff writer has to choose a gate budget large enough on every YES graph and smaller than the table’s minimum circuit on every NO graph. A query that can combine every adjacency row looks considerably stronger than reading a single row. How many such answers does the writer need?

> On an explicit infinite sequence of graph orders N, every correct cutoff needs Ω(N) adaptive sums of arbitrary row functions modulo a fixed prime. With two-sided error, even the XOR of arbitrary functions of all rows costs Ω(N/log N) queries in the worst case.

The linear result also holds for randomized cutoffs that are always correct on either one of the two sides and have fixed positive success on the other. An exact algebraic description of a suitable comparison bit must involve interactions among Ω(N) rows. These statements place restrictions on the information available to the writer. Reading the complete graph and computing an unrestricted polynomial-time cutoff remains open.

##### A second result answers a quantitative question in Chapter 4

For the translated graph families, the ordinary circuit upper bound for a cubic polynomial mask improves from $N^{41/51+o(1)}$ to $N^{4/5+o(1)}$. The quartic upper bound improves from $N^{77/89+o(1)}$ to $N^{49/57+o(1)}$. Both circuits must handle every valid seed and every field address. Pages [8](supplements-11.md#supplement-15-page-8)–[10](supplements-11.md#supplement-15-page-10) give the general fixed-degree bound.

Pages [11](supplements-11.md#supplement-15-page-11)–[13](supplements-11.md#supplement-15-page-13) treat hidden optimal covers, the 14-input benchmark and a triangle-sensitive one-bit allowance. Page [14](supplements-11.md#supplement-15-page-14) gives two concrete targets for the unrestricted cutoff. The archive contains the full proofs and finite checks. The deterministic polynomial-time many-one reduction from SAT to a single explicit ordinary MCSP instance remains open. [Hirahara and Ilango](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

<a id="supplement-15-page-2"></a>
