[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-12-section-8"></a>

#### 8. Why a slowly growing allowance is enough

*Consequences under ETH*

Let p(b)=max(3,(3b+1)$`2^{b}`$+1,h(b)). On YES both Δ and k=g−τ+1 are at most p(b), and the support is exactly minimum. All discussions of polynomial recovery include the cost of reading the explicit graph and evaluating its public encoder. Those costs have fixed polynomial exponents in the construction.

> For any prescribed nondecreasing function a(N) tending to infinity, ETH precludes a single polynomial-time recovery algorithm guaranteed to return a cover of size at most g+1 when both Δ≤a(N) and k≤a(N). This holds already for connected graphs, public XOR encoders, M≤N, and minimum singleton-positive support on YES.

Suppose the recovered-cover algorithm has exponent C. For each sufficiently large fixed b, all large enough outputs satisfy a(N)≥p(b). The time for the resulting solver on the bounded-occurrence source is at most $2^{O((C+1)m/b)}$ $`\mathrm{poly}_{b}`$(m), with the constant in the exponent independent of b. Finite exceptions can be handled by exhaustive search. Choose the fixed b large enough to put this exponent below the positive sparse-instance ETH exponent. This argument uses the usual positive-infimum formulation of ETH and needs no effective rate of divergence of a.

The same proof excludes a parameterized algorithm f(Δ,k) $N^{C}$ for any computable f and fixed C. For fixed b, bound f by its finite maximum on parameters at most p(b). A public upper bound h(b) on k may be supplied. Choose b after C. The factor depending on b changes neither the limiting exponent in m nor the polynomial cost of verification. A time guarantee only on promised instances suffices by imposing a clock, as on page [2](supplements-08.md#supplement-12-page-2).

Taking b on the order of √m instead recovers the $2^{o((\log  N)^{2})}$ exclusion. Taking b on the order of log m makes degree and surplus polylogarithmic in N and excludes $2^{o(\log  N \log  \log  N)}$. Both follow by substituting in the uniform size bound. Nothing in these choices gives a superpolynomial ETH exclusion at constant graph degree for XOR encoders with minimum support. Page [9](#supplement-12-page-9) gives the algorithm in that regime.

The earlier fixed-parameter upper bound allowed the exponent of the polynomial to depend on the fixed caps. The new lower bound addresses a single exponent that works throughout a growing range. Also, replication separates an additive gate excess measured in vertices, while an εN allowance can absorb those differences.

<a id="supplement-12-page-9"></a>
<a id="supplement-12-section-9"></a>

#### 9. Recovering a minimum cover at bounded degree

*A deterministic subspace search*

Suppose the public evaluator XORs r-bit labels ℓ(v). Restrict the address space to their linear span and absorb an optional public offset into d. The periods H={a: d(x+a)=d(x) for every reachable x} form a subspace. Toggling one input adds its label at every address, so the ignored vertices are exactly J={v:ℓ(v)∈H}. This identity holds for every decoder. It uses no singleton-positivity assumption.

Assume first that J is maximum. Search over subspaces U, starting with zero. Write A(U) for all vertices with label in U. Discard a node if A(U) contains an edge. Otherwise delete A(U) and every neighbor of A(U), leaving a residual graph. If it is empty, retain A(U) as a verified independent set. If it is nonempty choose any remaining w and branch once for each vertex u in its residual closed neighborhood, replacing U by span(U,ℓ(u)).

Along a branch with U⊆H, all vertices of A(U) are in J, and the remaining part of J is maximum in the residual graph. Every closed neighborhood there meets it. One of the branches therefore preserves U⊆H and increases the dimension. Within r choices a leaf along this path equals J. Taking the largest verified output finds a maximum independent set. There are at most $(\Delta +1)^{r}$ leaves and polynomial work per node, with the empty and edgeless cases handled directly.

##### A support above the minimum

Put s=|S|−τ. Extend J to a maximal independent set J′, adding at most s vertices. Alongside U keep a list Z of at most s individual exceptions. Use A(U)∪Z in the same deletion and independent-set tests. At a residual closed-neighborhood choice, either expand U by its chosen label or add the vertex to Z. On a true branch the first choice handles J and the second handles J′∖J. Some choice is possible by maximality of J′. Each move increases rank or consumes an exception. The depth is at most r+s, the branching at most 2(Δ+1), and the best complement has size at most |S|.

This deterministic search is polynomial when Δ is bounded, r=O(log N) and the supplied support deficit s=O(log N). It needs no bound on gate surplus for a minimum support. A nonlinear renaming of the XOR addresses is allowed if the public evaluator's equality relation is a congruence under XOR. Its fibers are cosets of the zero fiber. Recover generator coordinates incrementally by evaluating all subset sums of a current quotient basis. Each new singleton either matches one of these sums or extends the basis. At most M sums are needed at a time.

At s=0, the exponent r log(Δ+1) also explains the graded lower bound on page [8](supplements-08.md#supplement-12-page-8). On the grouped construction r=O(m/b+b) and log(Δ+1)=O(b). Choosing b between log m and √m makes their product O(m) while the construction costs $2^{o(m)}$. Hence a uniform $2^{o(r \log (\Delta +1))}$ algorithm times poly(N) for all these minimum-support inputs would violate ETH. This refines the unrestricted-degree comparison.

<a id="supplement-12-page-10"></a>
<a id="supplement-12-section-10"></a>

#### 10. Allowing εN extra vertices

*A one-sided predictor for arbitrary encoders*

Fix any graph and evaluator, and 0<ε≤1. In the notation on page [2](supplements-08.md#supplement-12-page-2) let T be a set of trial ignored vertices. Predict zero on T. For v outside T predict one precisely when the address sets E($2^{T}$) and {E(X∪{v}):X⊆T} are disjoint. If T⊆J, every genuine positive singleton receives one. The first address set decodes to zero, while the second decodes to one for a positive vertex.

Let $`d_{J}`$ be the largest number of ignored coordinates on whose complete zero-anchored subcube E is injective. It is at most D=floor($`\log_{2}`$M). For any finite B⊆J, at most $`d_{J}`$ vertices v in B receive the false prediction one when tested against B∖{v}. Indeed the two v-faces then have disjoint address images on that cube. Its address determines every such coordinate simultaneously. Restricting to just those coordinates proves injectivity.

Draw m+1 independent examples from any distribution on J. Conditional on the unordered multiset, a repeated held-out example is automatically predicted zero. On the distinct values, the simultaneous-recoverability bound applies. Thus a predictor trained on the first m has expected error mass at most $`d_{J}`$/(m+1) on that distribution.

##### Turning a good prediction into a cover

Suppose Q contains every positive singleton P and includes at most εN ignored vertices. Add both ends of every edge that Q misses. Every neighbor of J belongs to P, so none of the added vertices is ignored. The resulting cover has size at most |S|+εN, for all degrees and even when some essential vertices have zero singleton. The verification is public.

A randomized algorithm draws m=O((1+D)/ε) vertices uniformly without replacement and tries every subset of the sample as T. One trial consists exactly of the genuinely ignored sampled vertices. Conditional on k such vertices, their set is uniform in J. The expected number of false positives on J is at most |J|$`d_{J}`$/(k+1), by the same leave-one-out argument for distinct draws. The elementary hypergeometric identity gives E[1/(k+1)]≤(N+1)/((m+1)(|J|+1)). Markov's inequality gives success probability at least 2/3 for a sufficiently large constant in m. If m≥N enumerate subsets of V directly. Trying all guesses costs $2^{O(m)}$ poly(N), polynomial for any polynomial range and fixed ε. Always return the smallest verified cover seen.

<a id="supplement-12-page-11"></a>
<a id="supplement-12-section-11"></a>

#### 11. Making the nonlinear prediction deterministic

*Pooling by singleton address*

Let K be the number of singleton addresses. Partition the vertices by this address, ordering each class publicly. Take t=ceil(4/ε) common sample indices from 0,…,N−1. In a class of size a an index i selects position i modulo a. The common index tuple gives at most tK representatives in all classes combined.

For random independent indices, each specified member of a class has probability at least 1/(2a) on each draw. In a class with j ignored vertices the expected ignored mass lost if all are missed is at most j$`(1-j/(2a))^{t}`$≤2a/(t+1). Summing over classes gives at most εN/2. Thus one of $N^{t}$ public choices misses this little mass. Independence of different classes was unnecessary.

Fix such a pool for the existence argument. For each class hit on an ignored member, choose one such representative and give it weight j, the total ignored mass of its class. Apply the one-sided bound to these representatives with their normalized weights. Some T of at most ceil(2D/ε) of them mispredicts representatives of total weight at most εN/2. A zero total weight is handled by T empty. The algorithm tries all pool subsets of this size or smaller, without access to the true weights or labels.

Mark a class positive if every representative in it is predicted positive. Every member of a true positive class is a genuine positive singleton and passes on the intended trial. The marked ignored vertices in missed classes cost at most εN/2. In every other marked class the chosen ignored representative was mispredicted and its weight pays for the class. The cover repair on page [10](#supplement-12-page-10) gives the result.

> The deterministic time bound is $`\mathrm{poly}_{\varepsilon}(N)`$ times $`2^{O_{\varepsilon}((1+\log M)(1+\log K))}`$, plus the cost of the public evaluation calls within that bound. It is polynomial when $M\le 2^{O(\sqrt{\log N})}$, or when K is fixed and M is polynomial.

If a bound d on $`d_{J}`$ is supplied, replace D by d. In particular, for constant d one may simply enumerate training sets in V of size at most ceil(d/ε). This also covers encoders with all singleton addresses distinct but a collision on every two-coordinate subcube. Their outputs on larger inputs can be arbitrary. The archive supplies finite controls for mixed singleton classes containing both ignored and essential vertices.

<a id="supplement-12-page-12"></a>
<a id="supplement-12-section-12"></a>

#### 12. What extra algebra makes computable

*Deterministic approximation*

For an XOR evaluator on r bits, J is the preimage of the period subspace H on page [9](#supplement-12-page-9). Pick t=ceil($`\log_{2}`$(1/ε)) linear forms independently and uniformly in its annihilator. Their common kernel U contains H. Any label outside H survives all forms with probability $2^{-t}$. Some U therefore includes at most εN unwanted vertices in A(U)∖J. Enumerate tuples of all public linear forms, including the zero form. The tuple just proved to exist is among them.

Inside A(U), the surplus vertices A(U)∖J cover every internal edge. The endpoints of a maximal matching give a verified internal cover at most twice as large as that surplus. Add those endpoints to V∖A(U). The final cover has size at most |S|+|A(U)∖J|. Return the best one. This gives deterministic time $2^{rt}$ poly(N,r), arbitrary degree, arbitrary support deficit and no gate restriction. The error allowance can use |S|$`2^{-t}`$ in place of N2<sup>−t</sup>.

##### Commutative accumulators

An archive companion treats E(X)=$`a_{0} \Pi_{v\in X} a_{v}`$ in an explicit finite commutative monoid of size M. Multiplying by some ignored coordinates can take the address to a principal ideal in which all remaining ignored generators act by permutations. Let h be the smallest number of ignored factors needed to reach such an address. The proof enumerates addresses and characters of the resulting finite abelian translation groups.

For any integer t≥1 the resulting tests mark on average at most h+4t ln M ignored vertices and miss at most $`(2/3)^{t}`$|P| positive vertices under an existential distribution over tuples. Page [16](#supplement-12-page-16) gives a deterministic repair charging once per error at every degree. Enumerating all tuples takes $M^{t+O(1)}$ poly(N,t). Thus polynomial range and h=o(N) suffice for every fixed εN allowance. This applies to commutative unions of groups, where h≤$`\log_{2}`$M, and polynomial-size products of finite cyclic monoids, including large saturating counters. Lifting sufficiently large preperiods to ordinary integer sums in larger groups preserves polynomial range and leaves only o(N) stabilization cost.

The general nonlinear argument on pages [10](#supplement-12-page-10)–[11](#supplement-12-page-11) needs only an evaluator. A multiplication table or a translation law is additional public information. The archive also shows that a polynomial-size fixed family of training samples cannot be justified solely by a bound on mistakes per held-out set. Its adversary is an abstract error table. Realizing such an adversary by a public encoder is a separate question.

<a id="supplement-12-page-13"></a>
<a id="supplement-12-section-13"></a>

#### 13. An NP-complete measurement problem

*Ordinary gate counts*

Given binary vectors a,b, prescribe a scalar $`a^{T}`$Xb=c over $`F_{2}`$. A rank-one solution has X=$`uv^{T}`$. The decision problem is NP-complete even when every factor has exactly two nonzero entries, just one distinct measurement is positive, and a fitting rank-two matrix on a fixed 2-by-2 block is supplied. On the same measurement inputs the minimum unrestricted scalar circuit has exactly three gates. This is a separate conclusion about a proposed route from partial records to ordinary MCSP.

##### Encoding a Boolean circuit

Use two anchor coordinates 0 and 1 on each side. The one positive measurement is the product of the two anchor parities, forcing each to one. For wire x add one coordinate on each side. Read x as its parity with anchor 0, and its complement as its parity with anchor 1. Zero products of each left value with the opposite right value enforce agreement across the two copies.

For an AND gate z=xy impose the three zero products z(1+x), z(1+y), and (x+z)(y+z), using the left copy for the first factor and the right for the second. The first two decide the case z=1. If z=0 the third forbids x=y=1. For a NOT gate z=1+x impose xz=0 and (1+x)(1+z)=0. Force the circuit output to one with a zero product between its complement and the opposite anchor. All factors have two coordinates, including a parity of two wires since the common anchor cancels. This reduction is linear in the source circuit. Guessing the two vectors verifies membership in NP.

Sharpness of the factor restriction is elementary. If all factors on one side have support at most one, positive rows force their named bits on that side to one. Set every other bit there to zero and solve linear equations on the other side. These free choices can only remove zero-product obligations. The two-coordinate case already supports the entire reduction.

##### What the supplied matrix will show

The promise of a rank-two matrix forces the minimum rank to be exactly one on YES or two on NO. It also supplies a small scalar circuit on every linear mixture that is still an evaluation against a rank-one measurement tensor. Page [14](#supplement-12-page-14) gives the witnesses and the unrestricted three-gate lower bound.

<a id="supplement-12-page-14"></a>
<a id="supplement-12-section-14"></a>

#### 14. A cheap scalar circuit survives on NO

*A barrier to totalizing the measurements*

Write the positive left pair as {s,r} and the positive right pair as {t,k}. Add clones s′,t′. In each zero measurement with both s in the left pair and t in the right, replace these endpoints by their clones. Add zero guards {s,s′}×{t,k} and {s,r}×{t,t′}. The positive anchors have parity one, so rank-one solutions force the clones equal to their originals. The modified system has exactly the same feasibility answer.

Supply a matrix supported on rows s,s′ and columns t,t′ with rows (1,1) and (1,0). Its determinant is one. The positive row sees its first entry. A modified zero row sees its zero corner, and the guards cancel two ones. All other original zero rows avoid the support. Add fresh $`f_{L}`$, $`f_{R}`$ and the two zero guards {r,$`f_{L}`$}×{t,k} and {s,r}×{k,$`f_{R}`$}. These preserve rank feasibility by copying the opposite anchor endpoint and they fit the same supplied matrix.

On vector input (a,b), the AND of $`a_{s}`$,$`a_{r}`$,$`b_{t}`$,$`b_{k}`$ is an exact scalar completion of every listed example, costing three gates. To see optimality compare the positive row with the four guards. Each differs from it on a pair of coordinates disjoint from all the other three pairs. Every scalar completion needs at least one essential input in each pair, hence at least three gates. This proof applies to unrestricted binary gates on the whole input cube.

The full bilinear evaluation of the supplied matrix costs four gates. For example compute $`b_{t}`$ XOR $`b_{t′}`$, multiply it by $`a_{s}`$, multiply $`b_{t}`$ by $`a_{s′}`$, and XOR the products. A three-gate circuit on the four essential inputs would be read-once. Its quadratic monomial graph would be a union of disjoint complete bipartite components, whereas the three edges here form a single incomplete component. The archive proves this read-once criterion for every binary matrix.

When the input gives the four endpoint indices in binary, the total table takes polynomial space in the measurement dimensions. With equal dimensions on two source instances the supplied-matrix table is identical, whatever their SAT answers. At address width n with at least two bits per field its unrestricted size is n+2 or n+3, with the same additive choice at all such widths. The archive includes the gate-elimination proof and its finite base calculation.

<a id="supplement-12-page-15"></a>
<a id="supplement-12-section-15"></a>

#### 15. Which question remains for ordinary MCSP?

*Interpretation and reproducibility*

The two SAT-to-graph maps separate opposite cases at an explicit public cutoff. In both maps the positive examples constrain a function on a much wider cube, and YES has a succinct description by a hidden quotient. If one merely prints the small quotient predicate for a guessed solution, constructing it requires the solution. If instead one prints the public encoder, its mere existence carries no SAT answer. A reduction to ordinary MCSP still has to write a single polynomial-length total table and prove a gate bound for its entire YES table and an unrestricted lower bound above the same threshold on NO.

The rank-one construction shows a second way the gap can disappear. A complete vector of public measurement labels suffices to test NP-complete rank-one feasibility. A scalar fitting those labels already achieves the same optimum in both cases. Even summing measurements with a common factor preserves evaluation by the supplied rank-two block. Any use of more general mixtures must account for the cost of computing their coefficients or their endpoint map.

Recent polynomial-time conditional reductions for implicit MCSP use a sampler representation and cryptographic and proof-complexity assumptions. Ilango's reduction for a random oracle provides another distinct setting. None supplies the deterministic single-table reduction asked for in the monograph. [Goldberg, Juvekar and Kabanets](https://eccc.weizmann.ac.il/report/2026/091/) · [Ilango](https://eccc.weizmann.ac.il/report/2023/165/)

##### Replaying the finite checks

The companion archive contains the proof in editable form and Python checks that run without external packages. It compares anchored arbitrary transversals against satisfying assignments, solves small grouped conflict graphs independently of the syndrome test, checks the copy-and-path gate thresholds, and tests bounded-degree search and nonlinear predictions. The rank-one checks separately cover YES and NO source circuits, scalar guards and the endpoint-index calculation. The proofs supply the asymptotic claims and the use of ETH.

The remaining deterministic recovery question concerns general polynomial-range nonlinear encoders with fixed graph degree and no bound on hidden circuit surplus. Even the value of the best additive coefficient on unrestricted cubic cores remains open. Under the singleton-positive promise, exact unrestricted-degree recovery has the quasipolynomial ETH boundary proved here. The unrestricted-deficit algorithm on pages [17](#supplement-12-page-17)–[19](#supplement-12-page-19) further shows that every XOR writer on a bounded-degree graph yields a cover with zero loss relative to its support.

<a id="supplement-12-page-16"></a>
<a id="supplement-12-section-16"></a>

#### 16. Using local neighborhoods with imperfect labels

*Additional recovery bounds*

##### Charging a mistaken vertex once

Let R be a trial set of predicted negatives, put $`J_{0}`$=R∩J and work in G[R]. Every neighbor of $`J_{0}`$ lies among R∩P. Maximize |A|−|N(A)| over all A⊆R, using open neighborhoods including any members of A with a neighbor in A. The optimum is at least |$`J_{0}`$|−|R∩P|. It can be found in polynomial time. Use the bipartite double of the graph, and take A to be the left vertices outside a minimum vertex cover. Their right neighbors all lie in the cover. Conversely, any A gives a bipartite cover using its left complement and all its right neighbors. Minimum bipartite vertex cover follows from maximum matching.

The set A∖N(A) is independent and has size at least |A|−|N(A)|. Its complement in V is a cover of size at most |S|+|J∖R|+|P∩R|. The ignored vertices lost and positive vertices missed each cost one, even with unrestricted degrees or arbitrarily many essential vertices having negative singleton.

##### Exact randomized recovery for every hidden XOR support

At a trial subspace U from page [9](#supplement-12-page-9), retain the independent set A(U) together with a greedy maximal independent set in the residual R, provided A(U) has passed its edge check. If U⊆H and this candidate is too small, the missed part of J has more than |R|/(Δ+1) vertices, since the greedy set has at least that many. No member of J outside A(U) was deleted as its neighbor. Choosing a uniform residual vertex therefore extends the true span with conditional probability at least 1/(Δ+1). After at most r rank increases, a correct path has already found a candidate of size at least |J|. A trial succeeds with probability at least $(\Delta +1)^{-r}$. Repeating O($(\Delta +1)^{r}$) times gives a verified cover of size at most |S| with probability at least 2/3. This needs no upper bound on the deficit |S|−τ.

##### Exact deterministic recovery with equal-size faces

For the predictor on page [10](#supplement-12-page-10), call an append of w∈J strict when the two address sets are disjoint. If the second set always has at least γ times the size of the first, there are at most L=floor($`\log_{1+\gamma}`$M) successive strict appends. At a trial T also keep a set B committed to S. For a pivot v outside B whose whole closed neighborhood is predicted positive, branch on appending one of its neighbors or itself, or on putting its whole closed neighborhood into B. On a true branch append an ignored neighbor if present. Otherwise the pivot can be added to J independently of every earlier committed pivot. At most s=|S|−τ commitments occur. Stop at depth L+s, testing completed nodes there as well. With no pivot left, every ignored vertex is predicted negative. Indeed if one were predicted positive, all its neighbors would also be positive, supplying a pivot. Repair the predicted positives together with B as on page [10](#supplement-12-page-10). Time is $`(\Delta +2)^{L+s} 2^{O(L)}`$poly(N). A sum in any finite abelian group has equally large faces by translation, giving γ=1. The archive treats further nonlinear cases and an example in which a strict-append chain has linear length.

<a id="supplement-12-page-17"></a>
<a id="supplement-12-section-17"></a>

#### 17. Exact recovery at every support size

*The bounded-degree XOR theorem*

Given an undirected graph of maximum degree Δ and one public binary vector ℓ(v) per vertex, suppose the vertices with labels in an unknown subspace H form an independent set J. Write r for the rank of all labels. A deterministic algorithm outputs an independent set of size at least |J| in $2^{O((\Delta +1)^{3}r)}$ poly(N,r) time. The subspace, its dimension and the target size are hidden. Every XOR decoder fitting the graph gives such an H by the period argument on page [9](#supplement-12-page-9).

> Thus a bounded-degree graph with a polynomial-range XOR encoder admits a deterministic cover of size at most |S| at arbitrary gate surplus and arbitrary distance from the optimum. This applies in particular to every cubic graph. The allowance relative to |S| is exactly zero.

Maintain U, a candidate subspace in the reachable label span. Compute A(U), discard the node if it contains an edge, and otherwise form R by deleting A(U) and its neighbors. Extend A(U) by any greedy maximal independent set in R and record the resulting public candidate. If R is empty, finish the node. Return the largest candidate over the search. The rest of the algorithm generates extensions of U using only R and the labels.

On a true branch U⊆H, no member of J outside A(U) was deleted as a neighbor. If the recorded candidate is smaller than |J|, the fraction of R in J exceeds p=1/(Δ+1). Indeed every maximal independent set in R has size at least |R|/(Δ+1) by domination. Reduce the residual labels modulo U. All are nonzero and the hidden subspace H/U contains at least a p fraction of them, counting multiplicities.

The task at this node is therefore to hit each subspace of mass at least p with a nonzero subspace inside it. One could try each individual residual label. That costs too much when many successful steps add just one dimension. Pages [18](#supplement-12-page-18)–[19](#supplement-12-page-19) build alternatives whose number is charged to how many dimensions each adds. This also works when different vertices have the same label.

On a true branch either the current verified candidate already meets the target, or at least one generated extension stays within H and increases rank. There are at most r increases. The search can retain its best verified independent set without being able to recognize the correct branch.

##### The gate allowance on cubic cores

An XOR writer yielding g gates now gives a public cover C of size at most g+1, so the OR of C gives a one-bit writer within the same cap. Conversely, from any public cover C properly color G[C] with at most Δ+1 colors. Give each color its own independent binary unit label and give vertices outside C zero. Compute one parity per nonempty color and OR the parities. Each edge has a nonzero syndrome. This uses exactly |C|−1 gates. A fitting one-bit writer gives such a cover at its cap by trying the possible decoder bits, collecting positive singletons and repairing uncovered edges. If the writer takes a trial budget, try all graph budgets and keep the smallest verified cover. Thus bounded-degree XOR writers with arbitrary decoders and one-bit writers achieve the same gate allowances on the incidence problem, including the infimum coefficient on the double subdivisions of cubic cores. Its numerical value is still open.

<a id="supplement-12-page-18"></a>
<a id="supplement-12-section-18"></a>

#### 18. Separating the labels by basis size

*Building the candidate subspaces*

Take the multiset of nonzero residual vectors in the quotient. Repeatedly choose a basis from the multiset for the span of what remains, remove those occurrences and continue. The spans are nested. Their dimensions never increase. All bases of the same size d therefore span the very same space $`F_{d}`$. Pool these bases together, giving a distribution $`\mu_{d}`$ uniform on occurrences. There is at most one such pool per integer d from 1 to r.

Each size-d basis contributes at most dim(W∩$`F_{d}`$) members to any subspace W. Consequently $`\mu_{d}`$(W)≤dim(W∩$`F_{d}`$)/d. If H/U contains mass at least p of the complete residual multiset, averaging gives one d with $`\mu_{d}`$(H/U)≥p. Both facts are exact, regardless of which available bases were chosen.

##### A short deterministic sample for every subspace of one pool

For δ=p/4 take $`t_{d}`$=ceil(2(d+2)/δ²) independent draws from $`\mu_{d}`$. Hoeffding's inequality applied to the fraction of negative signs of each of the $2^{d}$ binary characters shows that the expected number of characters whose sign mean errs by more than δ is less than one. Indeed the failure probability per character is at most 2 exp(−$`t_{d}`$δ²/2). The sample can be constructed deterministically. After each proposed draw compute the remaining binomial tail for each character, using its exact rational negative frequency in the pool. Choose a draw for which the sum of the conditional failure probabilities does not increase. At the end this integer is zero. The denominators use O($`t_{d}`$ log N) bits.

For every subspace W of $`F_{d}`$, its indicator at x is the mean of the characters in its annihilator evaluated at x. Thus the sample approximates $`\mu_{d}`$(W) within δ simultaneously for all W, without listing subspaces. Use the same sample for every hidden choice.

Enumerate spans of sample subsets whose rank is at least pd/2. For the promised pool, let W be the span of precisely the sampled vectors in H/U. Its empirical mass equals that of H/U in this pool because W is contained in H/U and includes every such sample occurrence. Its true mass is therefore at least p−2δ=p/2. The pool bound implies dim W≥pd/2. Hence W is one of the generated candidates. Lift its basis to the ambient space and adjoin it to U.

<a id="supplement-12-page-19"></a>
<a id="supplement-12-section-19"></a>

#### 19. Counting the search tree

*Complexity and a wider group version*

For d≥1 and 0<p≤1, $`t_{d}`$≤97d/p². There are at most $2^{97d/p^{2}}$ subsets to inspect in that pool. Give every child of rank gain j weight $B^{-j}$, where B=$`2^{200/p^{3}}`$. The sum of these weights is at most $`\sum_{d\ge 1} 2^{97d/p^{2}} B^{-pd/2}`$≤$`\sum_{d\ge 1} 2^{-3d}`$&lt;1/2. Omitting duplicate spans can only reduce the cost. There is a single pool at each d. This last fact prevents a factor for the number of bases from reappearing at every level.

With remaining rank R′, the local preparation and inspection of all subsets take $2^{O(R′/p^{2})}$ poly(N,r,1/p) time. This includes subsets below the threshold whose spans are discarded. Increase the constant in B if needed to absorb these local costs. The weight inequality and induction on R′ give total time $B^{r}$ poly(N,r,1/p). Here 1/p≤N for a simple graph, and the subspace preprocessing also fits within this bound. This proves the theorem on page [17](#supplement-12-page-17).

##### When the ignored labels form a subgroup of a finite abelian group

The same method works in an explicit finite abelian group G, assuming the hidden independent set is exactly the preimage of some subgroup H. Use quotient G/U. For each nonidentity residual label x choose one prime ℓ dividing its order and map it to (ord(x)/ℓ)x, a nonzero vector in the ℓ-torsion space. Whenever x belongs to H/U its image also belongs to H/U. Some prime group of labels therefore has hidden image mass at least p.

Within each prime group peel bases over $`F_{\ell}`$ as on page [18](#supplement-12-page-18). A pool of dimension d has only $\ell^{d}$ linear forms. Approximate all probabilities that these forms vanish to within δ/2 using O((d log ℓ)/δ²) draws and exact binomial conditional expectations. For a uniform form in the annihilator of W, its probability of vanishing at x is one on W and 1/ℓ outside W. The affine rescaling to $`1_{W}`$ has slope ℓ/(ℓ−1)≤2. The candidate subgroup grows the order of U by at least $\ell^{pd/2}$. With a sufficiently large constant, the weighted cost sum is bounded by $`\sum_{\ell \ge 2,d\ge 1} \ell^{-3d}`$&lt;1/2. The same induction gives |G|<sup>O((Δ+1)³)</sup> poly(N) time. Group operations, subgroups, quotient tables, element orders and elementary-space bases may all be computed in polynomial time in |G|.

For a Boolean subset-sum encoder, the subgroup-preimage hypothesis holds if the group is reachable even after deleting any one input: an ignored bit then preserves the decoder under translation at every address. For general odd-order Boolean sums, an ignored bit can lack that global period. Page [16](#supplement-12-page-16) still gives exact recovery for a minimum support in this case, since opposite faces are translates.

<a id="supplement-12-page-20"></a>
<a id="supplement-12-section-20"></a>

#### 20. Ternary sums and nonlinear address maps

*Further exact consequences*

The bounded-degree exact result applies to all Boolean subset-sum encoders into $`F_{3}^{r}`$, without a reachability condition. For the ignored inputs J let Σ(J) denote their subset sums. Every coefficient in the ternary field is 0, 1 or −1, so Σ(J)−Σ(J) equals the entire subspace H generated by their labels. Every sum in H is a difference between two choices of ignored bits.

Suppose the label of an active vertex v belongs to H. Take any input context B of other active vertices and choose X,Y⊆J with g(X)−g(Y)=g(v). Then B∪X and B∪{v}∪Y have equal addresses. Removing the ignored input bits from both gives F(B)=F(B∪{v}). This holds at every active context and hence on the entire Boolean cube, contradicting essentiality. Thus J is exactly the preimage of H, as required on page [19](#supplement-12-page-19).

The same argument applies to an arbitrary finite abelian group if the signed subset sums of J fill its generated subgroup. A sufficient public test is that each nonzero label g occurs at least floor(ord(g)/2) times, counting labels g and −g together. Equal labels have the same essential status by swapping bits. For opposite labels the substitution (x,y)↦(1−y,1−x) preserves the sum and likewise exchanges their essential status. The available signed coefficients then represent every residue modulo the order of g. For a general Boolean sum this can fail. In Z/4 with weights 1 and 2 and decoder zero on 0,1 and one on 2,3, weight 1 is ignored while weight 2 is essential.

##### Vertices carrying subspaces

The basis argument also allows each vertex to carry a public subspace $`L_{v}`$ of a binary or prime-field vector space. Suppose J={v:$`L_{v}`$⊆H} is independent. At a trial U take A(U)={v:$`L_{v}`$⊆U}, and choose any nonzero representative in the quotient image of $`L_{v}`$ for each residual v. Every residual member of J supplies an element of H/U. The mass and rank argument applies with precisely the same bound. The actual choice of representative is public.

For example, let E(z,x)=z+h(x), where z supplies all binary mask bits and h can be nonlinear. A toggle of an x-coordinate adds one of its possible differences h(x)+h(x toggled). By varying z the toggle tests every address at each such difference. That coordinate is ignored precisely when the subspace spanned by all its differences lies in the period subspace of the decoder. For any h whose derivative spans can be computed in polynomial time, these are public labels. The archive verifies a masked nonlinear example. Over arbitrary nonlinear polynomial-range evaluators the general fixed-degree deterministic question persists.

##### Every fixed group exponent

For bounded degree and polynomial address range the archive also proves additive loss O(log N log log N) in every finite abelian group of bounded exponent, without a multiplicity condition. Take the translation stabilizer of Σ(J)−Σ(J). Its physical labels are all ignored. A matroid packing argument and the additive-basis theorem bound the number of ignored labels outside that subgroup. The deterministic search on page [19](#supplement-12-page-19) then finds an independent set at least as large as its preimage. [Lev, Muzychuk and Pinchasi](https://arxiv.org/abs/0812.2613)

##### Proof notes and reproducibility

The [replay guide](../../../research/replays/cover-recovery/README.md) describes the programs and their scope. The [verification transcript](../../../research/replays/cover-recovery/verification.md) records the finite checks.

- [Cover recovery and its ETH lower bound](../../../research/replays/cover-recovery/cover-recovery.md)
- [Closed-neighborhood recovery](../../../research/replays/cover-recovery/neighborhood-next/neighborhood.md)
- [The bounded-degree XOR search at every support size](../../../research/replays/cover-recovery/inverse/bounded-degree-next.md)
- [Basis packing and character sampling](../../../research/replays/cover-recovery/neighborhood-next/all-slack-audit.md)
- [Pooling nonlinear encoder examples](../../../research/replays/cover-recovery/nonlinear-next/arbitrary-encoder-pooling.md)
- [Commutative addresses and graph repair](../../../research/replays/cover-recovery/nonlinear-next/commutative-encoders.md)
- [The limitation of small fixed samples](../../../research/replays/cover-recovery/nonlinear-next/sparse-sampling-barrier.md)
- [Finite abelian groups and signed spans](../../../research/replays/cover-recovery/nonlinear-next/nonbinary-signed-spans.md)
- [The aperiodic stabilizer and exception bound](../../../research/replays/cover-recovery/nonlinear-next/aperiodic-stabilizer-followup.md)
- [Rank-one measurements and their scalar collapse](../../../research/replays/cover-recovery/bilinear-next/rank-one-and-scalar.md)
- [Ordinary gates for the index table](../../../research/replays/cover-recovery/bilinear-next/index-table-proof.md)
- [Bilinear gate bounds](../../../research/replays/cover-recovery/bilinear-next/bilinear-gate-bounds.md)

<a id="supplement-13"></a>

### 10.13  How much of a graph must an exact MCSP cutoff read?

[Standalone Markdown edition](../../../research/reports/Graph-access-lower-bounds-for-one-MCSP-table.md)



#### Contents

- [1. Main results](#supplement-13-section-1)
- [2. The table and the cutoff](#supplement-13-section-2)
- [3. A switch at the square-root boundary](#supplement-13-section-3)
- [4. A cheap labeling of the NO graph](#supplement-13-section-4)
- [5. Indistinguishable labels](#supplement-13-section-5)
- [6. Error on both sides](#supplement-13-section-6)
- [7. Evaluating a sparsely changed polynomial](#supplement-13-section-7)
- [8. Sharing partial row sums](supplements-10.md#supplement-13-section-8)
- [9. The costly YES also needs linear access](supplements-10.md#supplement-13-section-9)
- [10. An endpoint table with an exact optimum](supplements-10.md#supplement-13-section-10)
- [11. Why ten gates are impossible](supplements-10.md#supplement-13-section-11)
- [12. Generating hard negative instances](supplements-10.md#supplement-13-section-12)

<a id="supplement-13-page-1"></a>
<a id="supplement-13-section-1"></a>

#### 1. Main results

*Research finding*

The monograph encodes the labeled adjacency list of a graph into one Boolean truth table. It asks whether an algorithm can write a cutoff s for which that table has a circuit of size at most s precisely on the YES graphs. We keep its table, its square-root cover budget and its ordinary two-input circuit basis.

> At infinitely many explicit orders N, any correct deterministic cutoff reads at least N/8 − 6⌊√N⌋ distinct adjacency rows on a designated NO input. The bound allows unlimited computation between reads. An algorithm that inspects every row could still run in polynomial time.

##### Which information carries the lower bound?

Start from an odd prism whose table has a small circuit in a regular labeling. One local change puts the graph exactly on the YES boundary. If few rows have been queried, enough labels remain free that some consistent YES table requires linearly many gates. The two inputs demand different cutoffs despite having the same transcript.

The estimate also has a converse use. If two encodings differ in o(N) adjacency rows, their minimum ordinary circuit sizes differ by o(N). Combining this with the prism construction gives a linear lower bound on an expensive YES for randomized cutoffs that are perfectly sound. For algorithms with error on both sides we obtain a near-linear lower bound.

##### A second exact size calculation

The endpoint-index table from the preceding rank-one feasibility study has exactly 2$`r_{L}`$ + 2$`r_{R}`$ + 3 gates for every pair of endpoint widths at least two. At the smallest widths the optimum is eleven. A constructive upper bound and two exhaustive searches close the one-gate interval. Identical endpoint tables arise on both feasibility sides, so this computation calibrates the encoding without separating them.

<a id="supplement-13-page-2"></a>
<a id="supplement-13-section-2"></a>

#### 2. The table and the cutoff

*Graph model*

Let H have N vertices labeled 0 through N−1. H is obtained from a connected simple cubic graph by replacing each edge with a path of length three. Let τ(H) be the minimum size of a vertex cover. A graph is YES when τ(H) ≤ N/2 + ⌊√N⌋, and NO otherwise.

Use the first power Q = $2^{r}$ at least 6N, and the writer’s public polynomial basis of K = GF(Q). For each label u, put the codes of its neighbors, sorted by label, into coefficient slots 3u, 3u+1 and 3u+2. A code is the neighbor’s integer label plus one written as a field word. Unused slots are zero. These D = 3N words define $`P_{H}`$(X) of degree less than D. The table entry for two r-bit strings x,z is the binary inner product of z with the field coordinates of $`P_{H}`$(x).

The table determines the entire labeled graph. Coordinate masks recover each evaluation, and polynomial interpolation recovers all coefficients since D < Q. We write C(T) for the minimum number of arbitrary Boolean gates of fan-in two computing the full table, with unrestricted fanout. Free input or output negations can be absorbed into the full basis for these nontrivial outputs.

> A correct cutoff gives s ≥ C($`T_{H}`$) on YES inputs and s < C($`T_{H}`$) on NO inputs. To contradict correctness it suffices to preserve the transcript of a cheap NO on an expensive YES.

The algorithm knows N. One probe to a vertex label returns its full sorted adjacency row, including its degree. Later probes may depend on every previous answer. Randomized guarantees are per input, with probability over the algorithm’s coins. Graph-dependent advice or preprocessing supplied without charge would change the access model.

<a id="supplement-13-page-3"></a>
<a id="supplement-13-section-3"></a>

#### 3. A switch at the square-root boundary

*Graph construction*

Take an odd t ≥ 3. The cubic prism consists of two t-cycles of rails joined by one rung in each column. Its independence number α is t−1. Taking a vertex at every rung would force alternation around an odd cycle. Skipping one rung permits alternation everywhere else. Cross the two rail edges at any one seam and the ladder becomes bipartite, with α = t by its rung matching. More generally, exchanging the two side names successively along the strip reduces any even number of switches to the straight prism. The initial side names can be kept fixed at rung zero.

In place of rung zero insert b copies in series of the monograph’s 12-vertex positive block. The block has adjacent ports, each joined to the subdivision vertex of a copy of $`K_{4}`$ with one edge subdivided. In each five-vertex cap the independent optimum is two even if that subdivision vertex is forbidden. The whole block therefore contributes five when at most one port is forbidden, and four when both are forbidden.

Replacing an edge by the block increases α by exactly five. An independent set of the original graph extends by five. If both old endpoints are used in the expanded graph, at most four block vertices are used and dropping one endpoint gives a legal original set. Each copy thus adds one to n/2−α for the cubic core of order n.

After double subdivision, N = 4n and τ(H)−N/2 = n/2−α. Indeed, if S is the chosen set of old vertices, the new internal vertices contribute at most one per old edge except for edges internal to S. Removing one endpoint per internal edge gives an independent old set of size at least |S|−e(S). An optimal old independent set attains equality in the total bound.

> For sufficiently large integers b, take the least odd t with 8t+48b ≥ b². Then N = 8t+48b lies in [b²,b²+16), so ⌊√N⌋ = b. The straight graph has excess b+1. Each one-switch graph has excess b.

##### Straight and switched seams

Each of the two rows has one hollow subdivision vertex on the left and one on the right. Only the matching between these hollow vertices changes.

| Left hollow vertex | Right neighbor with straight seam | Right neighbor with switched seam |
| --- | --- | --- |
| Upper | Upper | Lower |
| Lower | Lower | Upper |

The four subdivision vertices keep their old outer endpoints. The vertical edges at the two ends of the drawing also persist.

<a id="supplement-13-page-4"></a>
<a id="supplement-13-section-4"></a>

#### 4. A cheap labeling of the NO graph

*Circuit upper bound*

Attach each subdivision vertex to the same old endpoint before and after a seam switch. The switch replaces just the two edges connecting middle vertices, so precisely four vertex rows change. Each of the t seams uses a disjoint set of four rows.

For the straight prism, number the ordinary columns consecutively in width-eight blocks. A block contains two old vertices and two subdivision vertices for each of the rung and the two outgoing rails. Number the padding copies consecutively in width-48 blocks. Each copy has twelve old vertices, seventeen internal edges and an outgoing connector to subdivide. At rung zero the connector to the padding uses the positions allocated to that rung. A fixed number of boundary blocks handles joins and wraparound.

Within a run of width w, each neighbor slot at position i has exponent 3wi+c and neighbor code zero or wi+c′. The constants absorb the run origin. Away from the end blocks the order of neighbors stays fixed. For coordinate bit a, the value of bit a of wi+c′ repeats with period $`2^{a+1}`$/gcd(w,$`2^{a+1}`$). In one period a progression of step w crosses only O(w+1) of the intervals on which this bit is constant after wrapping. Here w is either eight or 48.

With Y = $X^{3w}$, the terms contributed by one interval and its repetitions are a power of Y times two geometric sums. A truncated last interval contributes one more. Repeated doubling computes a power and the corresponding geometric sum in O(r) field operations. The polynomial recurrence works also at Y = 0 and 1. There are r coefficient bits and a constant number of slot types. Multiplication and reduction in a polynomial basis use O(r²) binary gates per field operation.

> The designated NO table has an ordinary circuit of size B = O(r⁴), where r = Θ(log N). This is an upper bound on its unknown optimum. The finite replay reconstructs the actual label orders and compares affine rows at three padded graph sizes.

<a id="supplement-13-page-5"></a>
<a id="supplement-13-section-5"></a>

#### 5. Indistinguishable labels

*Deterministic and one-sided bounds*

Run any correct deterministic cutoff on the designated straight NO. If q < t distinct rows were queried, some seam has all four of its changed rows unqueried. Switch that seam to obtain a YES graph. Fix the labels of all queried vertices and all their reported neighbors. This fixes at most 4q labels. Any permutation of the remaining labels preserves every answer, including the order in which this adaptive execution asks for them.

There are more than N/2 free labels. A connected graph of maximum degree three has at most N·$`6^{N}`$ automorphisms. Choose the image of a root, then the local order of its incident edges at each vertex to propagate images along a spanning tree. Hence at least (N−4q)!/(N·$`6^{N}`$) distinct labeled tables realize the same transcript. The binary logarithm of this count is Ω(N log N).

Circuits of size at most g on 2r inputs have at most O((g+1)log(g+2r+2)) bits of description, by specifying a gate function and two earlier wires per gate, then an output. Some consistent YES table therefore needs at least cN gates for a fixed c > 0. The cutoff returned on the NO must be below its own optimum, which is at most B. For large N this contradicts correctness on that YES.

> Every correct deterministic cutoff makes at least t = N/8−6⌊√N⌋ distinct probes on this NO. An always-correct randomized algorithm obeys the same bound almost surely.

For a randomized algorithm with perfect completeness, the coins give a correct cutoff simultaneously on every YES at this order with probability one, since there are finitely many such inputs. On those tapes that are also correct on the designated NO, the preceding argument applies. Thus if soundness there is at least 2/3, the probability of at least t probes is at least 2/3, and the expected count is at least 2t/3.

<a id="supplement-13-page-6"></a>
<a id="supplement-13-section-6"></a>

#### 6. Error on both sides

*Randomized probes*

Start with the designated NO. Choose a uniform seam and switch it. Independently choose a uniform k-subset of the t−1 rungs away from the padding and transpose the labels of their two internal subdivision vertices. For a fixed seam, the old rung endpoints reveal which labels were transposed. Thus the resulting YES inputs give exactly binom(t−1,k) distinct tables for that seam.

Let L = O((B+1)log(B+2r+2)) be an upper bound on the logarithm of the number of circuits through size B, with B any positive polylogarithmic integer upper bound for the straight table. Put k = max(1,⌈c(L+1)/log N⌉) for a sufficiently large absolute c. Since k is polylogarithmic and t = Θ(N), binom(t−1,k) ≥ $((t-1)/k)^{k}$ exceeds 16·$`2^{L}`$ for all sufficiently large N. Consequently a random YES has complexity greater than B with probability at least 15/16.

Each rung transposition changes only its two middle rows and its two old endpoint rows. The rung footprints are pairwise disjoint. The seam footprints are also pairwise disjoint. Any fixed row therefore differs from the NO with probability at most 1/t+k/(t−1).

Couple the same coins on the NO and on the independent random YES. Given the coins, the NO query sequence is fixed. Its first discrepancy with the YES can occur only at a row on that sequence. A union bound gives a divergence probability of at most (1/t+k/(t−1)) times the expected number of distinct probes on the NO. On the NO the event s > B has probability at most 1/3. On the random YES its probability is at least 1−1/3−1/16. This constant difference forces a divergence with constant probability.

> For per-input success at least 2/3, the expected NO probe count is Ω(N/(1+(B+1)log(B+2r+2)/log N)). The run compiler gives Ω(N/((log N)³ log log N)).

<a id="supplement-13-page-7"></a>
<a id="supplement-13-section-7"></a>

#### 7. Evaluating a sparsely changed polynomial

*Continuity of the ordinary minimum*

Let D field words describe a polynomial P. Work over GF($2^{r}$) in a polynomial basis, with r = Θ(log D). Exactly k of the D coefficients are nonzero. The scalar output is $`T_{P}`$(x,z) = 〈z,P(x)〉 in binary coordinates. For 1 ≤ k ≤ D, an ordinary circuit of the following size always exists.

> $`C(T_P)=O\!\left(k\log(2D/k)+\sqrt{D}(\log D)^2\right)`$. For k = 0 the scalar output is constant zero.

Set h = ⌈√D⌉, a = ⌈D/h⌉ and write the exponent as ih+j. Pad the last row with zero coefficients $`c_{ij}`$. Compute $x^{j}$ for 0 ≤ j ≤ h by successive field multiplication. Once the row sums $`V_{i}`$ = $`\sum_{j}`$ $`c_{ij} x^{j}`$ are available, Horner’s rule in $x^{h}$ combines them. This preparatory and final work costs O(√D r²) gates, including the mask dot product.

Field multiplication has binary bilinear rank t = O(r). Thus uv = $`\sum_{\ell}`$ $`A_{\ell}`$(u)$`B_{\ell}`$(v)$`c_{\ell}`$, with binary linear forms $`A_{\ell}`$, $`B_{\ell}`$ and fixed field outputs $`c_{\ell}`$. The all-extension linear rank theorem is used only for existence of nonuniform circuits. We charge O(r²) ordinary gates per input or output word for the linear coordinate maps. [Ballet, finite-field multiplication](https://doi.org/10.1006/ffta.1999.0255) · [Ballet and Pieltant, Theorem 1.1](https://arxiv.org/pdf/1003.1864)

For each ℓ form the binary input signals $`B_{\ell}`$($x^{j}$) and the public a-by-h binary matrix with entries $`A_{\ell}`$($`c_{ij}`$). This matrix has at most k ones, since zero field coefficients map to zero. Its row parities, recombined with the $`c_{\ell}`$, give every $`V_{i}`$. It remains to charge the t sparse binary matrices.

##### A binary layer of a sparse field matrix

| Row | Coefficient words in $\mathrm{GF}(4)$ | Binary layer for the low bit |
| --- | --- | --- |
| 1 | $(0,3,0,0,1)$ | $(0,1,0,0,1)$ |
| 2 | $(2,0,0,0,0)$ | $(0,0,0,0,0)$ |
| 3 | $(0,0,1,2,0)$ | $(0,0,1,0,0)$ |

A binary linear form on each coefficient can remove nonzero entries. It cannot introduce a new one.

<a id="supplement-13-page-8"></a>
