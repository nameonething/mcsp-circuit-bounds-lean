# When can a hidden circuit reveal a minimum cover?

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/cover-recovery/README.md)

## Contents

- [1. Main results](#section-1)
- [2. The public input and the hidden guarantee](#section-2)
- [3. A graph of affine assignments](#section-3)
- [4. Every full transversal is affine](#section-4)
- [5. Paying for the gates in the decoder](#section-5)
- [6. A sparse consistency graph](#section-6)
- [7. A decoder with two small syndromes](#section-7)
- [8. Why a slowly growing allowance is enough](#section-8)
- [9. Recovering a minimum cover at bounded degree](#section-9)
- [10. Allowing εN extra vertices](#section-10)
- [11. Making the nonlinear prediction deterministic](#section-11)
- [12. What extra algebra makes computable](#section-12)
- [13. An NP-complete measurement problem](#section-13)
- [14. A cheap scalar circuit survives on NO](#section-14)
- [15. Which question remains for ordinary MCSP?](#section-15)
- [16. Using local neighborhoods with imperfect labels](#section-16)
- [17. Exact recovery at every support size](#section-17)
- [18. Separating the labels by basis size](#section-18)
- [19. Counting the search tree](#section-19)
- [20. Ternary sums and nonlinear address maps](#section-20)

<a id="page-1"></a>
<a id="section-1"></a>

## 1. Main results

*Levin–MCSP research notes*

> Assuming the Exponential Time Hypothesis, exact recovery of even one cover generally takes quasipolynomial time. The lower bound already holds with a public XOR encoder whose address range is at most the number of vertices. With bounded graph degree, the same class of encoders admits a deterministic polynomial-time algorithm at every hidden support size and every gate count.

The question arises when a graph supplies positive examples for an unknown circuit. The circuit must depend on at least one endpoint of every edge. If a public compression of its inputs is available, how efficiently can we use that information to find a cover as small as its essential support?

### Three boundaries

For arbitrary degree, a reduction from 3-SAT rules out time $2^{o((\log  N)^{2})}$ on N vertices. In a singleton-positive promise class this matches the exponent of the previous deterministic upper bound. A second reduction proves that any allowance tending to infinity on both degree and the excess gate count already precludes one polynomial-time algorithm under ETH.

For fixed degree Δ and XOR addresses of r bits, a closed-neighborhood search with $(\Delta +1)^{r}$ leaves suffices when the support is minimum. For every support, a different algorithm groups the remaining labels into bases. It runs in $2^{O((\Delta +1)^{3}r)}$ poly(N). The proof on pages [17](#page-17)–[19](#page-19) works without knowing the decoder, the support size or the optimum.

For arbitrary nonlinear encoders, allowing an additive εN gives deterministic polynomial time whenever the number M of addresses is at most $2^{O(\surd \log  N)}$. A randomized polynomial-time algorithm achieves the same allowance for every polynomial M, at every graph degree. Pages [10](#page-10)–[12](#page-12) describe the predictors and what can be derandomized.

### Connection with ordinary MCSP

A separate construction gives NP-complete rank-one feasibility on two-coordinate bilinear measurements with one positive example. On exactly those measurements, a supplied three-gate scalar circuit is already optimal in both cases. This identifies the point at which a natural attempt to use ordinary gate count loses the SAT answer.

<a id="page-2"></a>
<a id="section-2"></a>

## 2. The public input and the hidden guarantee

*Model and results*

Let G=(V,D) be a simple graph on N vertices. Write τ for its minimum vertex-cover size, α=N−τ for its maximum independent-set size, and Δ for its maximum degree. A public evaluator E maps subsets of V to at most M addresses. We count evaluator calls and ordinary processing. The explicit evaluators used for hardness take polynomial time per call. The decoder d is hidden.

An eligible function F=d∘E satisfies F(∅)=0 and F({u,v})=1 on every edge. Its support S consists of the coordinates on which it is essential on the entire Boolean cube. Write J=V∖S. Then J is independent. Indeed if both coordinates were ignored, their edge would have the same output as the empty set. If j∈J and jv is an edge, then F({v})=1. The positive singletons P therefore satisfy P⊆S and contain every neighbor of J.

A gate computes any Boolean function of two bits. Constants, complements on wires and fanout are free. For nonconstant F, write g for its minimum number of gates, e=g−|S|+1 for its surplus, and k=g−τ+1 for its excess over the graph lower bound. A live connected circuit needs at least |S|−1 gates. Thus k=e+(|S|−τ).

### Two output specifications

The stronger size guarantee asks for any verified cover of size at most |S|. A circuit-size guarantee allows g+1 vertices. Neither output has to name the actual hidden support. If a gate cap is part of the input it may be supplied as a public upper bound, with its corresponding size guarantee. The reductions give computable separating thresholds even in this formulation.

The lower bounds below concern deterministic worst-case computation under ETH. A promised running time and witness guarantee suffice on YES instances. Clock the algorithm at its promised bound and check the returned cover and size on every instance. On the constructed NO instances a cover below the decision threshold does not exist. Mere difficulty listing all decoders would not establish this conclusion for one cover.

For ordinary MCSP the input instead contains the complete truth table of a Boolean function and one gate threshold. If E takes N indicator inputs, printing the full cube takes $2^{N}$ bits. The reductions here leave that cube implicit and give a polynomial-time rule for E.

<a id="page-3"></a>
<a id="section-3"></a>

## 3. A graph of affine assignments

*The cubelike reduction*

Start with a 3-CNF formula on m variables. Split it into q=ceil(m/b) blocks of b bits, padding unused bits. Take b=ceil(√m), increasing it by a fixed constant for the smallest inputs if needed. Let L be the field of order $2^{b}$, with a fixed binary basis, and choose distinct points $`t_{1}`$,…,$`t_{q}`$ in L. This is possible since q≤$`2^{b}`$. An irreducible degree-b polynomial can be found by exhaustive search and trial division in $2^{O(b)}$ time.

The graph vertices are the elements of the additive group A=$`F_{2}^{q}`$ × L³. Its order n is $2^{q+3b}$. A block value s is encoded for block i by $`c_{i}`$(s)=(s,$`t_{i}`$s,$`t_{i}`$²s). Write $`C_{i}`$ for this line. Any collection of at most three distinct lines is a direct sum. The corresponding Vandermonde minor has nonzero determinant. Consequently the sum of up to three specified columns determines their values.

Connect two distinct vertices when their difference is forbidden. For a horizontal vector $`e_{I}`$=$`\sum_{i\in I} e_{i}`$, prescribe vertical differences as follows. The graph is undirected since each group element is its own inverse.

### Allowed differences

At zero horizontal displacement allow only zero vertical displacement. At each one- or two-block direction allow precisely the sums of the corresponding $`c_{i}`$($`s_{i}`$) satisfying all clauses whose set of blocks is exactly I. If this collection of clauses is empty the linear restriction on the sum still applies.

At a three-block direction touched by a clause, use the same rule. At every other nonzero direction allow every vertical displacement. A clause with several variables in one block is tested by decoding those bits of the same field element. Empty clauses and constant source instances can be settled directly. Every difference test uses only the formula and elementary field operations. Even writing all adjacencies takes $n^{O(1)}$ poly(m) time.

### Why use the vertical fibers?

All distinct vertices with the same horizontal coordinate are adjacent. Every independent set therefore has size at most $2^{q}$. Equality forces the choice of exactly one value over every horizontal coordinate. That global consistency condition supplies soundness against arbitrary proposed covers.

<a id="page-4"></a>
<a id="section-4"></a>

## 4. Every full transversal is affine

*Completeness and soundness*

Write a full independent transversal as (x,f(x)) for every x∈$`F_{2}^{q}`$. The unit-direction constraints give $`\Delta_{i}`$f(x)=f(x)+f(x+$`e_{i}`$)∈$`C_{i}`$. For i≠j the mixed difference $`\Delta_{j} \Delta_{i}`$f belongs to $`C_{i}`$. Commuting the two differences puts it also in $`C_{j}`$. Their intersection is zero. The i-difference is unchanged along i as well, since the group has characteristic two. It is therefore constant throughout the cube.

Write that constant as $`c_{i}`$($`s_{i}`$). Telescoping on a path from zero gives f(x)=f(0)+$`\sum_{i} x_{i} c_{i}`$($`s_{i}`$). At every clause direction the allowed differences force precisely these block values to satisfy the clause, by uniqueness of the short direct-sum representation. This yields one satisfying assignment. Conversely any satisfying assignment defines a linear f with f(0)=0, and its graph K avoids every forbidden difference. Hence α=$`2^{q}`$ exactly on YES.

### The public unary labels and the promised decoder

Label a vertex by its element of A, and let E(X) be the sum of its vertex labels. This uses n addresses. On YES, take d(a)=1[a∉K]. It fits every edge because its difference lies outside K. A variable is essential exactly when its label is outside K. Those variables are singleton-positive and form a minimum cover of size n−$`2^{q}`$. On NO every cover has size at least n−$`2^{q}`$+1. The decoder testing a nonzero address still fits all the edge examples.

This gives a uniform reduction to a single-cover algorithm. Compute the graph and the evaluator, run the algorithm, and check whether its output covers the edges with at most n−$`2^{q}`$ vertices. A time bound $2^{o((\log  n)^{2})}$ gives a $2^{o(m)}$ algorithm for 3-SAT. Construction time is $2^{O(\surd m)}$ times a polynomial in the source length. Duplicate clauses can be discarded so that length is polynomial in m.

For singleton-positive supports the earlier deterministic listing algorithm costs poly(N) $2^{O((1+\log  M)^{2})}$, including list verification for this use. The new NO argument applies even to an algorithm returning only its best cover. Graph-only hardness of computing clique number for cubelike graphs was established by Godsil and Rooney. The feature used here is the linear maximum independent set on YES together with the compact decoder and the quantitative ETH gap. [Godsil and Rooney](https://arxiv.org/abs/1502.00965)

<a id="page-5"></a>
<a id="section-5"></a>

## 5. Paying for the gates in the decoder

*Amplification and a robustness check*

For the graph of a linear f into L³, the syndrome is y+f(x), an element of a p=3b dimensional binary space. Pool primary inputs with identical nonzero syndromes by parity. On one representative of each nonzero p-bit column, the test for a nonzero sum has a circuit with surplus $`h_{p}`$=$`2^{p}`$−p−1.

To see the count, pair columns v and v+$`e_{p}`$ for the $`2^{p-1}`$−1 nonzero low parts v. XOR each pair for the low syndrome and use $`2^{p-1}`$−1 further XORs for the parity of all inputs in the high half. Recurse on the low parts, then OR the high bit into the answer. The total on $`2^{p}`$−1 inputs is 2($`2^{p}`$−1)−p−1. Duplicate columns add one gate per extra primary. Missing types can be pinned to zero. Pinning each formerly essential input removes at least one live reader, so it cannot increase surplus here.

Take $`h_{p}`$+1 copies with identical labels and put a bridge between successive copies using two fixed, distinct, nonzero vertical labels. Both endpoints are outside every linear graph K and their difference is outside it. The base graph is connected. The vertical nonzero steps generate the vertical space, and in every unit horizontal direction some vertical steps are forbidden. Thus the forbidden steps generate the quotient as well. The bridges give a connected graph on N vertices, with log N=O(√m) and M≤N.

Set B=($`h_{p}`$+1)(n−$`2^{q}`$). On YES, |S|=τ=B, and g+1≤B+$`h_{p}`$ by the same syndrome pooling across all copies. On NO every cover has size at least B+$`h_{p}`$+1. This proves the same quasipolynomial ETH lower bound for the more permissive g+1 guarantee. No ordinary-circuit lower bound on an explicit truth table is involved.

### A relative gap on the independent-set side

Suppose each assignment violates at least a fraction ρ of the clauses. A partial independent transversal is a function on some D of density 1−η in the horizontal cube. For uniform x decode the i-th block from its unit difference whenever x and x+$`e_{i}`$ are in D. Fill the other blocks arbitrarily. For a given clause on at most three blocks, its whole translated subcube lies in D with probability at least 1−8η. On that subcube the mixed-difference proof shows that the decoded clause is satisfied. Average over clauses and x to obtain η≥ρ/8. The denominator for this relative loss is $2^{q}$. The vertex count is $2^{q+3b}$, so a fixed additive cover loss εN has a different scale.

<a id="page-6"></a>
<a id="section-6"></a>

## 6. A sparse consistency graph

*Bounding degree and surplus together*

Measure a sparse 3-CNF by m, its number of variables plus clauses. ETH implies a positive infimum of exponential exponents even on a family with at most three occurrences per variable and nonempty clauses of length at most three. To see this, fix a sufficiently small exponent in the sparsification lemma and then split a variable with d occurrences into d copies. Add a directed cycle of clauses (¬$`x_{i}`$ OR $`x_{i+1}`$) to enforce equality if d≥2. Each copy has at most three occurrences. The size increases linearly on the sparse source. Choosing arbitrarily small sparse-instance solver exponents would contradict the positive ETH exponent after this fixed sparsification. [Impagliazzo, Paturi and Zane](https://cseweb.ucsd.edu/~russell/ipz.pdf)

Fix b≥2. A variable group contains up to b variables, and a clause group contains up to floor(b/2) clauses. Let q be the total number of groups, O(m/b+1) with an absolute constant. In one variable group a state is an assignment. In one clause group a state specifies one literal position in each clause as a witness. Both sorts admit distinct b-bit state codes using one bit per variable or two bits per clause. Ignore unused two-bit codes.

Put a clique on the states of each group. Between a variable group and a clause group connect exactly the pairs for which some chosen witness is false under the variable it names in this variable group. Denote the number of vertices by $`n_{0}`$. Each group has at most $2^{b}$ states and interacts with at most 3b other groups, using the occurrence and clause-size bounds. Thus the maximum degree is at most (3b+1)$`2^{b}`$−1.

An independent set has size at most q. A set of that size simultaneously supplies a variable assignment and one true witness for every clause, so it exists exactly on YES. The converse selects those states from a satisfying assignment. Notice that the verifier can compute the graph without knowing the states that will be chosen.

### Public XOR labels

Use q+2b bits, consisting of a group field and two separate b-bit state fields. Vertex (i,a) has group field $`e_{i}`$ and places its code in the first state field for a variable group or the second for a clause group. Its other field is zero. XOR the labels of the selected vertices to compute E.

<a id="page-7"></a>
<a id="section-7"></a>

## 7. A decoder with two small syndromes

*Connected graph and gate ledger*

On YES let $`\sigma_{i}`$ be the chosen state code in its appropriate field. Subtract from the state fields the linear combination of these codes indicated by the group field. Over $`F_{2}`$ this is an XOR. Each vertex now has zero syndrome just at the chosen state in its group. A same-group edge has nonzero syndrome since its codes differ. On an edge between groups at least one endpoint has nonzero syndrome, and the two side fields are disjoint, so cancellation is impossible.

Let h(b)=2($`2^{b}`$−b−1) and L=h(b)+1. Make L copies with the original labels. Add a path on 2P vertices with P=max(qL,$`2^{q+2b}`$). The odd positions have zero label and the even positions have a common, fresh bit z, disjoint from all earlier fields. Attach one vertex of each clique in each copy to a different even position. These edges, the clique edges and the path connect the whole graph. They give Δ≤max(3,(3b+1)$`2^{b}`$+1). The public address space has size $`2^{q+2b+1}`$≤N=$`Ln_{0}`$+2P.

Extend the nonzero-syndrome test by the new tag bit. Every path or attachment edge has that bit set. On YES the essential inputs are exactly the unchosen states in each copy and the even path positions. All have positive singleton. The size is B=L($`n_{0}`$−q)+P. A matching of size P in the path plus the lower bound from the disjoint copies proves τ=B.

### Counting every gate

The nonzero columns in each of the two b-bit fields have surplus at most $`2^{b}`$−b−1 by the parity pooling on page [5](#page-5). The path field requires just the parity of its copies. OR the nonempty component predicates. For functions on disjoint input sets of sizes $`s_{i}`$, combining k nonempty predicates by k−1 ORs adds their surpluses relative to $`\sum s_{i}`$−1. Thus g≤B−1+h(b), including any missing column types. The size bound is for the composed wide function on every input.

On NO the L copies alone cost at least L($`n_{0}`$−q+1) cover vertices, and the disjoint path requires another P. Thus τ≥B+L. The public separating threshold for a cover is B+h(b). Every edge also has nonzero public address before applying the hidden map, so some decoder fits the examples even on NO. Across both cases, log N=O(m/b+b+log(m+1)), with uniform constants. The writer takes poly(m,N) time.

<a id="page-8"></a>
<a id="section-8"></a>

## 8. Why a slowly growing allowance is enough

*Consequences under ETH*

Let p(b)=max(3,(3b+1)$`2^{b}`$+1,h(b)). On YES both Δ and k=g−τ+1 are at most p(b), and the support is exactly minimum. All discussions of polynomial recovery include the cost of reading the explicit graph and evaluating its public encoder. Those costs have fixed polynomial exponents in the construction.

> For any prescribed nondecreasing function a(N) tending to infinity, ETH precludes a single polynomial-time recovery algorithm guaranteed to return a cover of size at most g+1 when both Δ≤a(N) and k≤a(N). This holds already for connected graphs, public XOR encoders, M≤N, and minimum singleton-positive support on YES.

Suppose the recovered-cover algorithm has exponent C. For each sufficiently large fixed b, all large enough outputs satisfy a(N)≥p(b). The time for the resulting solver on the bounded-occurrence source is at most $2^{O((C+1)m/b)}$ $`\mathrm{poly}_{b}`$(m), with the constant in the exponent independent of b. Finite exceptions can be handled by exhaustive search. Choose the fixed b large enough to put this exponent below the positive sparse-instance ETH exponent. This argument uses the usual positive-infimum formulation of ETH and needs no effective rate of divergence of a.

The same proof excludes a parameterized algorithm f(Δ,k) $N^{C}$ for any computable f and fixed C. For fixed b, bound f by its finite maximum on parameters at most p(b). A public upper bound h(b) on k may be supplied. Choose b after C. The factor depending on b changes neither the limiting exponent in m nor the polynomial cost of verification. A time guarantee only on promised instances suffices by imposing a clock, as on page [2](#page-2).

Taking b on the order of √m instead recovers the $2^{o((\log  N)^{2})}$ exclusion. Taking b on the order of log m makes degree and surplus polylogarithmic in N and excludes $2^{o(\log  N \log  \log  N)}$. Both follow by substituting in the uniform size bound. Nothing in these choices gives a superpolynomial ETH exclusion at constant graph degree for XOR encoders with minimum support. Page [9](#page-9) gives the algorithm in that regime.

The earlier fixed-parameter upper bound allowed the exponent of the polynomial to depend on the fixed caps. The new lower bound addresses a single exponent that works throughout a growing range. Also, replication separates an additive gate excess measured in vertices, while an εN allowance can absorb those differences.

<a id="page-9"></a>
<a id="section-9"></a>

## 9. Recovering a minimum cover at bounded degree

*A deterministic subspace search*

Suppose the public evaluator XORs r-bit labels ℓ(v). Restrict the address space to their linear span and absorb an optional public offset into d. The periods H={a: d(x+a)=d(x) for every reachable x} form a subspace. Toggling one input adds its label at every address, so the ignored vertices are exactly J={v:ℓ(v)∈H}. This identity holds for every decoder. It uses no singleton-positivity assumption.

Assume first that J is maximum. Search over subspaces U, starting with zero. Write A(U) for all vertices with label in U. Discard a node if A(U) contains an edge. Otherwise delete A(U) and every neighbor of A(U), leaving a residual graph. If it is empty, retain A(U) as a verified independent set. If it is nonempty choose any remaining w and branch once for each vertex u in its residual closed neighborhood, replacing U by span(U,ℓ(u)).

Along a branch with U⊆H, all vertices of A(U) are in J, and the remaining part of J is maximum in the residual graph. Every closed neighborhood there meets it. One of the branches therefore preserves U⊆H and increases the dimension. Within r choices a leaf along this path equals J. Taking the largest verified output finds a maximum independent set. There are at most $(\Delta +1)^{r}$ leaves and polynomial work per node, with the empty and edgeless cases handled directly.

### A support above the minimum

Put s=|S|−τ. Extend J to a maximal independent set J′, adding at most s vertices. Alongside U keep a list Z of at most s individual exceptions. Use A(U)∪Z in the same deletion and independent-set tests. At a residual closed-neighborhood choice, either expand U by its chosen label or add the vertex to Z. On a true branch the first choice handles J and the second handles J′∖J. Some choice is possible by maximality of J′. Each move increases rank or consumes an exception. The depth is at most r+s, the branching at most 2(Δ+1), and the best complement has size at most |S|.

This deterministic search is polynomial when Δ is bounded, r=O(log N) and the supplied support deficit s=O(log N). It needs no bound on gate surplus for a minimum support. A nonlinear renaming of the XOR addresses is allowed if the public evaluator's equality relation is a congruence under XOR. Its fibers are cosets of the zero fiber. Recover generator coordinates incrementally by evaluating all subset sums of a current quotient basis. Each new singleton either matches one of these sums or extends the basis. At most M sums are needed at a time.

At s=0, the exponent r log(Δ+1) also explains the graded lower bound on page [8](#page-8). On the grouped construction r=O(m/b+b) and log(Δ+1)=O(b). Choosing b between log m and √m makes their product O(m) while the construction costs $2^{o(m)}$. Hence a uniform $2^{o(r \log (\Delta +1))}$ algorithm times poly(N) for all these minimum-support inputs would violate ETH. This refines the unrestricted-degree comparison.

<a id="page-10"></a>
<a id="section-10"></a>

## 10. Allowing εN extra vertices

*A one-sided predictor for arbitrary encoders*

Fix any graph and evaluator, and 0<ε≤1. In the notation on page [2](#page-2) let T be a set of trial ignored vertices. Predict zero on T. For v outside T predict one precisely when the address sets E($2^{T}$) and {E(X∪{v}):X⊆T} are disjoint. If T⊆J, every genuine positive singleton receives one. The first address set decodes to zero, while the second decodes to one for a positive vertex.

Let $`d_{J}`$ be the largest number of ignored coordinates on whose complete zero-anchored subcube E is injective. It is at most D=floor($`\log_{2}`$M). For any finite B⊆J, at most $`d_{J}`$ vertices v in B receive the false prediction one when tested against B∖{v}. Indeed the two v-faces then have disjoint address images on that cube. Its address determines every such coordinate simultaneously. Restricting to just those coordinates proves injectivity.

Draw m+1 independent examples from any distribution on J. Conditional on the unordered multiset, a repeated held-out example is automatically predicted zero. On the distinct values, the simultaneous-recoverability bound applies. Thus a predictor trained on the first m has expected error mass at most $`d_{J}`$/(m+1) on that distribution.

### Turning a good prediction into a cover

Suppose Q contains every positive singleton P and includes at most εN ignored vertices. Add both ends of every edge that Q misses. Every neighbor of J belongs to P, so none of the added vertices is ignored. The resulting cover has size at most |S|+εN, for all degrees and even when some essential vertices have zero singleton. The verification is public.

A randomized algorithm draws m=O((1+D)/ε) vertices uniformly without replacement and tries every subset of the sample as T. One trial consists exactly of the genuinely ignored sampled vertices. Conditional on k such vertices, their set is uniform in J. The expected number of false positives on J is at most |J|$`d_{J}`$/(k+1), by the same leave-one-out argument for distinct draws. The elementary hypergeometric identity gives E[1/(k+1)]≤(N+1)/((m+1)(|J|+1)). Markov's inequality gives success probability at least 2/3 for a sufficiently large constant in m. If m≥N enumerate subsets of V directly. Trying all guesses costs $2^{O(m)}$ poly(N), polynomial for any polynomial range and fixed ε. Always return the smallest verified cover seen.

<a id="page-11"></a>
<a id="section-11"></a>

## 11. Making the nonlinear prediction deterministic

*Pooling by singleton address*

Let K be the number of singleton addresses. Partition the vertices by this address, ordering each class publicly. Take t=ceil(4/ε) common sample indices from 0,…,N−1. In a class of size a an index i selects position i modulo a. The common index tuple gives at most tK representatives in all classes combined.

For random independent indices, each specified member of a class has probability at least 1/(2a) on each draw. In a class with j ignored vertices the expected ignored mass lost if all are missed is at most j$`(1-j/(2a))^{t}`$≤2a/(t+1). Summing over classes gives at most εN/2. Thus one of $N^{t}$ public choices misses this little mass. Independence of different classes was unnecessary.

Fix such a pool for the existence argument. For each class hit on an ignored member, choose one such representative and give it weight j, the total ignored mass of its class. Apply the one-sided bound to these representatives with their normalized weights. Some T of at most ceil(2D/ε) of them mispredicts representatives of total weight at most εN/2. A zero total weight is handled by T empty. The algorithm tries all pool subsets of this size or smaller, without access to the true weights or labels.

Mark a class positive if every representative in it is predicted positive. Every member of a true positive class is a genuine positive singleton and passes on the intended trial. The marked ignored vertices in missed classes cost at most εN/2. In every other marked class the chosen ignored representative was mispredicted and its weight pays for the class. The cover repair on page [10](#page-10) gives the result.

> The deterministic time bound is $`\mathrm{poly}_{\varepsilon}(N)`$ times $`2^{O_{\varepsilon}((1+\log M)(1+\log K))}`$, plus the cost of the public evaluation calls within that bound. It is polynomial when $M\le 2^{O(\sqrt{\log N})}$, or when K is fixed and M is polynomial.

If a bound d on $`d_{J}`$ is supplied, replace D by d. In particular, for constant d one may simply enumerate training sets in V of size at most ceil(d/ε). This also covers encoders with all singleton addresses distinct but a collision on every two-coordinate subcube. Their outputs on larger inputs can be arbitrary. The archive supplies finite controls for mixed singleton classes containing both ignored and essential vertices.

<a id="page-12"></a>
<a id="section-12"></a>

## 12. What extra algebra makes computable

*Deterministic approximation*

For an XOR evaluator on r bits, J is the preimage of the period subspace H on page [9](#page-9). Pick t=ceil($`\log_{2}`$(1/ε)) linear forms independently and uniformly in its annihilator. Their common kernel U contains H. Any label outside H survives all forms with probability $2^{-t}$. Some U therefore includes at most εN unwanted vertices in A(U)∖J. Enumerate tuples of all public linear forms, including the zero form. The tuple just proved to exist is among them.

Inside A(U), the surplus vertices A(U)∖J cover every internal edge. The endpoints of a maximal matching give a verified internal cover at most twice as large as that surplus. Add those endpoints to V∖A(U). The final cover has size at most |S|+|A(U)∖J|. Return the best one. This gives deterministic time $2^{rt}$ poly(N,r), arbitrary degree, arbitrary support deficit and no gate restriction. The error allowance can use |S|$`2^{-t}`$ in place of N2<sup>−t</sup>.

### Commutative accumulators

An archive companion treats E(X)=$`a_{0} \Pi_{v\in X} a_{v}`$ in an explicit finite commutative monoid of size M. Multiplying by some ignored coordinates can take the address to a principal ideal in which all remaining ignored generators act by permutations. Let h be the smallest number of ignored factors needed to reach such an address. The proof enumerates addresses and characters of the resulting finite abelian translation groups.

For any integer t≥1 the resulting tests mark on average at most h+4t ln M ignored vertices and miss at most $`(2/3)^{t}`$|P| positive vertices under an existential distribution over tuples. Page [16](#page-16) gives a deterministic repair charging once per error at every degree. Enumerating all tuples takes $M^{t+O(1)}$ poly(N,t). Thus polynomial range and h=o(N) suffice for every fixed εN allowance. This applies to commutative unions of groups, where h≤$`\log_{2}`$M, and polynomial-size products of finite cyclic monoids, including large saturating counters. Lifting sufficiently large preperiods to ordinary integer sums in larger groups preserves polynomial range and leaves only o(N) stabilization cost.

The general nonlinear argument on pages [10](#page-10)–[11](#page-11) needs only an evaluator. A multiplication table or a translation law is additional public information. The archive also shows that a polynomial-size fixed family of training samples cannot be justified solely by a bound on mistakes per held-out set. Its adversary is an abstract error table. Realizing such an adversary by a public encoder is a separate question.

<a id="page-13"></a>
<a id="section-13"></a>

## 13. An NP-complete measurement problem

*Ordinary gate counts*

Given binary vectors a,b, prescribe a scalar $`a^{T}`$Xb=c over $`F_{2}`$. A rank-one solution has X=$`uv^{T}`$. The decision problem is NP-complete even when every factor has exactly two nonzero entries, just one distinct measurement is positive, and a fitting rank-two matrix on a fixed 2-by-2 block is supplied. On the same measurement inputs the minimum unrestricted scalar circuit has exactly three gates. This is a separate conclusion about a proposed route from partial records to ordinary MCSP.

### Encoding a Boolean circuit

Use two anchor coordinates 0 and 1 on each side. The one positive measurement is the product of the two anchor parities, forcing each to one. For wire x add one coordinate on each side. Read x as its parity with anchor 0, and its complement as its parity with anchor 1. Zero products of each left value with the opposite right value enforce agreement across the two copies.

For an AND gate z=xy impose the three zero products z(1+x), z(1+y), and (x+z)(y+z), using the left copy for the first factor and the right for the second. The first two decide the case z=1. If z=0 the third forbids x=y=1. For a NOT gate z=1+x impose xz=0 and (1+x)(1+z)=0. Force the circuit output to one with a zero product between its complement and the opposite anchor. All factors have two coordinates, including a parity of two wires since the common anchor cancels. This reduction is linear in the source circuit. Guessing the two vectors verifies membership in NP.

Sharpness of the factor restriction is elementary. If all factors on one side have support at most one, positive rows force their named bits on that side to one. Set every other bit there to zero and solve linear equations on the other side. These free choices can only remove zero-product obligations. The two-coordinate case already supports the entire reduction.

### What the supplied matrix will show

The promise of a rank-two matrix forces the minimum rank to be exactly one on YES or two on NO. It also supplies a small scalar circuit on every linear mixture that is still an evaluation against a rank-one measurement tensor. Page [14](#page-14) gives the witnesses and the unrestricted three-gate lower bound.

<a id="page-14"></a>
<a id="section-14"></a>

## 14. A cheap scalar circuit survives on NO

*A barrier to totalizing the measurements*

Write the positive left pair as {s,r} and the positive right pair as {t,k}. Add clones s′,t′. In each zero measurement with both s in the left pair and t in the right, replace these endpoints by their clones. Add zero guards {s,s′}×{t,k} and {s,r}×{t,t′}. The positive anchors have parity one, so rank-one solutions force the clones equal to their originals. The modified system has exactly the same feasibility answer.

Supply a matrix supported on rows s,s′ and columns t,t′ with rows (1,1) and (1,0). Its determinant is one. The positive row sees its first entry. A modified zero row sees its zero corner, and the guards cancel two ones. All other original zero rows avoid the support. Add fresh $`f_{L}`$, $`f_{R}`$ and the two zero guards {r,$`f_{L}`$}×{t,k} and {s,r}×{k,$`f_{R}`$}. These preserve rank feasibility by copying the opposite anchor endpoint and they fit the same supplied matrix.

On vector input (a,b), the AND of $`a_{s}`$,$`a_{r}`$,$`b_{t}`$,$`b_{k}`$ is an exact scalar completion of every listed example, costing three gates. To see optimality compare the positive row with the four guards. Each differs from it on a pair of coordinates disjoint from all the other three pairs. Every scalar completion needs at least one essential input in each pair, hence at least three gates. This proof applies to unrestricted binary gates on the whole input cube.

The full bilinear evaluation of the supplied matrix costs four gates. For example compute $`b_{t}`$ XOR $`b_{t′}`$, multiply it by $`a_{s}`$, multiply $`b_{t}`$ by $`a_{s′}`$, and XOR the products. A three-gate circuit on the four essential inputs would be read-once. Its quadratic monomial graph would be a union of disjoint complete bipartite components, whereas the three edges here form a single incomplete component. The archive proves this read-once criterion for every binary matrix.

When the input gives the four endpoint indices in binary, the total table takes polynomial space in the measurement dimensions. With equal dimensions on two source instances the supplied-matrix table is identical, whatever their SAT answers. At address width n with at least two bits per field its unrestricted size is n+2 or n+3, with the same additive choice at all such widths. The archive includes the gate-elimination proof and its finite base calculation.

<a id="page-15"></a>
<a id="section-15"></a>

## 15. Which question remains for ordinary MCSP?

*Interpretation and reproducibility*

The two SAT-to-graph maps separate opposite cases at an explicit public cutoff. In both maps the positive examples constrain a function on a much wider cube, and YES has a succinct description by a hidden quotient. If one merely prints the small quotient predicate for a guessed solution, constructing it requires the solution. If instead one prints the public encoder, its mere existence carries no SAT answer. A reduction to ordinary MCSP still has to write a single polynomial-length total table and prove a gate bound for its entire YES table and an unrestricted lower bound above the same threshold on NO.

The rank-one construction shows a second way the gap can disappear. A complete vector of public measurement labels suffices to test NP-complete rank-one feasibility. A scalar fitting those labels already achieves the same optimum in both cases. Even summing measurements with a common factor preserves evaluation by the supplied rank-two block. Any use of more general mixtures must account for the cost of computing their coefficients or their endpoint map.

Recent polynomial-time conditional reductions for implicit MCSP use a sampler representation and cryptographic and proof-complexity assumptions. Ilango's reduction for a random oracle provides another distinct setting. None supplies the deterministic single-table reduction asked for in the monograph. [Goldberg, Juvekar and Kabanets](https://eccc.weizmann.ac.il/report/2026/091/) · [Ilango](https://eccc.weizmann.ac.il/report/2023/165/)

### Replaying the finite checks

The companion archive contains the proof in editable form and Python checks that run without external packages. It compares anchored arbitrary transversals against satisfying assignments, solves small grouped conflict graphs independently of the syndrome test, checks the copy-and-path gate thresholds, and tests bounded-degree search and nonlinear predictions. The rank-one checks separately cover YES and NO source circuits, scalar guards and the endpoint-index calculation. The proofs supply the asymptotic claims and the use of ETH.

The remaining deterministic recovery question concerns general polynomial-range nonlinear encoders with fixed graph degree and no bound on hidden circuit surplus. Even the value of the best additive coefficient on unrestricted cubic cores remains open. Under the singleton-positive promise, exact unrestricted-degree recovery has the quasipolynomial ETH boundary proved here. The unrestricted-deficit algorithm on pages [17](#page-17)–[19](#page-19) further shows that every XOR writer on a bounded-degree graph yields a cover with zero loss relative to its support.

<a id="page-16"></a>
<a id="section-16"></a>

## 16. Using local neighborhoods with imperfect labels

*Additional recovery bounds*

### Charging a mistaken vertex once

Let R be a trial set of predicted negatives, put $`J_{0}`$=R∩J and work in G[R]. Every neighbor of $`J_{0}`$ lies among R∩P. Maximize |A|−|N(A)| over all A⊆R, using open neighborhoods including any members of A with a neighbor in A. The optimum is at least |$`J_{0}`$|−|R∩P|. It can be found in polynomial time. Use the bipartite double of the graph, and take A to be the left vertices outside a minimum vertex cover. Their right neighbors all lie in the cover. Conversely, any A gives a bipartite cover using its left complement and all its right neighbors. Minimum bipartite vertex cover follows from maximum matching.

The set A∖N(A) is independent and has size at least |A|−|N(A)|. Its complement in V is a cover of size at most |S|+|J∖R|+|P∩R|. The ignored vertices lost and positive vertices missed each cost one, even with unrestricted degrees or arbitrarily many essential vertices having negative singleton.

### Exact randomized recovery for every hidden XOR support

At a trial subspace U from page [9](#page-9), retain the independent set A(U) together with a greedy maximal independent set in the residual R, provided A(U) has passed its edge check. If U⊆H and this candidate is too small, the missed part of J has more than |R|/(Δ+1) vertices, since the greedy set has at least that many. No member of J outside A(U) was deleted as its neighbor. Choosing a uniform residual vertex therefore extends the true span with conditional probability at least 1/(Δ+1). After at most r rank increases, a correct path has already found a candidate of size at least |J|. A trial succeeds with probability at least $(\Delta +1)^{-r}$. Repeating O($(\Delta +1)^{r}$) times gives a verified cover of size at most |S| with probability at least 2/3. This needs no upper bound on the deficit |S|−τ.

### Exact deterministic recovery with equal-size faces

For the predictor on page [10](#page-10), call an append of w∈J strict when the two address sets are disjoint. If the second set always has at least γ times the size of the first, there are at most L=floor($`\log_{1+\gamma}`$M) successive strict appends. At a trial T also keep a set B committed to S. For a pivot v outside B whose whole closed neighborhood is predicted positive, branch on appending one of its neighbors or itself, or on putting its whole closed neighborhood into B. On a true branch append an ignored neighbor if present. Otherwise the pivot can be added to J independently of every earlier committed pivot. At most s=|S|−τ commitments occur. Stop at depth L+s, testing completed nodes there as well. With no pivot left, every ignored vertex is predicted negative. Indeed if one were predicted positive, all its neighbors would also be positive, supplying a pivot. Repair the predicted positives together with B as on page [10](#page-10). Time is $`(\Delta +2)^{L+s} 2^{O(L)}`$poly(N). A sum in any finite abelian group has equally large faces by translation, giving γ=1. The archive treats further nonlinear cases and an example in which a strict-append chain has linear length.

<a id="page-17"></a>
<a id="section-17"></a>

## 17. Exact recovery at every support size

*The bounded-degree XOR theorem*

Given an undirected graph of maximum degree Δ and one public binary vector ℓ(v) per vertex, suppose the vertices with labels in an unknown subspace H form an independent set J. Write r for the rank of all labels. A deterministic algorithm outputs an independent set of size at least |J| in $2^{O((\Delta +1)^{3}r)}$ poly(N,r) time. The subspace, its dimension and the target size are hidden. Every XOR decoder fitting the graph gives such an H by the period argument on page [9](#page-9).

> Thus a bounded-degree graph with a polynomial-range XOR encoder admits a deterministic cover of size at most |S| at arbitrary gate surplus and arbitrary distance from the optimum. This applies in particular to every cubic graph. The allowance relative to |S| is exactly zero.

Maintain U, a candidate subspace in the reachable label span. Compute A(U), discard the node if it contains an edge, and otherwise form R by deleting A(U) and its neighbors. Extend A(U) by any greedy maximal independent set in R and record the resulting public candidate. If R is empty, finish the node. Return the largest candidate over the search. The rest of the algorithm generates extensions of U using only R and the labels.

On a true branch U⊆H, no member of J outside A(U) was deleted as a neighbor. If the recorded candidate is smaller than |J|, the fraction of R in J exceeds p=1/(Δ+1). Indeed every maximal independent set in R has size at least |R|/(Δ+1) by domination. Reduce the residual labels modulo U. All are nonzero and the hidden subspace H/U contains at least a p fraction of them, counting multiplicities.

The task at this node is therefore to hit each subspace of mass at least p with a nonzero subspace inside it. One could try each individual residual label. That costs too much when many successful steps add just one dimension. Pages [18](#page-18)–[19](#page-19) build alternatives whose number is charged to how many dimensions each adds. This also works when different vertices have the same label.

On a true branch either the current verified candidate already meets the target, or at least one generated extension stays within H and increases rank. There are at most r increases. The search can retain its best verified independent set without being able to recognize the correct branch.

### The gate allowance on cubic cores

An XOR writer yielding g gates now gives a public cover C of size at most g+1, so the OR of C gives a one-bit writer within the same cap. Conversely, from any public cover C properly color G[C] with at most Δ+1 colors. Give each color its own independent binary unit label and give vertices outside C zero. Compute one parity per nonempty color and OR the parities. Each edge has a nonzero syndrome. This uses exactly |C|−1 gates. A fitting one-bit writer gives such a cover at its cap by trying the possible decoder bits, collecting positive singletons and repairing uncovered edges. If the writer takes a trial budget, try all graph budgets and keep the smallest verified cover. Thus bounded-degree XOR writers with arbitrary decoders and one-bit writers achieve the same gate allowances on the incidence problem, including the infimum coefficient on the double subdivisions of cubic cores. Its numerical value is still open.

<a id="page-18"></a>
<a id="section-18"></a>

## 18. Separating the labels by basis size

*Building the candidate subspaces*

Take the multiset of nonzero residual vectors in the quotient. Repeatedly choose a basis from the multiset for the span of what remains, remove those occurrences and continue. The spans are nested. Their dimensions never increase. All bases of the same size d therefore span the very same space $`F_{d}`$. Pool these bases together, giving a distribution $`\mu_{d}`$ uniform on occurrences. There is at most one such pool per integer d from 1 to r.

Each size-d basis contributes at most dim(W∩$`F_{d}`$) members to any subspace W. Consequently $`\mu_{d}`$(W)≤dim(W∩$`F_{d}`$)/d. If H/U contains mass at least p of the complete residual multiset, averaging gives one d with $`\mu_{d}`$(H/U)≥p. Both facts are exact, regardless of which available bases were chosen.

### A short deterministic sample for every subspace of one pool

For δ=p/4 take $`t_{d}`$=ceil(2(d+2)/δ²) independent draws from $`\mu_{d}`$. Hoeffding's inequality applied to the fraction of negative signs of each of the $2^{d}$ binary characters shows that the expected number of characters whose sign mean errs by more than δ is less than one. Indeed the failure probability per character is at most 2 exp(−$`t_{d}`$δ²/2). The sample can be constructed deterministically. After each proposed draw compute the remaining binomial tail for each character, using its exact rational negative frequency in the pool. Choose a draw for which the sum of the conditional failure probabilities does not increase. At the end this integer is zero. The denominators use O($`t_{d}`$ log N) bits.

For every subspace W of $`F_{d}`$, its indicator at x is the mean of the characters in its annihilator evaluated at x. Thus the sample approximates $`\mu_{d}`$(W) within δ simultaneously for all W, without listing subspaces. Use the same sample for every hidden choice.

Enumerate spans of sample subsets whose rank is at least pd/2. For the promised pool, let W be the span of precisely the sampled vectors in H/U. Its empirical mass equals that of H/U in this pool because W is contained in H/U and includes every such sample occurrence. Its true mass is therefore at least p−2δ=p/2. The pool bound implies dim W≥pd/2. Hence W is one of the generated candidates. Lift its basis to the ambient space and adjoin it to U.

<a id="page-19"></a>
<a id="section-19"></a>

## 19. Counting the search tree

*Complexity and a wider group version*

For d≥1 and 0<p≤1, $`t_{d}`$≤97d/p². There are at most $2^{97d/p^{2}}$ subsets to inspect in that pool. Give every child of rank gain j weight $B^{-j}$, where B=$`2^{200/p^{3}}`$. The sum of these weights is at most $`\sum_{d\ge 1} 2^{97d/p^{2}} B^{-pd/2}`$≤$`\sum_{d\ge 1} 2^{-3d}`$&lt;1/2. Omitting duplicate spans can only reduce the cost. There is a single pool at each d. This last fact prevents a factor for the number of bases from reappearing at every level.

With remaining rank R′, the local preparation and inspection of all subsets take $2^{O(R′/p^{2})}$ poly(N,r,1/p) time. This includes subsets below the threshold whose spans are discarded. Increase the constant in B if needed to absorb these local costs. The weight inequality and induction on R′ give total time $B^{r}$ poly(N,r,1/p). Here 1/p≤N for a simple graph, and the subspace preprocessing also fits within this bound. This proves the theorem on page [17](#page-17).

### When the ignored labels form a subgroup of a finite abelian group

The same method works in an explicit finite abelian group G, assuming the hidden independent set is exactly the preimage of some subgroup H. Use quotient G/U. For each nonidentity residual label x choose one prime ℓ dividing its order and map it to (ord(x)/ℓ)x, a nonzero vector in the ℓ-torsion space. Whenever x belongs to H/U its image also belongs to H/U. Some prime group of labels therefore has hidden image mass at least p.

Within each prime group peel bases over $`F_{\ell}`$ as on page [18](#page-18). A pool of dimension d has only $\ell^{d}$ linear forms. Approximate all probabilities that these forms vanish to within δ/2 using O((d log ℓ)/δ²) draws and exact binomial conditional expectations. For a uniform form in the annihilator of W, its probability of vanishing at x is one on W and 1/ℓ outside W. The affine rescaling to $`1_{W}`$ has slope ℓ/(ℓ−1)≤2. The candidate subgroup grows the order of U by at least $\ell^{pd/2}$. With a sufficiently large constant, the weighted cost sum is bounded by $`\sum_{\ell \ge 2,d\ge 1} \ell^{-3d}`$&lt;1/2. The same induction gives |G|<sup>O((Δ+1)³)</sup> poly(N) time. Group operations, subgroups, quotient tables, element orders and elementary-space bases may all be computed in polynomial time in |G|.

For a Boolean subset-sum encoder, the subgroup-preimage hypothesis holds if the group is reachable even after deleting any one input: an ignored bit then preserves the decoder under translation at every address. For general odd-order Boolean sums, an ignored bit can lack that global period. Page [16](#page-16) still gives exact recovery for a minimum support in this case, since opposite faces are translates.

<a id="page-20"></a>
<a id="section-20"></a>

## 20. Ternary sums and nonlinear address maps

*Further exact consequences*

The bounded-degree exact result applies to all Boolean subset-sum encoders into $`F_{3}^{r}`$, without a reachability condition. For the ignored inputs J let Σ(J) denote their subset sums. Every coefficient in the ternary field is 0, 1 or −1, so Σ(J)−Σ(J) equals the entire subspace H generated by their labels. Every sum in H is a difference between two choices of ignored bits.

Suppose the label of an active vertex v belongs to H. Take any input context B of other active vertices and choose X,Y⊆J with g(X)−g(Y)=g(v). Then B∪X and B∪{v}∪Y have equal addresses. Removing the ignored input bits from both gives F(B)=F(B∪{v}). This holds at every active context and hence on the entire Boolean cube, contradicting essentiality. Thus J is exactly the preimage of H, as required on page [19](#page-19).

The same argument applies to an arbitrary finite abelian group if the signed subset sums of J fill its generated subgroup. A sufficient public test is that each nonzero label g occurs at least floor(ord(g)/2) times, counting labels g and −g together. Equal labels have the same essential status by swapping bits. For opposite labels the substitution (x,y)↦(1−y,1−x) preserves the sum and likewise exchanges their essential status. The available signed coefficients then represent every residue modulo the order of g. For a general Boolean sum this can fail. In Z/4 with weights 1 and 2 and decoder zero on 0,1 and one on 2,3, weight 1 is ignored while weight 2 is essential.

### Vertices carrying subspaces

The basis argument also allows each vertex to carry a public subspace $`L_{v}`$ of a binary or prime-field vector space. Suppose J={v:$`L_{v}`$⊆H} is independent. At a trial U take A(U)={v:$`L_{v}`$⊆U}, and choose any nonzero representative in the quotient image of $`L_{v}`$ for each residual v. Every residual member of J supplies an element of H/U. The mass and rank argument applies with precisely the same bound. The actual choice of representative is public.

For example, let E(z,x)=z+h(x), where z supplies all binary mask bits and h can be nonlinear. A toggle of an x-coordinate adds one of its possible differences h(x)+h(x toggled). By varying z the toggle tests every address at each such difference. That coordinate is ignored precisely when the subspace spanned by all its differences lies in the period subspace of the decoder. For any h whose derivative spans can be computed in polynomial time, these are public labels. The archive verifies a masked nonlinear example. Over arbitrary nonlinear polynomial-range evaluators the general fixed-degree deterministic question persists.

### Every fixed group exponent

For bounded degree and polynomial address range the archive also proves additive loss O(log N log log N) in every finite abelian group of bounded exponent, without a multiplicity condition. Take the translation stabilizer of Σ(J)−Σ(J). Its physical labels are all ignored. A matroid packing argument and the additive-basis theorem bound the number of ignored labels outside that subgroup. The deterministic search on page [19](#page-19) then finds an independent set at least as large as its preimage. [Lev, Muzychuk and Pinchasi](https://arxiv.org/abs/0812.2613)

### Proof notes and reproducibility

The [replay guide](../replays/cover-recovery/README.md) describes the programs and their scope. The [verification transcript](../replays/cover-recovery/verification.md) records the finite checks.

- [Cover recovery and its ETH lower bound](../replays/cover-recovery/cover-recovery.md)
- [Closed-neighborhood recovery](../replays/cover-recovery/neighborhood-next/neighborhood.md)
- [The bounded-degree XOR search at every support size](../replays/cover-recovery/inverse/bounded-degree-next.md)
- [Basis packing and character sampling](../replays/cover-recovery/neighborhood-next/all-slack-audit.md)
- [Pooling nonlinear encoder examples](../replays/cover-recovery/nonlinear-next/arbitrary-encoder-pooling.md)
- [Commutative addresses and graph repair](../replays/cover-recovery/nonlinear-next/commutative-encoders.md)
- [The limitation of small fixed samples](../replays/cover-recovery/nonlinear-next/sparse-sampling-barrier.md)
- [Finite abelian groups and signed spans](../replays/cover-recovery/nonlinear-next/nonbinary-signed-spans.md)
- [The aperiodic stabilizer and exception bound](../replays/cover-recovery/nonlinear-next/aperiodic-stabilizer-followup.md)
- [Rank-one measurements and their scalar collapse](../replays/cover-recovery/bilinear-next/rank-one-and-scalar.md)
- [Ordinary gates for the index table](../replays/cover-recovery/bilinear-next/index-table-proof.md)
- [Bilinear gate bounds](../replays/cover-recovery/bilinear-next/bilinear-gate-bounds.md)
