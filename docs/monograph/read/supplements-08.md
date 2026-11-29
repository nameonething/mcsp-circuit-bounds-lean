[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-11-section-8"></a>

#### 8. Reassembling the support

*Ranks one and two*

##### Rank one

Choose B ⊆ X′ with v=h(B)−h(∅) nonzero. Remove B from the remaining coordinates. Define $`D_{j}`$=$`\partial_{B} C_{j}`$−$`C_{j}`$, using the zero restriction of the old $`C_{j}`$ for the second term. For T ⊆ X′ ∖ B, h(T ∪ B)−h(T) is a scalar multiple of v. Consequently $`D_{j}`$=$`Z^{j}`$\*$`v_{j}`$Q with the same array Q for all j. Its constant is one and it is supported on the remaining X coordinates.

At least two coordinates $`v_{j}`$,$`v_{k}`$ are nonzero because their sum with the third is zero. Both corresponding D arrays are units. Divide $`D_{k}`$ by $`D_{j}`$, then multiply by the inverse of the ratio's constant. The result is $Z^{k-j}$. The exponent is 1 or 2 modulo three. In the latter case square once to obtain Z. On the remaining universe return Z\*$`C_{0}`$ + $`C_{1}`$ + Z²\*$`C_{2}`$. This equals Z times the sum of the three hidden factors.

##### Rank two

Choose $`B_{1}`$,$`B_{2}`$ with independent differences from h(∅). Remove their union. In both differences $`D_{ij}`$=$`\partial_{B_{i}} C_{j}`$−$`C_{j}`$ all remaining test sets avoid that entire union. Other removed coordinates are zero in the respective term. This also covers overlapping witnesses. For i=1,2, the sum of $`D_{ij}`$\*$`Z^{-j}`$ over j is zero, since both slices of $`\sum H_{j}`$=$`U_{X′}`$ agree.

The determinant of the two columns j=1,2 has nonzero constant. Indeed the corresponding constant vectors before projection are independent in the sum-zero plane, and dropping column 0 identifies that plane with the full space of pairs. Solve the two equations with right-hand sides −$`D_{i0}`$ for $Z^{-1}$ and $Z^{-2}$ by the two-by-two determinant formula. The second unknown is Z. Return the same expression Z\*$`C_{0}`$ + $`C_{1}`$ + Z²\*$`C_{2}`$ on the reduced universe. All added anchors, including overlaps counted only once, are essential and can be restored to the listed support.

> These operations have fixed arity and use only a bounded number of formula nodes at each induction step. It remains to bound the number of coordinates in B, $`B_{1}`$ and $`B_{2}`$. An arbitrary coefficient slice without such a bound would leave an exponential search.

<a id="supplement-11-page-9"></a>
<a id="supplement-11-section-9"></a>

#### 9. A finite description of raw coefficients

*Bounding the sizes of witness sets*

For any circuit of surplus at most e under the singleton hypothesis, the numeric array μ admits a finite-state computation with at most P(e) states in a suitable order of its coordinates. At an unselected coordinate the transition is the identity. At a selected coordinate its transition may depend on the position. The order and transitions may depend on the hidden circuit. Only a uniform computable bound on the number of states is needed.

Mark every signal with at least two uses. There are h ≤ e marks, and the total number of their outgoing occurrences is h+$`e_{actual}`$ ≤ 2e. Cut all these occurrences into formal parameter leaves. The marked outputs and the final output now root h+1 trees. Private primary inputs belong to disjoint trees, and each occurs once. A marked primary has its own one-leaf tree. Normalize every signal at the input origin, including the formal parameters at their actual zero values.

In a tree with t parameter leaves, take their paths to the root. The resulting tree has t−1 binary junctions and at most 2t−1 chains, including a possible chain leading to the root. Each gate along a chain has a side subtree made entirely of private inputs. Trees with no parameter leaves are pure. There are at most 5e+1 objects consisting of pure trees and chains together. Empty chains are allowed.

Every leaf singleton of a pure tree or pure side subtree changes that subtree's output. Its only exit feeds the rest of the circuit. A failure to change would contradict singleton positivity of that input. The normalization argument on page [3](supplements-07.md#supplement-11-page-3) makes each of these subtrees an OR/XOR tree, with nonempty coefficients equal to ±1 modulo three.

##### What a chain remembers

Order the gates of a chain from its lower endpoint s toward its output. Write y for a normalized side input. The first gate has polynomial a s+y+γsy, where a ∈ {0,1} and γ ∈ $`F_{3}`$. The coefficient of y is one because every private singleton on that side must be transmitted. Every later gate has polynomial s+y−λsy with λ ∈ {1,2}. A singleton from the first side must pass each later gate, so both one-child inputs there are transmitted at the origin.

<a id="supplement-11-page-10"></a>
<a id="supplement-11-section-10"></a>

#### 10. Computing a coefficient without knowing its sign

*Finite-state proof continued*

With no side coordinate selected, a nonempty chain transfers s to a s. An empty chain transfers s unchanged. If a chain has selected coordinates, consider the coefficient indexed by its selections with s left symbolic. It is σ(1+κs), where σ=±1. When the first selected side is the first gate, κ=γ. If the first selected side is at a later gate i, κ=−$`a\lambda_{i}`$. Indeed the first selected side differentiates in y and supplies its nonzero subtree coefficient. Each later selected side multiplies the existing coefficient by −λ and its own subtree coefficient. Later unselected sides transmit it unchanged.

Thus the variable-dependent sign is common to both coefficients of 1+κs. Process each chain's side coordinates in input-to-output order, keeping only which κ occurred first or that no coordinate was selected. A pure tree needs just a presence bit. Its nonempty coefficient has a common sign and its unselected output is zero.

For precision on substitutions, at each branch track the target coefficients of both the constant polynomial 1 and the signal polynomial. These two numbers suffice to evaluate any affine function of the signal. At a binary junction the two branches have disjoint private inputs, so each polynomial term multiplies their scalar coefficients. If a branch has any selected input, its coefficient of the constant polynomial is zero. Factoring out its common sign at that stage is therefore valid for both numbers. Applying the chain transfer above to the pair proves the same property up to the root. Formal parameters are regarded as fixed bits during this computation.

Sum over all $2^{h}$ assignments to the marked normalized signals. In each term multiply the output tree's bit by one consistency indicator per marked tree. For a proposed bit b the indicator is its tree value or one minus that value. This product equals the original F after summation, since precisely the circuit-consistent assignment survives on each Boolean input. The tree input blocks are disjoint. Hence its target coefficient, after factoring a common sign for each active chain or pure tree, is determined by the retained types and the formal bits. The common signs are independent of these bits and factor out of the sum. Squaring removes them all.

Ignored coordinates and an empty mask can be tracked by two additional flags, using the prescribed μ(∅)=1. Group the private inputs by pure tree and by chain, ordering side blocks within each chain as above. Four states per object suffice, so P(e)=4·$`4^{5e+1}`$ is one bound. This computation proves existence of a short description of a numerical coefficient test. The public algorithm will never reconstruct the hidden order.

<a id="supplement-11-page-11"></a>
<a id="supplement-11-section-11"></a>

#### 11. Short witnesses for every repair

*Completing the induction*

Represent this finite-state computation over $`F_{3}`$ by a start vector, position-dependent transition matrices and a final linear functional. Deterministic states give basis vectors. At an ordinary unselected coordinate the matrix is the identity. Arrays given by bounded expressions in μ still have such a matrix representation in the same hidden order. Its dimension depends only on the expression size and P(e), with boundedly many forced positions for old anchors.

Addition and subtraction use direct sums. For a Hadamard product the selected transition on a tensor product is M ⊗ M′. For a disjoint convolution it is M ⊗ I + I ⊗ M′, assigning a selected position to exactly one factor. Unselected positions use the identity. A slice forces the selected transition at that position, while a zero restriction forces the unselected transition. When combining representations, a position already excluded as an anchor is processed as a fixed position on both sides, with the tensor product of their respective fixed transitions. This introduces no split at an excluded position. Scalar constant extraction is a scalar multiple of the test for the empty mask, which has two states. A scalar may depend on the true decoder. This argument bounds dimensions for any fixed numeric specialization.

Apply this construction to the three lifted components before the new rank witnesses are chosen. Use their direct sum, of some bounded dimension d, to output all three coefficients together. On a subset B of the surviving X coordinates these coefficients equal h(B). There are at most $3^{d}$ possible state vectors. Between any two previously forced coordinate positions, if the run repeats a state across a segment containing selected coordinates, those selections can all be deleted. The unselected ordinary matrices are identities, so the suffix produces exactly the same output. The argument allows different matrices at different selected positions.

With a previously forced positions, any attained h(B) thus has a representative B in the same X coordinates of size at most (a+1)$`3^{d}`$. Choose such a representative for each witness in ranks one and two. Their difference vectors remain unchanged. Rank two permits the two representatives to overlap.

This gives effective bounds. Start at e=0 with one formula node and zero anchors. At e take the largest triple-formula size obtained by replacing each inner operation by its finite rule on page [7](supplements-07.md#supplement-11-page-7). Compute a dimension bound by direct sums and tensor products starting at P(e), combining the three final components by direct sum. Increase the previous anchor bound by one pivot and twice the short-witness bound. Increase the size bound by the largest fixed rank-case calculation, expanding any repeated subtree. Maximizing also over all smaller cases gives L(e), K(e). All maxima are finite over explicitly bounded syntax. This closes the induction from page [6](supplements-07.md#supplement-11-page-6).

<a id="supplement-11-page-12"></a>
<a id="supplement-11-section-12"></a>

#### 12. Listing supports with the public evaluator

*The reconstruction algorithm*

Enumerate anchors and their roles up to L(e), then every allowed expression of size at most K(e) on those anchors. Enumerate restrictions with their domains so that every product combines arrays on the same remaining coordinates. All branch and component choices are tried. Expand every inverse by the polynomial rule even on incorrect guesses. The right expression is included. Each guessed row is a polynomial of degree at most some d(e) in decoder labels over $`F_{3}`$. Reduce positive powers of a Boolean label to the first power. Let Q be the larger of two and the number of squarefree monomials of degree at most d(e) in M labels, including the constant.

Build a binary partition tree of the unanchored coordinates. Begin each one-coordinate block with both subsets. At an internal block form all unions of two retained child candidates. The k candidates are distinct and k ≤ Q². We next construct k separating tests T, downward closed, with independent point-evaluation vectors over $`F_{3}`$. Write candidates as binary strings. Split them by the last coordinate and project both parts. Recurse on their union U and intersection I. Use all tests for U and all tests for I with the last coordinate adjoined. An empty family of points gives no tests, and a sole point in dimension zero gives the empty test.

The recursion respects inclusion of point sets, so the tests for I lie among those for U. This implies downward closure, and |U|+|I|=k proves the test count. A vanishing linear combination is p+$`x_{last}`$q. Subtract values on paired projections to get q=0 on I, forcing its coefficients to vanish by induction. Then p vanishes on U, and likewise all its coefficients vanish. Evaluation is therefore nonsingular. Downward closure also gives $2^{|T|}$ ≤ k for each test. Total point-set cardinality per recursion depth is k.

For these k tests, construct a matrix with the known polynomial coefficients of the candidate expression in each row. Keep a candidate Y precisely when its incidence vector (1[T ⊆ Y]) lies in the matrix's column space. These incidence vectors are independent, so at most Q candidates survive. For the right guessed expression the evaluation at the true decoder supplies this vector for the true trace at every merge. At the root restore the guessed anchors. A block with no coordinates contributes just the empty trace.

Each formula node requires at most a constant number of field operations per split of a submask or one slice. A bounded formula therefore takes $2^{Oₑ(|T|+L(e))}$ times a polynomial in M with exponent depending on e. All probes use explicit subsets. Index new addresses when encountered and store only observed monomials. Enumeration of coordinates costs at most $N^{O(L(e))}$. This proves Theorem 1.

<a id="supplement-11-page-13"></a>
<a id="supplement-11-section-13"></a>

#### 13. Recovering a cover near the gate threshold

*Consequences for the graph instance*

Any fitting support S covers H. Otherwise an edge entirely outside S has the same value as the origin. Thus τ ≤ |S| ≤ g+1. In a fitting circuit with g ≤ τ−1+k both its surplus above |S|−1 and the support slack |S|−τ are at most k.

Let B contain exactly the essential vertices with zero singleton. No vertex of B has a neighbor outside S, since ignoring that neighbor on their edge would give a positive singleton. In H[B] greedy selection finds an independent I of at least |B|/(Δ+1) vertices. Removing I from S still covers H, so |B| ≤ (Δ+1)(|S|−τ). Enumerate all guesses within this bound using k in place of |S|−τ.

For the correct guess, restrict the public E by setting B to zero. Every remaining essential vertex stays essential by its unchanged positive singleton. The circuit surplus cannot grow under this restriction. In the undirected input–gate graph, delete edges of fixed inputs, propagate constants, contract the surviving input edge of any unary gate and prune dead subgraphs. These operations produce a graph minor and cannot increase cycle rank. Negations can again be absorbed. The remaining live circuit on S ∖ B thus has surplus at most k, or has constant output. Apply Theorem 1, restore B, and keep the smallest listed set that covers every original edge. Its size is at most |S| ≤ g+1.

##### Double subdivisions of cubic graphs

If G is cubic on n vertices and H replaces every edge by a three-edge path, N=4n and τ(H)=3n/2+τ(G). A core cover extends with one internal vertex per path. Conversely, on any path whose two core endpoints are unselected both internal vertices are compulsory; every other path still requires at least one internal vertex. From an H-cover add an endpoint of every uncovered core edge. The result is a G-cover of size at most the H-cover size minus 3n/2. A fixed additive loss at the wide gate threshold therefore transfers to the core. If a writer depends on a threshold, try each relevant integer threshold and verify the resulting covers.

The monograph already rules out a uniform polynomial-range writer with sublinear overhead on this graph family under P ≠ NP, using grouped SAT instances. The result here recovers a cover on an individual supplied instance and evaluator. It can be used even if that evaluator has no guarantee on other graphs.

> The theorem is instance-wise and deterministic. It requires polynomially many public addresses for a polynomial running time in N. The exponent can grow very quickly with the allowed surplus. The proof yields no range-independent coefficient for circuits with a linear number of extra gates.

<a id="supplement-11-page-14"></a>
<a id="supplement-11-section-14"></a>

#### 14. Why the list exponent must grow

*An output-size lower bound*

There is no algorithm that explicitly lists all promised supports in time f(e)$`(N+M)^{C}`$ for a universal C, even when E is linear over the two-element field. This lower bound follows from the number of different supports compatible with one fixed E. Finding one verified cover has a different output requirement.

Fix q ≥ 1 and let r ≥ q grow. There is one input bit $`x_{v}`$ for every nonzero vector v of $`F_{2}^{r}`$. Thus N=$`2^{r}`$−1 and M=N+1. Define E(x) to be the sum, in the binary vector space, of the vectors whose input bit is one. For every codimension-q subspace K, let the decoder return 1 exactly outside K. Its essential support $`S_{K}`$ is precisely the set of vectors outside K. Each such input changes the output at its singleton, and translating an address by any member of K preserves the output everywhere.

Choose a linear quotient with kernel K. There are t=$`2^{q}`$−1 nonzero quotient classes β. Compute the parity $`p_{\beta}`$ of the input bits in each of them, using |$`S_{K}`$|−t gates in total. From these t bits compute the q syndrome bits and OR them. The number A(q) of XORs needed by the following recursion starts at A(1)=0. To compute the last syndrome bit, XOR all $2^{q-1}$ values whose last index bit is one. For each nonzero prefix γ of length q−1, form $`p_{\gamma 0}`$ XOR $`p_{\gamma 1}`$ and recurse on the lower syndromes. These two steps cost 2($`2^{q-1}`$−1) before the recursion. Hence A(q)=$`2^{q+1}`$−2q−2. Adding q−1 final ORs gives a surplus of at most e(q)=$`2^{q}`$−q−1.

There are exactly $`\prod_{i=0,\ldots ,q-1}`$ ($`2^{r}`$−$`2^{i}`$)/($`2^{q}`$−$`2^{i}`$) such kernels, by counting ordered independent bases of their annihilators. For fixed q this is $`\Theta_{q}`$($M^{q}$). Distinct kernels have distinct supports. Taking q larger than C proves the time lower bound already for fixed e(q), since the input sizes N and M grow together.

> At surplus one, q=2 gives (M−1)(M−2)/6 distinct supports from one encoder. Along with page [4](supplements-07.md#supplement-11-page-4), this makes the worst-case order quadratic.

##### The largest possible list with unrestricted surplus

Choose one coordinate per distinct singleton address other than E(∅). Every promised support is determined by its trace on these at most M−1 coordinates. If b of them are shattered by the support family, for each i among the b there is a decoder whose restricted function on their subcube is precisely $`x_{i}`$. Its other b−1 coordinates are ignored, and its singleton at i is positive. These decoders distinguish all $2^{b}$ strings, so b ≤ $`\log_{2}`$M. The usual VC counting bound gives at most the sum of binom(M−1,j) for j ≤ floor($`\log_{2}`$M). It follows by splitting on one coordinate as on page [12](#supplement-11-page-12). The union of the projected slices keeps the dimension bound and the intersection loses at least one.

Conversely take q=floor(r/2) above. Even the complements of one fixed q-dimensional subspace on page [15](#supplement-11-page-15) give $2^{q(r-q)}$ supports. Thus with unrestricted surplus the worst possible number of singleton-positive supports is $2^{\Theta ((\log  M)^{2})}$. The upper argument specializes the wide-encoder VC observation to singleton address classes. The subspace family supplies the matching order in the exponent.

<a id="supplement-11-page-15"></a>
<a id="supplement-11-section-15"></a>

#### 15. The examples have the exact claimed surplus

*A code bound and minimum covers*

On page [14](#supplement-11-page-14) the upper construction uses surplus e(q)=$`2^{q}`$−q−1. Every circuit for the same hidden function needs this much surplus. Select one input from each of the t=$`2^{q}`$−1 nonzero quotient classes and pin every other input to zero. Surplus cannot increase by the graph-minor argument on page [13](#supplement-11-page-13). The surviving t inputs have distinct nonzero syndrome columns spanning q dimensions. The zero inputs of their function form a binary code of dimension t−q and minimum distance at least three whenever it has two words. A word of weight one or two cannot sum to zero.

##### The elementary code lower bound

Cut all h shared signals of a minimum live circuit as on page [9](#supplement-11-page-9). For each proposed assignment to these h bits, impose consistency at all marked outputs and impose the desired output value at the final tree. These conditions concern disjoint sets of private variables, so the surviving inputs form a Cartesian product of levels of read-once trees with formal bits fixed. There are at most $2^{h}$ such products, and h is at most the circuit surplus.

Any Boolean level of a read-once tree containing two or more assignments contains a pair at distance at most two. Induct on the tree. The root level is a union of products of two child levels. If a product has several assignments, use the induction hypothesis in one child and hold the other fixed. Otherwise take two distinct singleton products. In each child whose output value differs, both complementary levels are singletons, so that child has only one private Boolean variable. The two products consequently give words differing in at most two coordinates. The leaf and empty-variable cases are immediate.

Thus each Cartesian product inside a distance-three code contains at most one word. Our restricted function has $2^{t-q}$ zero inputs, forcing h ≥ t−q. This proves the lower bound e(q), including the trivial case t=q. The same argument applies to an arbitrary linear encoder followed by a nonzero syndrome test. If the quotient columns have rank q and realize t distinct nonzero column values, its surplus is at least t−q.

For the page [14](#supplement-11-page-14) encoder this classifies every admissible decoder. A variable indexed by v is ignored precisely when translation by v preserves d on every address, since E is surjective and flipping that input translates its address. Such periods form a subspace K. Its members have d(v)=d(0)=0. Every other v has positive singleton, hence d(v)=1. Thus the exact support count is one for the zero decoder plus the subspace counts on page [14](#supplement-11-page-14) summed over all q ≥ 1 with q ≤ r and e(q) ≤ e.

##### All the listed supports can be minimum covers

Add the unused coordinate v=0 and fix a q-dimensional subspace L. Put a clique on each coset of L. For any complementary K, each clique contains exactly one member of K, and every edge address is a nonzero element of L. Thus $`S_{K}`$ is a minimum cover and its decoder fits every edge. There are $2^{q(r-q)}$ complements, the graphs of all linear maps from a fixed complement into L. Here Δ=$`2^{q}`$−1 is fixed for each q. Returning a single minimum cover for this graph is easy.

<a id="supplement-11-page-16"></a>
<a id="supplement-11-section-16"></a>

#### 16. A quasipolynomial list without a gate bound

*Local consistency of singleton labels*

Suppose all essential singletons are positive, allowing unlimited gate surplus. The counting order on page [14](#supplement-11-page-14) also gives the order of a deterministic listing algorithm, up to constants in the exponent and polynomial input-processing time. Let D=floor($`\log_{2}`$M), and form the set of at most M−1 representative coordinates used on page [14](#supplement-11-page-14). All coordinates sharing the origin's address are ignored under this hypothesis.

For any set B of coordinates define a public family $`C_{B}`$ of feasible patterns. A ⊆ B belongs if it is possible to label the observed addresses of the B-subcube so the outcome is zero when the input subset misses A, and one when it meets A in precisely one coordinate. There is no condition with two or more hits. Enumerate the subcube and check for opposing labels at the same address. All patterns can be found in $2^{O(|B|)}$ evaluator and arithmetic operations up to polynomial overhead. Projections of feasible patterns remain feasible.

List the representatives in any order. Starting from the empty trace, extend each retained prefix by zero or one at the new coordinate. Keep a proposed prefix Y only if Y ∩ B belongs to $`C_{B}`$ for every subset B of the prefix of size at most D+1. Only new sets involving the added coordinate need testing. The true prefix always passes. No set of size D+1 can be shattered by the resulting list. Otherwise every pattern on that set is feasible, and the feasible one-coordinate patterns distinguish its entire subcube as on page [14](#supplement-11-page-14). Restoring the whole class for every positive singleton address gives the desired support list.

The VC counting bound limits each retained prefix list to $M^{O(1+D)}$ candidates. The number of tests per candidate is at most $M^{O(1+D)}$, each on at most D+1 coordinates. Thus the procedure costs poly(N) times $2^{O((1+\log  M)^{2})}$. The family of subspaces on page [14](#supplement-11-page-14) requires $2^{\Omega ((\log  M)^{2})}$ outputs. This is an output-size obstruction even with linear E.

##### Partial information when essential singletons can be zero

For an arbitrary fitting decoder, let P be the positive singletons, J the ignored coordinates, and U=P ∪ J. On any B ⊆ U, the true positive pattern P ∩ B lies in $`C_{B}`$. Coordinates outside U may be essential despite having zero singleton. The next argument builds one classifier correct on U. Its behavior elsewhere can be arbitrary. This allows an exact cover-size guarantee with no maximum-degree assumption.

<a id="supplement-11-page-17"></a>
<a id="supplement-11-section-17"></a>

#### 17. Cover recovery with no additive loss

*Boosting public local predictions*

For every B, $`C_{B}`$ has VC dimension at most D by projection and the subcube argument. Join patterns differing at one coordinate. Each subfamily has at most D times its cardinality in edges. Split by the last bit and project to union V and intersection I. Horizontal edges are bounded by the edge counts of V and I, with |I| vertical edges. Their VC dimensions are at most D and D−1, giving at most D|V|+(D−1)|I|+|I| edges by induction. Remove minimum-degree vertices, directing remaining edges outward and resolving ties publicly. The maximum outdegree is at most 2D. We apply one-inclusion prediction and the established partial-concept disambiguation bound to these computable local families. [Haussler, Littlestone and Warmuth](https://doi.org/10.1006/inco.1994.1097) · [Alon, Hanneke, Holzman and Moran, Theorem 12 and Lemma 37](https://web.math.princeton.edu/~nalon/PDFS/PCC.pdf)

Given up to m=max(1,8D) labeled training coordinates, predict a new coordinate v using $`C_{B}`$ on the training coordinates together with v. With one extension choose it, with two choose the head of their oriented edge, and with none return zero. Repeated coordinates receive their training label. Enumerate all such training sets and binary labels. The resulting pool of deterministic classifiers has size $(2N)^{O(1+D)}$.

For any distribution on U, draw m+1 coordinates independently and use the true labels. Condition on their unordered multiset. Holding out a repeated value makes no error. On the distinct set B its true trace is feasible. Each erroneous held-out singleton occurrence corresponds to an outgoing edge of that trace in the same public orientation. Thus the average leave-one-out error is at most 2D/(m+1), and some classifier in the pool has distributional error at most one quarter. This random experiment proves existence inside a deterministic enumeration.

Start all weights on U at one. Repeatedly choose a classifier with weighted error at most one quarter and double each mistaken weight. Total weight after t choices is at most |U|$`(5/4)^{t}`$. A point misclassified at least half the time would have weight at least $2^{t/2}$. Take t=10 ceil(ln(N+1)) to make this impossible. Enumerating every t-tuple from the pool includes this majority, without knowing U or its weights. The empty-U case uses any classifier.

For the correct majority, its positive set Q satisfies P ⊆ Q ⊆ S. Every neighbor of an ignored vertex is in P, by the edge prescription. Therefore an uncovered edge has both ends in S. Add both ends of every uncovered edge to Q, and return the smallest verified cover over all tuples. Its size is at most |S| at any gate surplus. Time is $(2N)^{O((1+\log  M)\log (N+1))}$ up to polynomial input costs. This is deterministic quasipolynomial time for polynomial M. It leaves the unrestricted polynomial-time question open.

<a id="supplement-11-page-18"></a>
<a id="supplement-11-section-18"></a>

#### 18. Two finite examples and the checks

*What the implementation verifies*

In $`K_{3,4}`$ let the three-vertex side be x,y,z and let the four other coordinates be ignored. Give E four addresses, obtained by an arbitrary renaming of (x XOR y, x XOR z). The hidden decoder outputs the OR of those bits. Every edge example is positive. The three-vertex side is the unique minimum cover. Its decoded function has three gates, all three singletons positive and a vanishing cubic coefficient. Indeed the opposite cube points 000 and 111 have value zero, and the other six have value one.

In the supplied end-to-end run the public read-once list contains the seven proper subsets of this side and misses its full support. Thus none of its entries covers $`K_{3,4}`$. The corrected run receives the same addresses, all graph edges and the coordinate set. It returns the unique three-vertex cover.

In $`K_{6,7}`$ put W=$`x_{0}`$ XOR $`x_{1}`$, P=$`x_{3}`$ XOR $`x_{4}`$, and Q=$`x_{2}`$ XOR $`x_{5}`$. Publish four opaque addresses for (W XOR P, W XOR Q) and decode by OR. This network has six gates and reuses an internal signal. The read-once list misses every cover and tests {1,2,4}. At w=1 and B={2,4}, the uncorrected anchored row for {0,3,5} is zero. The repair changes it to one. The corrected public list retains the remaining support {0,3,5}, and the algorithm returns the unique six-vertex cover.

##### Verification boundary

The package contains a decoder-free implementation of the one-extra-gate algorithm, independent checks of its symbolic rows and interpolation tests, and controls for the general algebraic induction. The proof on pages [6](supplements-07.md#supplement-11-page-6)–[12](#supplement-11-page-12) gives the algorithm for arbitrary fixed e. Exhaustively searching these formula bounds would be impractical even at small e. Pages [16](#supplement-11-page-16)–[17](#supplement-11-page-17) give the asymptotic running times for the unrestricted algorithms.

The independent checks include 7,136 small one-surplus circuits, 5,480 symbolic correction-row specializations, all 6,561 maps from four masks to the nine-point affine plane, and a nine-input Boolean example with nested corrections of ranks one, two and one. The finite-state control compared 130,992 coefficient masks across 1,320 seeded circuits of surplus zero through five. The short-witness lemma and the asymptotic runtime rely on the proofs on pages [9](#supplement-11-page-9)–[12](#supplement-11-page-12).

<a id="supplement-11-page-19"></a>
<a id="supplement-11-section-19"></a>

#### 19. Cubic graphs and the ordinary MCSP question

*Companion results and open boundaries*

##### A smaller gate overhead when odd cycles are long

The independent-set construction in the archive gives a deterministic one-bit writer using at most τ(H)−1+cN gates for a double subdivision H of a connected cubic core. The attained c is at most 0.0157850 when the core has odd girth at least 19, 0.0144520 at odd girth 43, and 0.0140599 at odd girth 203. Short even cycles are allowed. For arbitrary connected cubic cores the same two previous approximation guarantees with a smaller fixed slack give 0.0164809. These decimals are rounded upward.

The construction gives vertices correlated Gaussian scores from signed distance profiles. An edge with no nearby equidistant vertex has sufficiently negative correlation, including in graphs with short even cycles. Orthant probabilities bound the independent set of strict local maxima. Fixed-radius discretization and conditional expectation make the writer deterministic. The conversion to the displayed overheads also uses the published cubic Max Cut analysis and its numerical optimization. The limiting tree density already appears in the work of Csóka and coauthors. [Gaussian independent sets on the cubic tree](https://arxiv.org/abs/1305.3977) · [Halperin, Livnat and Zwick on cubic Max Cut](https://www.cs.tau.ac.il/~zwick/papers/cubic-MAXCUT-SODA.pdf)

There is also a positive conditional lower bound for each fixed odd-girth promise. Subdivide each original edge with 2s vertices, take two copies, and connect the internal vertices across copies in adjacent pairs to restore degree three. This keeps the new odd girth, doubles the independence number of the subdivision and allows an approximate solution to be projected back. The archive gives the lower coefficient $`\delta_{3}`$/[8(1+3s)] for the promise of odd girth at least 3(2s+1) under P ≠ NP. [The cubic independent-set gap, proof of Theorem 3.6](https://pure.port.ac.uk/ws/portalfiles/portal/1741272/siam_final.pdf)

##### The 14-input cubic benchmark

For the monograph's two explicit benchmark tables, the certified common circuit size remains in [25,84]. If a 25-gate circuit exists, at least 76 of the 97 previously surviving nonlinear first-gate signatures would force the first gate to have one direct consumer. At least 64 would force an additional XOR or XNOR at one of its primary inputs. The companion proves these counts from the monograph's printed cofactor bounds and tests the gate lemmas on small minimum circuits. The original 14-input tables were unavailable for a fresh replay of those bounds.

##### The central reduction

Ordinary MCSP asks whether a complete truth table has a circuit of size at most a supplied threshold. The graph theorem here starts from a wide encoder and the existence of a fitting decoded function. Turning general SAT instances into a single ordinary table while preserving the required YES/NO circuit gap remains open. Recent conditional results for implicit MCSP use different input representations and reduction guarantees. [Goldberg, Juvekar and Kabanets](https://eccc.weizmann.ac.il/report/2026/091/)

##### Proof notes and reproducibility

The [replay guide](../../../research/replays/hidden-support/README.md) describes the programs and their scope. The [verification transcript](../../../research/replays/hidden-support/verification.md) records the finite checks.

- [The full fixed-surplus proof](../../../research/replays/hidden-support/fixed-surplus-extraction.md)
- [Finite gluing in characteristic three](../../../research/replays/hidden-support/surplus-gluing-checks/README.md)
- [Independent one-extra-gate tests](../../../research/replays/hidden-support/one-extra-checks/README.md)
- [Odd-girth bounds for the cubic writer](../../../research/replays/hidden-support/cubic-coefficient-next/cubic-odd-girth.md)
- [An odd-girth gap at the hard boundary](../../../research/replays/hidden-support/cubic-coefficient-next/odd-girth-gap.md)
- [Primary readers in the cubic benchmark](../../../research/replays/hidden-support/cubic-benchmark-next/cubic-primary-readers.md)
- [The ordinary many-one reduction question](../../../research/replays/hidden-support/one-extra-wire/ordinary-questions.md)

<a id="supplement-12"></a>

### 10.12  When can a hidden circuit reveal a minimum cover?

[Standalone Markdown edition](../../../research/reports/Recovering-covers-from-compressed-circuit-inputs.md)



#### Contents

- [1. Main results](#supplement-12-section-1)
- [2. The public input and the hidden guarantee](#supplement-12-section-2)
- [3. A graph of affine assignments](#supplement-12-section-3)
- [4. Every full transversal is affine](#supplement-12-section-4)
- [5. Paying for the gates in the decoder](#supplement-12-section-5)
- [6. A sparse consistency graph](#supplement-12-section-6)
- [7. A decoder with two small syndromes](#supplement-12-section-7)
- [8. Why a slowly growing allowance is enough](supplements-09.md#supplement-12-section-8)
- [9. Recovering a minimum cover at bounded degree](supplements-09.md#supplement-12-section-9)
- [10. Allowing εN extra vertices](supplements-09.md#supplement-12-section-10)
- [11. Making the nonlinear prediction deterministic](supplements-09.md#supplement-12-section-11)
- [12. What extra algebra makes computable](supplements-09.md#supplement-12-section-12)
- [13. An NP-complete measurement problem](supplements-09.md#supplement-12-section-13)
- [14. A cheap scalar circuit survives on NO](supplements-09.md#supplement-12-section-14)
- [15. Which question remains for ordinary MCSP?](supplements-09.md#supplement-12-section-15)
- [16. Using local neighborhoods with imperfect labels](supplements-09.md#supplement-12-section-16)
- [17. Exact recovery at every support size](supplements-09.md#supplement-12-section-17)
- [18. Separating the labels by basis size](supplements-09.md#supplement-12-section-18)
- [19. Counting the search tree](supplements-09.md#supplement-12-section-19)
- [20. Ternary sums and nonlinear address maps](supplements-09.md#supplement-12-section-20)

<a id="supplement-12-page-1"></a>
<a id="supplement-12-section-1"></a>

#### 1. Main results

*Levin–MCSP research notes*

> Assuming the Exponential Time Hypothesis, exact recovery of even one cover generally takes quasipolynomial time. The lower bound already holds with a public XOR encoder whose address range is at most the number of vertices. With bounded graph degree, the same class of encoders admits a deterministic polynomial-time algorithm at every hidden support size and every gate count.

The question arises when a graph supplies positive examples for an unknown circuit. The circuit must depend on at least one endpoint of every edge. If a public compression of its inputs is available, how efficiently can we use that information to find a cover as small as its essential support?

##### Three boundaries

For arbitrary degree, a reduction from 3-SAT rules out time $2^{o((\log  N)^{2})}$ on N vertices. In a singleton-positive promise class this matches the exponent of the previous deterministic upper bound. A second reduction proves that any allowance tending to infinity on both degree and the excess gate count already precludes one polynomial-time algorithm under ETH.

For fixed degree Δ and XOR addresses of r bits, a closed-neighborhood search with $(\Delta +1)^{r}$ leaves suffices when the support is minimum. For every support, a different algorithm groups the remaining labels into bases. It runs in $2^{O((\Delta +1)^{3}r)}$ poly(N). The proof on pages [17](supplements-09.md#supplement-12-page-17)–[19](supplements-09.md#supplement-12-page-19) works without knowing the decoder, the support size or the optimum.

For arbitrary nonlinear encoders, allowing an additive εN gives deterministic polynomial time whenever the number M of addresses is at most $2^{O(\surd \log  N)}$. A randomized polynomial-time algorithm achieves the same allowance for every polynomial M, at every graph degree. Pages [10](supplements-09.md#supplement-12-page-10)–[12](supplements-09.md#supplement-12-page-12) describe the predictors and what can be derandomized.

##### Connection with ordinary MCSP

A separate construction gives NP-complete rank-one feasibility on two-coordinate bilinear measurements with one positive example. On exactly those measurements, a supplied three-gate scalar circuit is already optimal in both cases. This identifies the point at which a natural attempt to use ordinary gate count loses the SAT answer.

<a id="supplement-12-page-2"></a>
<a id="supplement-12-section-2"></a>

#### 2. The public input and the hidden guarantee

*Model and results*

Let G=(V,D) be a simple graph on N vertices. Write τ for its minimum vertex-cover size, α=N−τ for its maximum independent-set size, and Δ for its maximum degree. A public evaluator E maps subsets of V to at most M addresses. We count evaluator calls and ordinary processing. The explicit evaluators used for hardness take polynomial time per call. The decoder d is hidden.

An eligible function F=d∘E satisfies F(∅)=0 and F({u,v})=1 on every edge. Its support S consists of the coordinates on which it is essential on the entire Boolean cube. Write J=V∖S. Then J is independent. Indeed if both coordinates were ignored, their edge would have the same output as the empty set. If j∈J and jv is an edge, then F({v})=1. The positive singletons P therefore satisfy P⊆S and contain every neighbor of J.

A gate computes any Boolean function of two bits. Constants, complements on wires and fanout are free. For nonconstant F, write g for its minimum number of gates, e=g−|S|+1 for its surplus, and k=g−τ+1 for its excess over the graph lower bound. A live connected circuit needs at least |S|−1 gates. Thus k=e+(|S|−τ).

##### Two output specifications

The stronger size guarantee asks for any verified cover of size at most |S|. A circuit-size guarantee allows g+1 vertices. Neither output has to name the actual hidden support. If a gate cap is part of the input it may be supplied as a public upper bound, with its corresponding size guarantee. The reductions give computable separating thresholds even in this formulation.

The lower bounds below concern deterministic worst-case computation under ETH. A promised running time and witness guarantee suffice on YES instances. Clock the algorithm at its promised bound and check the returned cover and size on every instance. On the constructed NO instances a cover below the decision threshold does not exist. Mere difficulty listing all decoders would not establish this conclusion for one cover.

For ordinary MCSP the input instead contains the complete truth table of a Boolean function and one gate threshold. If E takes N indicator inputs, printing the full cube takes $2^{N}$ bits. The reductions here leave that cube implicit and give a polynomial-time rule for E.

<a id="supplement-12-page-3"></a>
<a id="supplement-12-section-3"></a>

#### 3. A graph of affine assignments

*The cubelike reduction*

Start with a 3-CNF formula on m variables. Split it into q=ceil(m/b) blocks of b bits, padding unused bits. Take b=ceil(√m), increasing it by a fixed constant for the smallest inputs if needed. Let L be the field of order $2^{b}$, with a fixed binary basis, and choose distinct points $`t_{1}`$,…,$`t_{q}`$ in L. This is possible since q≤$`2^{b}`$. An irreducible degree-b polynomial can be found by exhaustive search and trial division in $2^{O(b)}$ time.

The graph vertices are the elements of the additive group A=$`F_{2}^{q}`$ × L³. Its order n is $2^{q+3b}$. A block value s is encoded for block i by $`c_{i}`$(s)=(s,$`t_{i}`$s,$`t_{i}`$²s). Write $`C_{i}`$ for this line. Any collection of at most three distinct lines is a direct sum. The corresponding Vandermonde minor has nonzero determinant. Consequently the sum of up to three specified columns determines their values.

Connect two distinct vertices when their difference is forbidden. For a horizontal vector $`e_{I}`$=$`\sum_{i\in I} e_{i}`$, prescribe vertical differences as follows. The graph is undirected since each group element is its own inverse.

##### Allowed differences

At zero horizontal displacement allow only zero vertical displacement. At each one- or two-block direction allow precisely the sums of the corresponding $`c_{i}`$($`s_{i}`$) satisfying all clauses whose set of blocks is exactly I. If this collection of clauses is empty the linear restriction on the sum still applies.

At a three-block direction touched by a clause, use the same rule. At every other nonzero direction allow every vertical displacement. A clause with several variables in one block is tested by decoding those bits of the same field element. Empty clauses and constant source instances can be settled directly. Every difference test uses only the formula and elementary field operations. Even writing all adjacencies takes $n^{O(1)}$ poly(m) time.

##### Why use the vertical fibers?

All distinct vertices with the same horizontal coordinate are adjacent. Every independent set therefore has size at most $2^{q}$. Equality forces the choice of exactly one value over every horizontal coordinate. That global consistency condition supplies soundness against arbitrary proposed covers.

<a id="supplement-12-page-4"></a>
<a id="supplement-12-section-4"></a>

#### 4. Every full transversal is affine

*Completeness and soundness*

Write a full independent transversal as (x,f(x)) for every x∈$`F_{2}^{q}`$. The unit-direction constraints give $`\Delta_{i}`$f(x)=f(x)+f(x+$`e_{i}`$)∈$`C_{i}`$. For i≠j the mixed difference $`\Delta_{j} \Delta_{i}`$f belongs to $`C_{i}`$. Commuting the two differences puts it also in $`C_{j}`$. Their intersection is zero. The i-difference is unchanged along i as well, since the group has characteristic two. It is therefore constant throughout the cube.

Write that constant as $`c_{i}`$($`s_{i}`$). Telescoping on a path from zero gives f(x)=f(0)+$`\sum_{i} x_{i} c_{i}`$($`s_{i}`$). At every clause direction the allowed differences force precisely these block values to satisfy the clause, by uniqueness of the short direct-sum representation. This yields one satisfying assignment. Conversely any satisfying assignment defines a linear f with f(0)=0, and its graph K avoids every forbidden difference. Hence α=$`2^{q}`$ exactly on YES.

##### The public unary labels and the promised decoder

Label a vertex by its element of A, and let E(X) be the sum of its vertex labels. This uses n addresses. On YES, take d(a)=1[a∉K]. It fits every edge because its difference lies outside K. A variable is essential exactly when its label is outside K. Those variables are singleton-positive and form a minimum cover of size n−$`2^{q}`$. On NO every cover has size at least n−$`2^{q}`$+1. The decoder testing a nonzero address still fits all the edge examples.

This gives a uniform reduction to a single-cover algorithm. Compute the graph and the evaluator, run the algorithm, and check whether its output covers the edges with at most n−$`2^{q}`$ vertices. A time bound $2^{o((\log  n)^{2})}$ gives a $2^{o(m)}$ algorithm for 3-SAT. Construction time is $2^{O(\surd m)}$ times a polynomial in the source length. Duplicate clauses can be discarded so that length is polynomial in m.

For singleton-positive supports the earlier deterministic listing algorithm costs poly(N) $2^{O((1+\log  M)^{2})}$, including list verification for this use. The new NO argument applies even to an algorithm returning only its best cover. Graph-only hardness of computing clique number for cubelike graphs was established by Godsil and Rooney. The feature used here is the linear maximum independent set on YES together with the compact decoder and the quantitative ETH gap. [Godsil and Rooney](https://arxiv.org/abs/1502.00965)

<a id="supplement-12-page-5"></a>
<a id="supplement-12-section-5"></a>

#### 5. Paying for the gates in the decoder

*Amplification and a robustness check*

For the graph of a linear f into L³, the syndrome is y+f(x), an element of a p=3b dimensional binary space. Pool primary inputs with identical nonzero syndromes by parity. On one representative of each nonzero p-bit column, the test for a nonzero sum has a circuit with surplus $`h_{p}`$=$`2^{p}`$−p−1.

To see the count, pair columns v and v+$`e_{p}`$ for the $`2^{p-1}`$−1 nonzero low parts v. XOR each pair for the low syndrome and use $`2^{p-1}`$−1 further XORs for the parity of all inputs in the high half. Recurse on the low parts, then OR the high bit into the answer. The total on $`2^{p}`$−1 inputs is 2($`2^{p}`$−1)−p−1. Duplicate columns add one gate per extra primary. Missing types can be pinned to zero. Pinning each formerly essential input removes at least one live reader, so it cannot increase surplus here.

Take $`h_{p}`$+1 copies with identical labels and put a bridge between successive copies using two fixed, distinct, nonzero vertical labels. Both endpoints are outside every linear graph K and their difference is outside it. The base graph is connected. The vertical nonzero steps generate the vertical space, and in every unit horizontal direction some vertical steps are forbidden. Thus the forbidden steps generate the quotient as well. The bridges give a connected graph on N vertices, with log N=O(√m) and M≤N.

Set B=($`h_{p}`$+1)(n−$`2^{q}`$). On YES, |S|=τ=B, and g+1≤B+$`h_{p}`$ by the same syndrome pooling across all copies. On NO every cover has size at least B+$`h_{p}`$+1. This proves the same quasipolynomial ETH lower bound for the more permissive g+1 guarantee. No ordinary-circuit lower bound on an explicit truth table is involved.

##### A relative gap on the independent-set side

Suppose each assignment violates at least a fraction ρ of the clauses. A partial independent transversal is a function on some D of density 1−η in the horizontal cube. For uniform x decode the i-th block from its unit difference whenever x and x+$`e_{i}`$ are in D. Fill the other blocks arbitrarily. For a given clause on at most three blocks, its whole translated subcube lies in D with probability at least 1−8η. On that subcube the mixed-difference proof shows that the decoded clause is satisfied. Average over clauses and x to obtain η≥ρ/8. The denominator for this relative loss is $2^{q}$. The vertex count is $2^{q+3b}$, so a fixed additive cover loss εN has a different scale.

<a id="supplement-12-page-6"></a>
<a id="supplement-12-section-6"></a>

#### 6. A sparse consistency graph

*Bounding degree and surplus together*

Measure a sparse 3-CNF by m, its number of variables plus clauses. ETH implies a positive infimum of exponential exponents even on a family with at most three occurrences per variable and nonempty clauses of length at most three. To see this, fix a sufficiently small exponent in the sparsification lemma and then split a variable with d occurrences into d copies. Add a directed cycle of clauses (¬$`x_{i}`$ OR $`x_{i+1}`$) to enforce equality if d≥2. Each copy has at most three occurrences. The size increases linearly on the sparse source. Choosing arbitrarily small sparse-instance solver exponents would contradict the positive ETH exponent after this fixed sparsification. [Impagliazzo, Paturi and Zane](https://cseweb.ucsd.edu/~russell/ipz.pdf)

Fix b≥2. A variable group contains up to b variables, and a clause group contains up to floor(b/2) clauses. Let q be the total number of groups, O(m/b+1) with an absolute constant. In one variable group a state is an assignment. In one clause group a state specifies one literal position in each clause as a witness. Both sorts admit distinct b-bit state codes using one bit per variable or two bits per clause. Ignore unused two-bit codes.

Put a clique on the states of each group. Between a variable group and a clause group connect exactly the pairs for which some chosen witness is false under the variable it names in this variable group. Denote the number of vertices by $`n_{0}`$. Each group has at most $2^{b}$ states and interacts with at most 3b other groups, using the occurrence and clause-size bounds. Thus the maximum degree is at most (3b+1)$`2^{b}`$−1.

An independent set has size at most q. A set of that size simultaneously supplies a variable assignment and one true witness for every clause, so it exists exactly on YES. The converse selects those states from a satisfying assignment. Notice that the verifier can compute the graph without knowing the states that will be chosen.

##### Public XOR labels

Use q+2b bits, consisting of a group field and two separate b-bit state fields. Vertex (i,a) has group field $`e_{i}`$ and places its code in the first state field for a variable group or the second for a clause group. Its other field is zero. XOR the labels of the selected vertices to compute E.

<a id="supplement-12-page-7"></a>
<a id="supplement-12-section-7"></a>

#### 7. A decoder with two small syndromes

*Connected graph and gate ledger*

On YES let $`\sigma_{i}`$ be the chosen state code in its appropriate field. Subtract from the state fields the linear combination of these codes indicated by the group field. Over $`F_{2}`$ this is an XOR. Each vertex now has zero syndrome just at the chosen state in its group. A same-group edge has nonzero syndrome since its codes differ. On an edge between groups at least one endpoint has nonzero syndrome, and the two side fields are disjoint, so cancellation is impossible.

Let h(b)=2($`2^{b}`$−b−1) and L=h(b)+1. Make L copies with the original labels. Add a path on 2P vertices with P=max(qL,$`2^{q+2b}`$). The odd positions have zero label and the even positions have a common, fresh bit z, disjoint from all earlier fields. Attach one vertex of each clique in each copy to a different even position. These edges, the clique edges and the path connect the whole graph. They give Δ≤max(3,(3b+1)$`2^{b}`$+1). The public address space has size $`2^{q+2b+1}`$≤N=$`Ln_{0}`$+2P.

Extend the nonzero-syndrome test by the new tag bit. Every path or attachment edge has that bit set. On YES the essential inputs are exactly the unchosen states in each copy and the even path positions. All have positive singleton. The size is B=L($`n_{0}`$−q)+P. A matching of size P in the path plus the lower bound from the disjoint copies proves τ=B.

##### Counting every gate

The nonzero columns in each of the two b-bit fields have surplus at most $`2^{b}`$−b−1 by the parity pooling on page [5](#supplement-12-page-5). The path field requires just the parity of its copies. OR the nonempty component predicates. For functions on disjoint input sets of sizes $`s_{i}`$, combining k nonempty predicates by k−1 ORs adds their surpluses relative to $`\sum s_{i}`$−1. Thus g≤B−1+h(b), including any missing column types. The size bound is for the composed wide function on every input.

On NO the L copies alone cost at least L($`n_{0}`$−q+1) cover vertices, and the disjoint path requires another P. Thus τ≥B+L. The public separating threshold for a cover is B+h(b). Every edge also has nonzero public address before applying the hidden map, so some decoder fits the examples even on NO. Across both cases, log N=O(m/b+b+log(m+1)), with uniform constants. The writer takes poly(m,N) time.

<a id="supplement-12-page-8"></a>
