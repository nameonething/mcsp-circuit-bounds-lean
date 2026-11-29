# Finding the inputs of a hidden circuit

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/hidden-support/README.md)

## Contents

- [1. Main results](#section-1)
- [2. The model and the two conclusions](#section-2)
- [3. Coefficients and a read-once component](#section-3)
- [4. A decomposition and the number of supports](#section-4)
- [5. An explicit repair for one extra gate](#section-5)
- [6. What the inductive repair must produce](#section-6)
- [7. Simulating the inner expression](#section-7)
- [8. Reassembling the support](#section-8)
- [9. A finite description of raw coefficients](#section-9)
- [10. Computing a coefficient without knowing its sign](#section-10)
- [11. Short witnesses for every repair](#section-11)
- [12. Listing supports with the public evaluator](#section-12)
- [13. Recovering a cover near the gate threshold](#section-13)
- [14. Why the list exponent must grow](#section-14)
- [15. The examples have the exact claimed surplus](#section-15)
- [16. A quasipolynomial list without a gate bound](#section-16)
- [17. Cover recovery with no additive loss](#section-17)
- [18. Two finite examples and the checks](#section-18)
- [19. Cubic graphs and the ordinary MCSP question](#section-19)

<a id="page-1"></a>
<a id="section-1"></a>

## 1. Main results

*A research note on Levin's MCSP program*

> A public encoder labels Boolean inputs with one of M addresses. A hidden decoder turns the addresses into bits. For every fixed e, a deterministic algorithm can list the exact essential support of each such decoded function that has all its essential singletons positive and uses at most |S| − 1 + e binary gates. The running time is polynomial in the number of inputs and addresses.

This resolves the fixed-surplus case of the support-extraction question in the Levin–MCSP research program. Its simplest application concerns a graph encoded by positive edge examples. Even with an arbitrary nonlinear encoder and decoder, a fitting circuit within a constant of the minimum vertex-cover threshold yields a comparably small cover that one can find from the encoder alone.

The decoder, its circuit, the support S and the locations of reused signals are all hidden. An encoder may distinguish many strings on which the decoder returns the same bit. The list guarantee allows several hidden decoders for a single public encoder.

### Why the read-once argument stops at the first reused wire

A normalized read-once tree has a nonzero multilinear coefficient on every subset of its support. The three-variable function NAE(s,a,b) = (s XOR a) OR (s XOR b) has three gates on three essential variables. All three singletons are positive, but its cubic coefficient is zero. A support test that looks only at that coefficient loses the correct answer.

The proof repairs the lost coefficients using a public calculation over the three-element field. Pages [2](#page-2)–[5](#page-5) give the model, a support count and an explicit repair for one extra gate. Pages [6](#page-6)–[13](#page-13) prove the general fixed-surplus algorithm. Pages [14](#page-14)–[15](#page-15) exhibit enough different hidden supports to force the list exponent to grow. Pages [16](#page-16)–[17](#page-17) give a second cover algorithm. It works at arbitrary surplus and vertex degree in deterministic quasipolynomial time.

<a id="page-2"></a>
<a id="section-2"></a>

## 2. The model and the two conclusions

*Definitions and statements*

Let V be a set of N input coordinates. An evaluator E maps subsets of V, identified with binary strings, to at most M addresses. For a decoder d with values in {0,1}, write F(A) = d(E(A)). A coordinate is essential if flipping it can change F on some input. Write S for the essential coordinates. Call v singleton-positive if F({v}) = 1. Throughout the main proof F(∅) = 0 and every member of S is singleton-positive.

A gate may compute any Boolean function of two bits. Constants, wire negations and fanout are free. Count the binary gates of a single-output circuit computing F on the whole N-input cube. For a nonconstant function the connectivity lower bound is |S| − 1. A circuit with at most |S| − 1 + e gates has surplus at most e. The empty support is handled separately.

> Theorem 1. For each fixed nonnegative integer e, a deterministic algorithm given E and V outputs a list containing S for every decoder satisfying these hypotheses. Its time, output length and number of calls to E are polynomial in N and M, with constants and exponents depending computably on e. An explicit description of a circuit or decoder is unnecessary.

### A counting bound with a smaller exponent

The number of distinct supports actually realized by these decoders is at most the sum of binom(M−1,j) for 0 ≤ j ≤ e+1, with terms above M−1 zero. The upper bound is exact for read-once circuits and has the correct quadratic order at surplus one. The polynomial list computed in Theorem 1 may also contain unrealized supports.

### The graph consequence

Let H have maximum degree Δ, an edge and vertex-cover number τ. Prescribe F(∅) = 0 and F({u,v}) = 1 on every edge uv. If some decoder fits these examples using g ≤ τ − 1 + k gates, there is a deterministic algorithm returning a verified cover of size at most g+1 in polynomial time for fixed k and Δ. This conclusion does not require positive singleton examples. In particular the cover is minimum at g = τ − 1. Algorithms may take upper bounds on e or k.

<a id="page-3"></a>
<a id="section-3"></a>

## 3. Coefficients and a read-once component

*Starting the induction*

For nonempty T put c(T) = $`\sum_{A\subseteq T}`$ $(-1)^{|T|-|A|}$ F(A). These integers are the coefficients of the unique multilinear polynomial for F on the Boolean cube. Write μ(T) = c(T)² in the field $`F_{3}`$, and put μ(∅) = 1. For a fixed public T, μ(T) is a known polynomial of degree at most two in the unknown bits d(a). Group the $2^{|T|}$ terms by their observed addresses, then square.

If the circuit has surplus zero, prune it and remove inessential inputs by setting them to constants. For g gates and s essential inputs its connected input–gate graph has 2g edges and g+s vertices, giving cycle rank g−s+1. Equality at g=s−1 makes it a tree. Unary functions may be absorbed into the next gate or output sign. Normalize every wire so it is zero on the all-zero input, absorbing each flip into adjacent truth tables.

Every leaf singleton must change each intermediate wire on its unique path to the output. A binary gate therefore has outputs 0,1,1 at 00,10,01. Its two possibilities are OR and XOR, with polynomials x+y−λxy, where λ is 1 or 2. To compute c(T), fix all inputs outside T to zero. The surviving tree on T has full coefficient equal to the product of −λ over its binary nodes. If T is a subset of S, that coefficient is a signed power of two. An input outside S gives coefficient zero.

> Write $`U_S(T)=\mathbf{1}[T\subseteq S]`$. For a normalized read-once tree, μ = $`U_{S}`$ on every subset, including the empty set.

### Cutting at the earliest reused signal

An unused input can be fixed to zero without changing F. In a live normalized circuit remove redundant gates, including gates with the same operand twice. Sum over every nonoutput signal of its number of uses minus one. The result is g−|S|+1. If it is positive, choose a topologically earliest signal with at least two uses. Its ancestry is a read-once tree with leaves W, and information from those leaves exits this tree only at its root s. A shared primary is the one-leaf case. Every singleton in W changes s, so this tree computes a normalized OR/XOR function R.

<a id="page-4"></a>
<a id="section-4"></a>

## 4. A decomposition and the number of supports

*Counting before reconstruction*

Let X = S ∖ W. Pin s to 0 or 1 in the rest of the circuit, obtaining $`F_{0}`$ and $`F_{1}`$. On the cube, F = $`F_{0}`$ + R($`F_{1}`$−$`F_{0}`$), with the two factors on disjoint coordinates. Write ΔF = $`F_{1}`$−$`F_{0}`$. At the origin $`F_{0}`$(∅)=0 and ΔF(∅)=1. Every member of X stays singleton-positive in $`F_{0}`$. Ignored coordinates are carried along with zero coefficients.

Setting W to zero removes |W|−1 gates in the tree and makes at least two distinct consumers of s unary or constant. If X is nonempty, the resulting circuit on X has surplus at most e−1. If X is empty, F=R on its support. Recursion partitions S into at most e+1 disjoint blocks. On any one block with other inputs fixed to zero the function is a normalized read-once function. Indeed on W alone F=R, and on X alone F=$`F_{0}`$.

### A different row polynomial for each support

Choose one realization $`d_{i}`$ for each distinct support $`S_{i}`$ and order by increasing cardinality. For this realization choose its structural partition above. Let $`p_{i}`$(d) be the product of the unsquared multilinear coefficients $`c_{B}`$(d) on its nonempty blocks B, as a polynomial in a variable decoder d over $`F_{3}`$. The empty partition gives one. Each block is read-once on its own, so $`p_{i}`$($`d_{i}`$) is nonzero. If $`S_{i}`$ contains a coordinate absent from $`S_{j}`$, the block containing it has coefficient zero at $`d_{j}`$. Thus the matrix of $`p_{i}`$($`d_{j}`$) is upper triangular with nonzero diagonal. Its other entries may vanish freely.

The row degree is at most e+1, powers of Boolean labels reduce to the first power, and the label at E(∅) is fixed to zero. The matrix factors through the squarefree monomials of degree at most e+1 in M−1 labels. This proves the count on page [2](#page-2). At e=0 it is exactly M in the worst case. Use the least selected index among M−1 coordinates as address, with one extra address for the empty set. Threshold decoders give the M different prefix supports, each realized by an OR tree or zero.

Building these rows could require the unknown partition and exponentially many probes. The reconstruction proof instead produces exact incidence vectors on small, algorithmically chosen tests.

<a id="page-5"></a>
<a id="section-5"></a>

## 5. An explicit repair for one extra gate

*The first non-tree case*

Use the commutative algebra $`F_{3}`$[$`x_{v}`$ : v ∈ V]/($`x_{v}`$²). An array is a polynomial whose T-coefficient is the array entry at T. Multiplication, written \*, sums A(P)B(T ∖ P) over P ⊆ T. The Hadamard product ∘ multiplies matching coefficients. The unit 1 is supported at the empty set. $`U_{Y}`$ equals the product of (1+$`x_{v}`$) over v ∈ Y. Every element A satisfies A³=A(∅) by Frobenius. An element with nonzero constant has inverse A(∅)A². Powers and division without a ∘ use \*.

Here $`F_{0}`$ is read-once. Choose w ∈ W and put h(B)=$`c_{\Delta F}`$(B)² modulo three, including h(∅)=1. On T ⊆ S meeting W, μ(T)=h(T ∩ X) by the separated product on page [4](#page-4). On T ⊆ X, μ(T)=1. If h is always one on X, μ already equals $`U_{S}`$.

Otherwise choose B ⊆ X with h(B)=0. Omit w and B from the remaining universe. Put Z=$`U_{W \setminus  \{w\}}`$ and Y=X ∖ B. For C equal to ∅ or B define $`a_{C}`$(T)=μ(T ∪ C ∪ {w}) and $`b_{C}`$(T)=μ(T ∪ C)−$`a_{C}`$(T). Then $`a_{C}`$=Z\*$`h_{C}`$, where $`h_{C}`$(T)=h(T ∪ C) on subsets of Y and vanishes elsewhere. Also $`b_{C}`$=$`U_{Y}`$−$`h_{C}`$. Thus $`a_{B}`$−$`a_{\varnothing}`$=Z\*($`b_{\varnothing}`$−$`b_{B}`$). The latter parenthesis has constant −1, so its inverse is minus its square.

> On the remaining coordinates the exact support signature is $`a_{\varnothing}`$ − $`b_{\varnothing}`$ \* ($`a_{B}`$−$`a_{\varnothing}`$) \* ($`b_{\varnothing}`$−$`b_{B}`$)². Its degree in public address labels is at most eight.

To find small candidate anchors, first run the read-once list algorithm on page [12](#page-12) and log every test. If it discards the true support, some logged test T has μ(T) different from 1[T ⊆ S] for the true decoder. Such T lies in S, meets W and has h(T ∩ X)=0. Try each w ∈ T and every nonempty B ⊆ T ∖ {w}. One choice gives the identity above. Each logged T has logarithmic size. Restore w and B to each resulting support, and check covers in the original graph.

<a id="page-6"></a>
<a id="section-6"></a>

## 6. What the inductive repair must produce

*A bounded expression in public rows*

An anchor is an essential coordinate chosen during the proof. Arrays on a remaining universe are evaluated with all removed coordinates absent unless a specified slice forces them in. Write $`\partial_{B}`$A(T)=A(T ∪ B) on T disjoint from B. Restriction to B=0 uses A(T) on the same reduced universe. Coefficient slicing is linear. A factor on variables disjoint from B passes through the slice in a separated product.

We prove by induction that computable bounds L(e), K(e) suffice for the following assertion. There exist at most L(e) anchors and a formula of size at most K(e) that gives $`U_{S \setminus  \mathrm{anchors}}`$ from μ on the unanchored universe. Allowed operations are addition, subtraction, \*, ∘, slices and zero restrictions at named anchors, scalar constant extraction A ↦ A(∅)·1, and field constants times the ring unit. Bound the formula as a tree, allowing recomputation of a shared subexpression. This convention also bounds its degree in decoder labels. A folded inverse of a unit stands for A(∅)A².

If the function is constant zero, μ is already $`U_{\varnothing}`$. If it is read-once, page [3](#page-3) applies. Otherwise make the cut on page [4](#page-4), take w ∈ W, and put Z=$`U_{W \setminus  \{w\}}`$. The inner induction for $`F_{0}`$ supplies essential anchors in X and a formula for the support on the rest of X. The inner formula takes $`\mu_{0}`$ as input. The public evaluator supplies only μ for the original function, so the inner formula must be simulated.

On the universe omitting w, start with $`C_{0}`$=μ−$`\partial_{\{w\}}`$μ, $`C_{1}`$=$`\partial_{\{w\}}`$μ, $`C_{2}`$=0. Every component has the form $`Z^{j}`$\*$`H_{j}`$ with $`H_{j}`$ supported on subsets of X. The sum of the three $`H_{j}`$ equals $`\mu_{0}`$. Indeed $`C_{1}`$=Z\*h with h(T)=$`c_{\Delta F}`$(T)² on X, h(∅)=1. $`C_{0}`$ vanishes on sets meeting W ∖ {w} and equals $`\mu_{0}`$−h on X. Save the original $`C_{1}`$ as an auxiliary A=Z\*h, restricting it to future unanchored universes as needed.

> We can compute with the components $`C_{j}`$ using public operations. The hidden factors $`H_{j}`$ appear only in the proof of the identities.

<a id="page-7"></a>
<a id="section-7"></a>

## 7. Simulating the inner expression

*Three components over the field of three elements*

For any partial result keep an ordered triple with component j equal to $`Z^{j}`$\*$`H_{j}`$. Its represented inner result is $`\sum_{j}`$ $`H_{j}`$. Restricting any old anchors to zero commutes with this representation. The identities Z³=1 and $`Z^{j}`$(T)=$`j^{|T|}`$ on the variables of Z, with $`0^{0}`$=1, give the operation rules below.

### Disjoint convolution and coefficientwise multiplication

For \*, multiply each pair of components j,k by \* and add the result to component j+k modulo three. For ∘, take their coefficientwise product and add it to component jk modulo three. In fact a coefficient splits into the product of a W-part and an X-part. On a W-mask of size t the pointwise product of the W-factors is $`j^{t} k^{t}`$=$`(jk)^{t}`$. Ignored coordinates contribute zero throughout.

Addition and subtraction act componentwise. Put a scalar ring unit in component 0. To extract the coefficient of the empty set as a scalar unit, sum the constants of all three components and put the resulting scalar in component 0. Slicing a set of inner anchors acts on each component separately, since all inner anchors lie in X. These rules turn a bounded inner formula into three bounded public formulas.

At the end write X′ for X with the inner anchors removed and W′=W ∖ {w}. The components are $`C_{j}`$=$`Z^{j}`$\*$`H_{j}`$, where Σ $`H_{j}`$=$`U_{X′}`$. Put h(B)=($`H_{0}`$(B),$`H_{1}`$(B),$`H_{2}`$(B)) for B ⊆ X′. The sum of its coordinates is one. Differences from h(∅) therefore lie in the two-dimensional plane of vectors with sum zero. Their span has rank 0, 1 or 2.

### Rank zero

Here $`H_{j}`$=$`\lambda_{j} U_{X′}`$. If $`\lambda_{1}`$ or $`\lambda_{2}`$ is nonzero, the corresponding $`C_{j}`$ ∘ $`C_{j}`$ is $`U_{W′ \cup  X′}`$. All nonzero field elements square to one. Otherwise $`U_{X′}`$=$`C_{0}`$ ∘ $`C_{0}`$. The array A ∘ $`U_{X′}`$ is the X′-factor of the saved A. Its constant is one, so Z=A\*(A ∘ $`U_{X′}`$)<sup>−1</sup>. Return Z\*$`U_{X′}`$. These identities still hold when W′ or X′ is empty.

<a id="page-8"></a>
<a id="section-8"></a>

## 8. Reassembling the support

*Ranks one and two*

### Rank one

Choose B ⊆ X′ with v=h(B)−h(∅) nonzero. Remove B from the remaining coordinates. Define $`D_{j}`$=$`\partial_{B} C_{j}`$−$`C_{j}`$, using the zero restriction of the old $`C_{j}`$ for the second term. For T ⊆ X′ ∖ B, h(T ∪ B)−h(T) is a scalar multiple of v. Consequently $`D_{j}`$=$`Z^{j}`$\*$`v_{j}`$Q with the same array Q for all j. Its constant is one and it is supported on the remaining X coordinates.

At least two coordinates $`v_{j}`$,$`v_{k}`$ are nonzero because their sum with the third is zero. Both corresponding D arrays are units. Divide $`D_{k}`$ by $`D_{j}`$, then multiply by the inverse of the ratio's constant. The result is $Z^{k-j}$. The exponent is 1 or 2 modulo three. In the latter case square once to obtain Z. On the remaining universe return Z\*$`C_{0}`$ + $`C_{1}`$ + Z²\*$`C_{2}`$. This equals Z times the sum of the three hidden factors.

### Rank two

Choose $`B_{1}`$,$`B_{2}`$ with independent differences from h(∅). Remove their union. In both differences $`D_{ij}`$=$`\partial_{B_{i}} C_{j}`$−$`C_{j}`$ all remaining test sets avoid that entire union. Other removed coordinates are zero in the respective term. This also covers overlapping witnesses. For i=1,2, the sum of $`D_{ij}`$\*$`Z^{-j}`$ over j is zero, since both slices of $`\sum H_{j}`$=$`U_{X′}`$ agree.

The determinant of the two columns j=1,2 has nonzero constant. Indeed the corresponding constant vectors before projection are independent in the sum-zero plane, and dropping column 0 identifies that plane with the full space of pairs. Solve the two equations with right-hand sides −$`D_{i0}`$ for $Z^{-1}$ and $Z^{-2}$ by the two-by-two determinant formula. The second unknown is Z. Return the same expression Z\*$`C_{0}`$ + $`C_{1}`$ + Z²\*$`C_{2}`$ on the reduced universe. All added anchors, including overlaps counted only once, are essential and can be restored to the listed support.

> These operations have fixed arity and use only a bounded number of formula nodes at each induction step. It remains to bound the number of coordinates in B, $`B_{1}`$ and $`B_{2}`$. An arbitrary coefficient slice without such a bound would leave an exponential search.

<a id="page-9"></a>
<a id="section-9"></a>

## 9. A finite description of raw coefficients

*Bounding the sizes of witness sets*

For any circuit of surplus at most e under the singleton hypothesis, the numeric array μ admits a finite-state computation with at most P(e) states in a suitable order of its coordinates. At an unselected coordinate the transition is the identity. At a selected coordinate its transition may depend on the position. The order and transitions may depend on the hidden circuit. Only a uniform computable bound on the number of states is needed.

Mark every signal with at least two uses. There are h ≤ e marks, and the total number of their outgoing occurrences is h+$`e_{actual}`$ ≤ 2e. Cut all these occurrences into formal parameter leaves. The marked outputs and the final output now root h+1 trees. Private primary inputs belong to disjoint trees, and each occurs once. A marked primary has its own one-leaf tree. Normalize every signal at the input origin, including the formal parameters at their actual zero values.

In a tree with t parameter leaves, take their paths to the root. The resulting tree has t−1 binary junctions and at most 2t−1 chains, including a possible chain leading to the root. Each gate along a chain has a side subtree made entirely of private inputs. Trees with no parameter leaves are pure. There are at most 5e+1 objects consisting of pure trees and chains together. Empty chains are allowed.

Every leaf singleton of a pure tree or pure side subtree changes that subtree's output. Its only exit feeds the rest of the circuit. A failure to change would contradict singleton positivity of that input. The normalization argument on page [3](#page-3) makes each of these subtrees an OR/XOR tree, with nonempty coefficients equal to ±1 modulo three.

### What a chain remembers

Order the gates of a chain from its lower endpoint s toward its output. Write y for a normalized side input. The first gate has polynomial a s+y+γsy, where a ∈ {0,1} and γ ∈ $`F_{3}`$. The coefficient of y is one because every private singleton on that side must be transmitted. Every later gate has polynomial s+y−λsy with λ ∈ {1,2}. A singleton from the first side must pass each later gate, so both one-child inputs there are transmitted at the origin.

<a id="page-10"></a>
<a id="section-10"></a>

## 10. Computing a coefficient without knowing its sign

*Finite-state proof continued*

With no side coordinate selected, a nonempty chain transfers s to a s. An empty chain transfers s unchanged. If a chain has selected coordinates, consider the coefficient indexed by its selections with s left symbolic. It is σ(1+κs), where σ=±1. When the first selected side is the first gate, κ=γ. If the first selected side is at a later gate i, κ=−$`a\lambda_{i}`$. Indeed the first selected side differentiates in y and supplies its nonzero subtree coefficient. Each later selected side multiplies the existing coefficient by −λ and its own subtree coefficient. Later unselected sides transmit it unchanged.

Thus the variable-dependent sign is common to both coefficients of 1+κs. Process each chain's side coordinates in input-to-output order, keeping only which κ occurred first or that no coordinate was selected. A pure tree needs just a presence bit. Its nonempty coefficient has a common sign and its unselected output is zero.

For precision on substitutions, at each branch track the target coefficients of both the constant polynomial 1 and the signal polynomial. These two numbers suffice to evaluate any affine function of the signal. At a binary junction the two branches have disjoint private inputs, so each polynomial term multiplies their scalar coefficients. If a branch has any selected input, its coefficient of the constant polynomial is zero. Factoring out its common sign at that stage is therefore valid for both numbers. Applying the chain transfer above to the pair proves the same property up to the root. Formal parameters are regarded as fixed bits during this computation.

Sum over all $2^{h}$ assignments to the marked normalized signals. In each term multiply the output tree's bit by one consistency indicator per marked tree. For a proposed bit b the indicator is its tree value or one minus that value. This product equals the original F after summation, since precisely the circuit-consistent assignment survives on each Boolean input. The tree input blocks are disjoint. Hence its target coefficient, after factoring a common sign for each active chain or pure tree, is determined by the retained types and the formal bits. The common signs are independent of these bits and factor out of the sum. Squaring removes them all.

Ignored coordinates and an empty mask can be tracked by two additional flags, using the prescribed μ(∅)=1. Group the private inputs by pure tree and by chain, ordering side blocks within each chain as above. Four states per object suffice, so P(e)=4·$`4^{5e+1}`$ is one bound. This computation proves existence of a short description of a numerical coefficient test. The public algorithm will never reconstruct the hidden order.

<a id="page-11"></a>
<a id="section-11"></a>

## 11. Short witnesses for every repair

*Completing the induction*

Represent this finite-state computation over $`F_{3}`$ by a start vector, position-dependent transition matrices and a final linear functional. Deterministic states give basis vectors. At an ordinary unselected coordinate the matrix is the identity. Arrays given by bounded expressions in μ still have such a matrix representation in the same hidden order. Its dimension depends only on the expression size and P(e), with boundedly many forced positions for old anchors.

Addition and subtraction use direct sums. For a Hadamard product the selected transition on a tensor product is M ⊗ M′. For a disjoint convolution it is M ⊗ I + I ⊗ M′, assigning a selected position to exactly one factor. Unselected positions use the identity. A slice forces the selected transition at that position, while a zero restriction forces the unselected transition. When combining representations, a position already excluded as an anchor is processed as a fixed position on both sides, with the tensor product of their respective fixed transitions. This introduces no split at an excluded position. Scalar constant extraction is a scalar multiple of the test for the empty mask, which has two states. A scalar may depend on the true decoder. This argument bounds dimensions for any fixed numeric specialization.

Apply this construction to the three lifted components before the new rank witnesses are chosen. Use their direct sum, of some bounded dimension d, to output all three coefficients together. On a subset B of the surviving X coordinates these coefficients equal h(B). There are at most $3^{d}$ possible state vectors. Between any two previously forced coordinate positions, if the run repeats a state across a segment containing selected coordinates, those selections can all be deleted. The unselected ordinary matrices are identities, so the suffix produces exactly the same output. The argument allows different matrices at different selected positions.

With a previously forced positions, any attained h(B) thus has a representative B in the same X coordinates of size at most (a+1)$`3^{d}`$. Choose such a representative for each witness in ranks one and two. Their difference vectors remain unchanged. Rank two permits the two representatives to overlap.

This gives effective bounds. Start at e=0 with one formula node and zero anchors. At e take the largest triple-formula size obtained by replacing each inner operation by its finite rule on page [7](#page-7). Compute a dimension bound by direct sums and tensor products starting at P(e), combining the three final components by direct sum. Increase the previous anchor bound by one pivot and twice the short-witness bound. Increase the size bound by the largest fixed rank-case calculation, expanding any repeated subtree. Maximizing also over all smaller cases gives L(e), K(e). All maxima are finite over explicitly bounded syntax. This closes the induction from page [6](#page-6).

<a id="page-12"></a>
<a id="section-12"></a>

## 12. Listing supports with the public evaluator

*The reconstruction algorithm*

Enumerate anchors and their roles up to L(e), then every allowed expression of size at most K(e) on those anchors. Enumerate restrictions with their domains so that every product combines arrays on the same remaining coordinates. All branch and component choices are tried. Expand every inverse by the polynomial rule even on incorrect guesses. The right expression is included. Each guessed row is a polynomial of degree at most some d(e) in decoder labels over $`F_{3}`$. Reduce positive powers of a Boolean label to the first power. Let Q be the larger of two and the number of squarefree monomials of degree at most d(e) in M labels, including the constant.

Build a binary partition tree of the unanchored coordinates. Begin each one-coordinate block with both subsets. At an internal block form all unions of two retained child candidates. The k candidates are distinct and k ≤ Q². We next construct k separating tests T, downward closed, with independent point-evaluation vectors over $`F_{3}`$. Write candidates as binary strings. Split them by the last coordinate and project both parts. Recurse on their union U and intersection I. Use all tests for U and all tests for I with the last coordinate adjoined. An empty family of points gives no tests, and a sole point in dimension zero gives the empty test.

The recursion respects inclusion of point sets, so the tests for I lie among those for U. This implies downward closure, and |U|+|I|=k proves the test count. A vanishing linear combination is p+$`x_{last}`$q. Subtract values on paired projections to get q=0 on I, forcing its coefficients to vanish by induction. Then p vanishes on U, and likewise all its coefficients vanish. Evaluation is therefore nonsingular. Downward closure also gives $2^{|T|}$ ≤ k for each test. Total point-set cardinality per recursion depth is k.

For these k tests, construct a matrix with the known polynomial coefficients of the candidate expression in each row. Keep a candidate Y precisely when its incidence vector (1[T ⊆ Y]) lies in the matrix's column space. These incidence vectors are independent, so at most Q candidates survive. For the right guessed expression the evaluation at the true decoder supplies this vector for the true trace at every merge. At the root restore the guessed anchors. A block with no coordinates contributes just the empty trace.

Each formula node requires at most a constant number of field operations per split of a submask or one slice. A bounded formula therefore takes $2^{Oₑ(|T|+L(e))}$ times a polynomial in M with exponent depending on e. All probes use explicit subsets. Index new addresses when encountered and store only observed monomials. Enumeration of coordinates costs at most $N^{O(L(e))}$. This proves Theorem 1.

<a id="page-13"></a>
<a id="section-13"></a>

## 13. Recovering a cover near the gate threshold

*Consequences for the graph instance*

Any fitting support S covers H. Otherwise an edge entirely outside S has the same value as the origin. Thus τ ≤ |S| ≤ g+1. In a fitting circuit with g ≤ τ−1+k both its surplus above |S|−1 and the support slack |S|−τ are at most k.

Let B contain exactly the essential vertices with zero singleton. No vertex of B has a neighbor outside S, since ignoring that neighbor on their edge would give a positive singleton. In H[B] greedy selection finds an independent I of at least |B|/(Δ+1) vertices. Removing I from S still covers H, so |B| ≤ (Δ+1)(|S|−τ). Enumerate all guesses within this bound using k in place of |S|−τ.

For the correct guess, restrict the public E by setting B to zero. Every remaining essential vertex stays essential by its unchanged positive singleton. The circuit surplus cannot grow under this restriction. In the undirected input–gate graph, delete edges of fixed inputs, propagate constants, contract the surviving input edge of any unary gate and prune dead subgraphs. These operations produce a graph minor and cannot increase cycle rank. Negations can again be absorbed. The remaining live circuit on S ∖ B thus has surplus at most k, or has constant output. Apply Theorem 1, restore B, and keep the smallest listed set that covers every original edge. Its size is at most |S| ≤ g+1.

### Double subdivisions of cubic graphs

If G is cubic on n vertices and H replaces every edge by a three-edge path, N=4n and τ(H)=3n/2+τ(G). A core cover extends with one internal vertex per path. Conversely, on any path whose two core endpoints are unselected both internal vertices are compulsory; every other path still requires at least one internal vertex. From an H-cover add an endpoint of every uncovered core edge. The result is a G-cover of size at most the H-cover size minus 3n/2. A fixed additive loss at the wide gate threshold therefore transfers to the core. If a writer depends on a threshold, try each relevant integer threshold and verify the resulting covers.

The monograph already rules out a uniform polynomial-range writer with sublinear overhead on this graph family under P ≠ NP, using grouped SAT instances. The result here recovers a cover on an individual supplied instance and evaluator. It can be used even if that evaluator has no guarantee on other graphs.

> The theorem is instance-wise and deterministic. It requires polynomially many public addresses for a polynomial running time in N. The exponent can grow very quickly with the allowed surplus. The proof yields no range-independent coefficient for circuits with a linear number of extra gates.

<a id="page-14"></a>
<a id="section-14"></a>

## 14. Why the list exponent must grow

*An output-size lower bound*

There is no algorithm that explicitly lists all promised supports in time f(e)$`(N+M)^{C}`$ for a universal C, even when E is linear over the two-element field. This lower bound follows from the number of different supports compatible with one fixed E. Finding one verified cover has a different output requirement.

Fix q ≥ 1 and let r ≥ q grow. There is one input bit $`x_{v}`$ for every nonzero vector v of $`F_{2}^{r}`$. Thus N=$`2^{r}`$−1 and M=N+1. Define E(x) to be the sum, in the binary vector space, of the vectors whose input bit is one. For every codimension-q subspace K, let the decoder return 1 exactly outside K. Its essential support $`S_{K}`$ is precisely the set of vectors outside K. Each such input changes the output at its singleton, and translating an address by any member of K preserves the output everywhere.

Choose a linear quotient with kernel K. There are t=$`2^{q}`$−1 nonzero quotient classes β. Compute the parity $`p_{\beta}`$ of the input bits in each of them, using |$`S_{K}`$|−t gates in total. From these t bits compute the q syndrome bits and OR them. The number A(q) of XORs needed by the following recursion starts at A(1)=0. To compute the last syndrome bit, XOR all $2^{q-1}$ values whose last index bit is one. For each nonzero prefix γ of length q−1, form $`p_{\gamma 0}`$ XOR $`p_{\gamma 1}`$ and recurse on the lower syndromes. These two steps cost 2($`2^{q-1}`$−1) before the recursion. Hence A(q)=$`2^{q+1}`$−2q−2. Adding q−1 final ORs gives a surplus of at most e(q)=$`2^{q}`$−q−1.

There are exactly $`\prod_{i=0,\ldots ,q-1}`$ ($`2^{r}`$−$`2^{i}`$)/($`2^{q}`$−$`2^{i}`$) such kernels, by counting ordered independent bases of their annihilators. For fixed q this is $`\Theta_{q}`$($M^{q}$). Distinct kernels have distinct supports. Taking q larger than C proves the time lower bound already for fixed e(q), since the input sizes N and M grow together.

> At surplus one, q=2 gives (M−1)(M−2)/6 distinct supports from one encoder. Along with page [4](#page-4), this makes the worst-case order quadratic.

### The largest possible list with unrestricted surplus

Choose one coordinate per distinct singleton address other than E(∅). Every promised support is determined by its trace on these at most M−1 coordinates. If b of them are shattered by the support family, for each i among the b there is a decoder whose restricted function on their subcube is precisely $`x_{i}`$. Its other b−1 coordinates are ignored, and its singleton at i is positive. These decoders distinguish all $2^{b}$ strings, so b ≤ $`\log_{2}`$M. The usual VC counting bound gives at most the sum of binom(M−1,j) for j ≤ floor($`\log_{2}`$M). It follows by splitting on one coordinate as on page [12](#page-12). The union of the projected slices keeps the dimension bound and the intersection loses at least one.

Conversely take q=floor(r/2) above. Even the complements of one fixed q-dimensional subspace on page [15](#page-15) give $2^{q(r-q)}$ supports. Thus with unrestricted surplus the worst possible number of singleton-positive supports is $2^{\Theta ((\log  M)^{2})}$. The upper argument specializes the wide-encoder VC observation to singleton address classes. The subspace family supplies the matching order in the exponent.

<a id="page-15"></a>
<a id="section-15"></a>

## 15. The examples have the exact claimed surplus

*A code bound and minimum covers*

On page [14](#page-14) the upper construction uses surplus e(q)=$`2^{q}`$−q−1. Every circuit for the same hidden function needs this much surplus. Select one input from each of the t=$`2^{q}`$−1 nonzero quotient classes and pin every other input to zero. Surplus cannot increase by the graph-minor argument on page [13](#page-13). The surviving t inputs have distinct nonzero syndrome columns spanning q dimensions. The zero inputs of their function form a binary code of dimension t−q and minimum distance at least three whenever it has two words. A word of weight one or two cannot sum to zero.

### The elementary code lower bound

Cut all h shared signals of a minimum live circuit as on page [9](#page-9). For each proposed assignment to these h bits, impose consistency at all marked outputs and impose the desired output value at the final tree. These conditions concern disjoint sets of private variables, so the surviving inputs form a Cartesian product of levels of read-once trees with formal bits fixed. There are at most $2^{h}$ such products, and h is at most the circuit surplus.

Any Boolean level of a read-once tree containing two or more assignments contains a pair at distance at most two. Induct on the tree. The root level is a union of products of two child levels. If a product has several assignments, use the induction hypothesis in one child and hold the other fixed. Otherwise take two distinct singleton products. In each child whose output value differs, both complementary levels are singletons, so that child has only one private Boolean variable. The two products consequently give words differing in at most two coordinates. The leaf and empty-variable cases are immediate.

Thus each Cartesian product inside a distance-three code contains at most one word. Our restricted function has $2^{t-q}$ zero inputs, forcing h ≥ t−q. This proves the lower bound e(q), including the trivial case t=q. The same argument applies to an arbitrary linear encoder followed by a nonzero syndrome test. If the quotient columns have rank q and realize t distinct nonzero column values, its surplus is at least t−q.

For the page [14](#page-14) encoder this classifies every admissible decoder. A variable indexed by v is ignored precisely when translation by v preserves d on every address, since E is surjective and flipping that input translates its address. Such periods form a subspace K. Its members have d(v)=d(0)=0. Every other v has positive singleton, hence d(v)=1. Thus the exact support count is one for the zero decoder plus the subspace counts on page [14](#page-14) summed over all q ≥ 1 with q ≤ r and e(q) ≤ e.

### All the listed supports can be minimum covers

Add the unused coordinate v=0 and fix a q-dimensional subspace L. Put a clique on each coset of L. For any complementary K, each clique contains exactly one member of K, and every edge address is a nonzero element of L. Thus $`S_{K}`$ is a minimum cover and its decoder fits every edge. There are $2^{q(r-q)}$ complements, the graphs of all linear maps from a fixed complement into L. Here Δ=$`2^{q}`$−1 is fixed for each q. Returning a single minimum cover for this graph is easy.

<a id="page-16"></a>
<a id="section-16"></a>

## 16. A quasipolynomial list without a gate bound

*Local consistency of singleton labels*

Suppose all essential singletons are positive, allowing unlimited gate surplus. The counting order on page [14](#page-14) also gives the order of a deterministic listing algorithm, up to constants in the exponent and polynomial input-processing time. Let D=floor($`\log_{2}`$M), and form the set of at most M−1 representative coordinates used on page [14](#page-14). All coordinates sharing the origin's address are ignored under this hypothesis.

For any set B of coordinates define a public family $`C_{B}`$ of feasible patterns. A ⊆ B belongs if it is possible to label the observed addresses of the B-subcube so the outcome is zero when the input subset misses A, and one when it meets A in precisely one coordinate. There is no condition with two or more hits. Enumerate the subcube and check for opposing labels at the same address. All patterns can be found in $2^{O(|B|)}$ evaluator and arithmetic operations up to polynomial overhead. Projections of feasible patterns remain feasible.

List the representatives in any order. Starting from the empty trace, extend each retained prefix by zero or one at the new coordinate. Keep a proposed prefix Y only if Y ∩ B belongs to $`C_{B}`$ for every subset B of the prefix of size at most D+1. Only new sets involving the added coordinate need testing. The true prefix always passes. No set of size D+1 can be shattered by the resulting list. Otherwise every pattern on that set is feasible, and the feasible one-coordinate patterns distinguish its entire subcube as on page [14](#page-14). Restoring the whole class for every positive singleton address gives the desired support list.

The VC counting bound limits each retained prefix list to $M^{O(1+D)}$ candidates. The number of tests per candidate is at most $M^{O(1+D)}$, each on at most D+1 coordinates. Thus the procedure costs poly(N) times $2^{O((1+\log  M)^{2})}$. The family of subspaces on page [14](#page-14) requires $2^{\Omega ((\log  M)^{2})}$ outputs. This is an output-size obstruction even with linear E.

### Partial information when essential singletons can be zero

For an arbitrary fitting decoder, let P be the positive singletons, J the ignored coordinates, and U=P ∪ J. On any B ⊆ U, the true positive pattern P ∩ B lies in $`C_{B}`$. Coordinates outside U may be essential despite having zero singleton. The next argument builds one classifier correct on U. Its behavior elsewhere can be arbitrary. This allows an exact cover-size guarantee with no maximum-degree assumption.

<a id="page-17"></a>
<a id="section-17"></a>

## 17. Cover recovery with no additive loss

*Boosting public local predictions*

For every B, $`C_{B}`$ has VC dimension at most D by projection and the subcube argument. Join patterns differing at one coordinate. Each subfamily has at most D times its cardinality in edges. Split by the last bit and project to union V and intersection I. Horizontal edges are bounded by the edge counts of V and I, with |I| vertical edges. Their VC dimensions are at most D and D−1, giving at most D|V|+(D−1)|I|+|I| edges by induction. Remove minimum-degree vertices, directing remaining edges outward and resolving ties publicly. The maximum outdegree is at most 2D. We apply one-inclusion prediction and the established partial-concept disambiguation bound to these computable local families. [Haussler, Littlestone and Warmuth](https://doi.org/10.1006/inco.1994.1097) · [Alon, Hanneke, Holzman and Moran, Theorem 12 and Lemma 37](https://web.math.princeton.edu/~nalon/PDFS/PCC.pdf)

Given up to m=max(1,8D) labeled training coordinates, predict a new coordinate v using $`C_{B}`$ on the training coordinates together with v. With one extension choose it, with two choose the head of their oriented edge, and with none return zero. Repeated coordinates receive their training label. Enumerate all such training sets and binary labels. The resulting pool of deterministic classifiers has size $(2N)^{O(1+D)}$.

For any distribution on U, draw m+1 coordinates independently and use the true labels. Condition on their unordered multiset. Holding out a repeated value makes no error. On the distinct set B its true trace is feasible. Each erroneous held-out singleton occurrence corresponds to an outgoing edge of that trace in the same public orientation. Thus the average leave-one-out error is at most 2D/(m+1), and some classifier in the pool has distributional error at most one quarter. This random experiment proves existence inside a deterministic enumeration.

Start all weights on U at one. Repeatedly choose a classifier with weighted error at most one quarter and double each mistaken weight. Total weight after t choices is at most |U|$`(5/4)^{t}`$. A point misclassified at least half the time would have weight at least $2^{t/2}$. Take t=10 ceil(ln(N+1)) to make this impossible. Enumerating every t-tuple from the pool includes this majority, without knowing U or its weights. The empty-U case uses any classifier.

For the correct majority, its positive set Q satisfies P ⊆ Q ⊆ S. Every neighbor of an ignored vertex is in P, by the edge prescription. Therefore an uncovered edge has both ends in S. Add both ends of every uncovered edge to Q, and return the smallest verified cover over all tuples. Its size is at most |S| at any gate surplus. Time is $(2N)^{O((1+\log  M)\log (N+1))}$ up to polynomial input costs. This is deterministic quasipolynomial time for polynomial M. It leaves the unrestricted polynomial-time question open.

<a id="page-18"></a>
<a id="section-18"></a>

## 18. Two finite examples and the checks

*What the implementation verifies*

In $`K_{3,4}`$ let the three-vertex side be x,y,z and let the four other coordinates be ignored. Give E four addresses, obtained by an arbitrary renaming of (x XOR y, x XOR z). The hidden decoder outputs the OR of those bits. Every edge example is positive. The three-vertex side is the unique minimum cover. Its decoded function has three gates, all three singletons positive and a vanishing cubic coefficient. Indeed the opposite cube points 000 and 111 have value zero, and the other six have value one.

In the supplied end-to-end run the public read-once list contains the seven proper subsets of this side and misses its full support. Thus none of its entries covers $`K_{3,4}`$. The corrected run receives the same addresses, all graph edges and the coordinate set. It returns the unique three-vertex cover.

In $`K_{6,7}`$ put W=$`x_{0}`$ XOR $`x_{1}`$, P=$`x_{3}`$ XOR $`x_{4}`$, and Q=$`x_{2}`$ XOR $`x_{5}`$. Publish four opaque addresses for (W XOR P, W XOR Q) and decode by OR. This network has six gates and reuses an internal signal. The read-once list misses every cover and tests {1,2,4}. At w=1 and B={2,4}, the uncorrected anchored row for {0,3,5} is zero. The repair changes it to one. The corrected public list retains the remaining support {0,3,5}, and the algorithm returns the unique six-vertex cover.

### Verification boundary

The package contains a decoder-free implementation of the one-extra-gate algorithm, independent checks of its symbolic rows and interpolation tests, and controls for the general algebraic induction. The proof on pages [6](#page-6)–[12](#page-12) gives the algorithm for arbitrary fixed e. Exhaustively searching these formula bounds would be impractical even at small e. Pages [16](#page-16)–[17](#page-17) give the asymptotic running times for the unrestricted algorithms.

The independent checks include 7,136 small one-surplus circuits, 5,480 symbolic correction-row specializations, all 6,561 maps from four masks to the nine-point affine plane, and a nine-input Boolean example with nested corrections of ranks one, two and one. The finite-state control compared 130,992 coefficient masks across 1,320 seeded circuits of surplus zero through five. The short-witness lemma and the asymptotic runtime rely on the proofs on pages [9](#page-9)–[12](#page-12).

<a id="page-19"></a>
<a id="section-19"></a>

## 19. Cubic graphs and the ordinary MCSP question

*Companion results and open boundaries*

### A smaller gate overhead when odd cycles are long

The independent-set construction in the archive gives a deterministic one-bit writer using at most τ(H)−1+cN gates for a double subdivision H of a connected cubic core. The attained c is at most 0.0157850 when the core has odd girth at least 19, 0.0144520 at odd girth 43, and 0.0140599 at odd girth 203. Short even cycles are allowed. For arbitrary connected cubic cores the same two previous approximation guarantees with a smaller fixed slack give 0.0164809. These decimals are rounded upward.

The construction gives vertices correlated Gaussian scores from signed distance profiles. An edge with no nearby equidistant vertex has sufficiently negative correlation, including in graphs with short even cycles. Orthant probabilities bound the independent set of strict local maxima. Fixed-radius discretization and conditional expectation make the writer deterministic. The conversion to the displayed overheads also uses the published cubic Max Cut analysis and its numerical optimization. The limiting tree density already appears in the work of Csóka and coauthors. [Gaussian independent sets on the cubic tree](https://arxiv.org/abs/1305.3977) · [Halperin, Livnat and Zwick on cubic Max Cut](https://www.cs.tau.ac.il/~zwick/papers/cubic-MAXCUT-SODA.pdf)

There is also a positive conditional lower bound for each fixed odd-girth promise. Subdivide each original edge with 2s vertices, take two copies, and connect the internal vertices across copies in adjacent pairs to restore degree three. This keeps the new odd girth, doubles the independence number of the subdivision and allows an approximate solution to be projected back. The archive gives the lower coefficient $`\delta_{3}`$/[8(1+3s)] for the promise of odd girth at least 3(2s+1) under P ≠ NP. [The cubic independent-set gap, proof of Theorem 3.6](https://pure.port.ac.uk/ws/portalfiles/portal/1741272/siam_final.pdf)

### The 14-input cubic benchmark

For the monograph's two explicit benchmark tables, the certified common circuit size remains in [25,84]. If a 25-gate circuit exists, at least 76 of the 97 previously surviving nonlinear first-gate signatures would force the first gate to have one direct consumer. At least 64 would force an additional XOR or XNOR at one of its primary inputs. The companion proves these counts from the monograph's printed cofactor bounds and tests the gate lemmas on small minimum circuits. The original 14-input tables were unavailable for a fresh replay of those bounds.

### The central reduction

Ordinary MCSP asks whether a complete truth table has a circuit of size at most a supplied threshold. The graph theorem here starts from a wide encoder and the existence of a fitting decoded function. Turning general SAT instances into a single ordinary table while preserving the required YES/NO circuit gap remains open. Recent conditional results for implicit MCSP use different input representations and reduction guarantees. [Goldberg, Juvekar and Kabanets](https://eccc.weizmann.ac.il/report/2026/091/)

### Proof notes and reproducibility

The [replay guide](../replays/hidden-support/README.md) describes the programs and their scope. The [verification transcript](../replays/hidden-support/verification.md) records the finite checks.

- [The full fixed-surplus proof](../replays/hidden-support/fixed-surplus-extraction.md)
- [Finite gluing in characteristic three](../replays/hidden-support/surplus-gluing-checks/README.md)
- [Independent one-extra-gate tests](../replays/hidden-support/one-extra-checks/README.md)
- [Odd-girth bounds for the cubic writer](../replays/hidden-support/cubic-coefficient-next/cubic-odd-girth.md)
- [An odd-girth gap at the hard boundary](../replays/hidden-support/cubic-coefficient-next/odd-girth-gap.md)
- [Primary readers in the cubic benchmark](../replays/hidden-support/cubic-benchmark-next/cubic-primary-readers.md)
- [The ordinary many-one reduction question](../replays/hidden-support/one-extra-wire/ordinary-questions.md)
