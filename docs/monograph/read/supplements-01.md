[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplements"></a>

## Part 10. Complete research supplements

The sixteen reports retain the arguments, tables and source citations of the original studies. Each is also available as a standalone Markdown file. [Research index](../../../research/README.md)

<!-- research-reports-start -->

<a id="supplement-01"></a>

### 10.1  Additive generation and the MCSP open questions

[Standalone Markdown edition](../../../research/reports/Additive-generation-and-the-MCSP-open-questions.md)



#### Contents

- [1. Main results](#supplement-01-section-1)
- [2. An NP-complete question on one truth table](#supplement-01-section-2)
- [3. An invariant encoding and a circuit counterexample](#supplement-01-section-3)
- [4. Exactly what an affine extractor can certify](#supplement-01-section-4)
- [5. An exact minority count for ordinary quadratics](#supplement-01-section-5)
- [6. Certificates for individual elimination leaves](#supplement-01-section-6)
- [7. A conditional oracle separation for record slices](#supplement-01-section-7)
- [8. Why the hard key survives the new oracle](#supplement-01-section-8)
- [9. Choosing one exact masked-share completion](#supplement-01-section-9)
- [10. A rank test for quadratic circuit cuts](#supplement-01-section-10)
- [11. The discrete prediction thresholds of a partial table](#supplement-01-section-11)
- [12. From cutwidth to average-case circuit hardness](#supplement-01-section-12)
- [13. An explicit bit with exponentially small advantage](#supplement-01-section-13)
- [14. Balancing reachable leaves in one read-once program](#supplement-01-section-14)

<a id="supplement-01-section-1"></a>

#### 1. Main results

How much of a SAT instance can survive compression into one explicit Boolean truth table? A graph construction preserves the entire relation describing which true addresses can be added. This yields a deterministic many-one hardness theorem for the resulting minimum-seed problem. Ordinary MCSP instead measures the smallest unrestricted circuit that outputs the given bit at every address.

> Given one complete Boolean truth table, it is NP-complete to decide whether its true addresses can be generated from the lower bound on the number of seeds given by their additive relations.

##### What the results establish

**True addresses and gate counts, §§2–3.** The reduction supplies every table entry and computes the threshold from the table. Hardness survives affine changes of address and interchange of the two output values after normalizing the representation. A family with linear-size membership circuits and a seed deficit exponential in the address length shows why a separate circuit-size argument is necessary.

**Quadratic varieties and elimination leaves, §§4–6.** An exact reduction to affine flats identifies the all-nonempty threshold for lists of rank-two tests. The minimum minority count of the Hamming-weight threshold also has an exact formula for arbitrary quadratics. At the monograph’s full equation budget there are verifiable certificates for individual leaves. §14 also gives a mass bound when one read-once program reports their labels.

**Records and partial tables, §§7–9.** A conditional oracle extension separates the nondeterministic hitting-word premise from the key, generator and fixed-relation proof assumptions in a relativized setting. For the specific masked-share representation, a randomized near-minimum exact-completion writer with noticeable success on every YES input would put SAT in RP. Conversely NP = RP supplies such a writer.

**Beyond four gates per input, pages 10 and 12–13.** The cutwidth result of McGuire, Schlesinger and Williams yields an average-case consequence. For any fixed positive slack below 4.6155 gates per input, an explicit bit has agreement at most 1/2 plus exponentially small advantage with every such circuit. The bit can depend on the slack. A separate directional rank test addresses the monograph’s local elimination method.

The companion paper on minimum code-membership circuits gives the exact 27-gate perfect-code example and a 47-gate lower bound for the monograph’s 24-bit code. A deterministic polynomial-time reduction from SAT to one ordinary MCSP instance remains open. [Hirahara and Ilango, FOCS 2025](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf).

<a id="supplement-01-section-2"></a>

#### 2. An NP-complete question on one truth table

Let $A$ be a set of nonzero binary addresses. From a seed set in $A$ one may adjoin $a \oplus b$ when both parents are present and their sum lies in $A$. Let μ($A$) be the minimum number of seeds reaching every element. In a formal vector space with basis $`e_{a}`$, take the span of $`e_{a} + e_{b} + e_{c}`$ over all distinct triples with $a + b + c = 0$. Write ρ($A$) for the dimension of the quotient. All reached basis classes belong to the span of the seed classes, so μ ≥ ρ.

> Given the full characteristic table of $A$, deciding μ($A$) = ρ($A$) is NP-complete. The input requires no separate numerical cutoff.

**The graph instances.** Tancer and Tyomkyn map 3-SAT to a connected simple graph $G$ on $v$ vertices. A formula is satisfiable exactly when $v - 1$ edges generate every edge by completing triangles. For both answers their graph is the 1-skeleton of the second barycentric subdivision of a complex homotopy equivalent to a wedge of 2-spheres. Its first homology over the binary field therefore vanishes. All graph cycles are sums of triangular face boundaries. Conversely every graph triangle is a cycle, so the span of graph triangles is the entire cycle space. If there are $m$ edges its dimension is $m - v + 1$. [Tancer and Tyomkyn, Theorems 1–3](https://arxiv.org/pdf/2501.12096) · [Skotnica and Tancer, Appendix A](https://arxiv.org/pdf/2204.13981#page=15).

**Compression.** Choose vertex labels successively in a binary vector space. For each new label forbid sums of at most five earlier labels, including the empty sum. There are at most $`\sum_{j=0}^{5}`$ binom($v , j$) forbidden values. A space of the next strictly larger power-of-two size suffices. Scan it in order to obtain all labels deterministically in polynomial time. No nonempty sum of at most six distinct vertices is zero.

Give edge $uv$ address $`b_{u} + b_{v}`$. These addresses are nonzero and distinct. Three distinct edges sum to zero exactly when their odd-degree endpoints give the empty set, since otherwise between one and six distinct labels would sum to zero. An even simple graph with three edges is a triangle. Hence the table of edge addresses has exactly the desired relations. The quotient dimension is $v - 1$. All addresses have O(log $v$) bits, so the complete table is polynomial in the original formula length. A seed and an addition order verify membership in NP. Gaussian elimination computes ρ in polynomial time.

For arbitrary table encodings one may reject inputs containing address zero when defining this first language. The construction always meets that convention.

<a id="supplement-01-section-3"></a>

#### 3. An invariant encoding and a circuit counterexample

##### Removing the choice of origin and the output polarity

Take the less frequent output value of a table and call its support $M$. Require a strict minority of odd size and center it by XORing each of its addresses with the XOR of all of them. Reject ties, even minorities and a centered set containing zero. Decide μ = ρ on the centered set. If the addresses are transformed by $x$ ↦ $Lx + c$ with $L$ invertible, the center becomes $L$ times the old center plus $c$. The new centered set is the linear image of the old one, preserving all additions. Complementing the output leaves the minority addresses fixed.

This invariant problem remains NP-complete. Embed a hard $A$ in the zero-tag slice. Add $t = 4$ isolated addresses if $\lvert A\rvert$ is odd, and 5 otherwise. Their tags are $t - 1$ distinct unit vectors and the sum of those units. Only their full set has zero tag sum, so no new additive triple can use an extra address. Give the last extra address payload $`\oplus_{a\in A}`$ $a$ and the others payload zero. The resulting set is its own centering, has odd size, and is a strict minority after adding a zero coordinate if needed. Both μ and ρ increase by $t$. The construction adds at most five address bits.

##### Large seed excess with a small membership circuit

Fix a set $S$ with μ($S$) > ρ($S$). The replay gives a concrete choice on eleven bits. Its 39 addresses have exactly 28 additive triples, independent as formal relations. Every address occurs in at least two triples. Generating it from 11 seeds would use all 28 triples, one per new address. The last address could occur in only its own last triple, a contradiction. This proves μ − ρ ≥ 1 by direct finite algebra.

For each ℓ-bit tag $t$ include the addresses ($`a , t_{1} a`$, …, $`t_{ℓ} a`$) for all $a$ in $S$. In an additive triple the first blocks are distinct nonzero $a , b , a + b$. Their independence in pairs forces the same tag bit on all three addresses at every block. Thus μ and ρ both multiply by $2^{ℓ}$. Membership checks $a \in S$ and, for each block, checks that it is either zero or equal to $a$. With fixed $S$ this costs O(ℓ) unrestricted gates. The odd centering construction adds a constant number of exceptional addresses and preserves this O(ℓ) upper bound.

The absolute seed excess can therefore grow exponentially in address length even after normalization. A proof transferring the SAT instances to ordinary MCSP must use some property beyond the size of this excess. The finite replay also checks the encoding on all 1,024 five-vertex graphs.

<a id="supplement-01-section-4"></a>

#### 4. Exactly what an affine extractor can certify

Over the binary field write a rank-two-or-affine test as $ab + c = 0$, where $a , b , c$ are affine forms. For at most $K$ such tests on $n$ bits put $d$ = max(0, $n - 2 K$). Fix either color of any Boolean function and let $C$ be that color class.

> Across nonempty solution sets, both the smallest number and the smallest fraction of points in $C$ are exactly the corresponding minima over affine spaces of dimension $d$.

Fix the first factor of each equation to a value $`\sigma_{i}`$. The remaining conditions are $`a_{i} = \sigma_{i}`$ and $`c_{i} + \sigma_{i} b_{i} = 0`$. Each consistent cell has affine codimension at most $2K$ and partitions into $`d`$-flats. The cells are disjoint. Absolute counts add and fractions average. Conversely, pair the affine constraints defining any $`d`$-flat. One equation $uv + u + v = 0$ enforces both $u = 0$ and $v = 0$. A final unpaired constraint uses one affine equation. This proves both equalities, including with any lower size cutoff at most $2^{d}$.

Li’s explicit affine extractor for entropy at least $c$ log $n$, with $c$ chosen for error 1/10, gives one uniform polynomial-time bit occupying at least 2/5 of each nonempty solution set in each color when $n - 2 K \ge c$ log $n$. [Li, Theorem 1.7](https://arxiv.org/abs/2303.06802).

##### The nonuniform threshold

Write $`d_{aff}`$ for the least dimension whose every affine flat some coloring disperses. Dispersal means that both colors occur. The largest all-nonempty budget admitting any coloring is exactly ⌊($`n - d_{aff}`$)/2⌋. At most $2^{n(d+1)}$ choices of a base point and ordered directions describe all $`d`$-flats. A random coloring works when $2^{d}$ > $n ( d + 1)$ + 1.

Conversely take a color of density at least one half. For a uniform base and $t$ independently sampled directions, the probability that its entire cube lies in this color is at least 1/2 raised to the power $2^{t}$. Extending a random cube squares the conditional density for fixed old directions, and averaging gives the bound inductively. Dependent directions have probability at most ($2^{t} - 1 ) 2^{-n}$. For $t$ = ⌊log($`n`$/2)⌋ the former is larger for large $n$. Thus $`d_{aff}`$ = log $n$ + O(log log $n$) and the maximum budget is ($n$ − log $n$)/2 + O(log log $n$).

The full weighted budget is ⌈($102n + 50$)/50⌉. At that budget $d = 0$ and a singleton is possible. The open question permits a larger support cutoff, such as polynomial support. Then a zero-dimensional extremizer can be too small and the equality above gives no such result.

<a id="supplement-01-section-5"></a>

#### 5. An exact minority count for ordinary quadratics

Color a point one when its Hamming weight exceeds $r$ = ⌊($n - 1$)/2⌋. This assigns ties to one. Permit up to $K$ arbitrary quadratic equations. For every nonempty common zero set count the points of its less frequent color. With $d$ = min($2K , n$), the smallest possible count is

> $`\sum_{j=0}^{r-d}`$ binom($n - d , j$), with value zero if $r$ < $d$.

The indicator $P$ of the solution set is the product of the terms 1 + $`q_{i}`$. Its squarefree binary degree $e$ is at most $d$. Take a monomial of degree $e$ with coefficient one. Holding the other coordinates fixed, the XOR of $P$ over these $e$ variables is always one. Every other monomial lacks one of those variables and vanishes in the XOR. Thus each such cube contains at least one solution.

If at most $r - e$ outside bits are one, each point of the cube has color zero. If at most that many outside bits are zero, all points have color one. Counting cubes in either case gives the displayed sum with $e$ in place of $d$. It decreases with $e$, as one can see by restricting a further coordinate to one in the all-one face. To attain the bound, fix the first $d$ coordinates to one. Each pair is fixed by $`x_{i} x_{j} = 1`$, so at most $K$ rank-two tests suffice. This also proves equality in the rank-two model.

##### Two numerical regimes

This explicit bit disperses every nonempty ordinary quadratic variety precisely through $K$ = ⌊($n - 1$)/4⌋. At the next integer, fixing ⌈$`n`$/2⌉ bits to one gives a monochromatic face with $2^{\lfloor n/2\rfloor}$ points. For $K$ ≤ (1/4 − δ)$`n`$ with fixed δ > 0, the sum is exponential in $n$.

Across $all$ colorings, the best all-nonempty ordinary-quadratic budget is $`n`$/2 − Θ(log $n$). For the existence direction, a degree bound of $2K$ forces at least $2^{n-2K}$ points by the cube argument. There are at most $2^{KD}$ equation lists, with $D = 1 + n$ + binom($n$,2). A random table disperses every set when $2^{n-2K}$ > $KD + 1$. The monochromatic affine-flat argument on §4 bounds the budget in the other direction. This use of randomness proves existence.

The degree argument also applies leaf by leaf. Compute the Möbius transform of a leaf indicator to find its actual degree in O($n 2^{n}$) operations after evaluating its rows. Substitute any certified upper bound on that degree for $d$ in the formula. The replay exhausts the 65,536 single quadratic tests on five bits and 42,952 distinct two-test intersections on four bits.

<a id="supplement-01-section-6"></a>

#### 6. Certificates for individual elimination leaves

Let a terminal branch be described by rank-two tests $`a_{i} b_{i} + c_{i} = 0`$. If an affine flat lies inside it, the slope of at least one of $`a_{i} , b_{i} , a_{i} + b_{i}`$ vanishes on its direction space. Indeed two independent slopes yield directions with values (1,0) and (0,1), and the second derivative of the product there is one. A polynomial identically zero on the flat has second derivative zero.

Choose one of the three factors and fix its value. For the sum orientation use $ab$ = ($a + b ) a + a$. Each resulting branch is a system of at most $2K$ affine equations. Its solution space is contained in the leaf. Every affine flat inside the leaf lies in one of these spaces. Therefore all maximal contained flats appear among the $6^{K}$ candidates. One trit and one bit per test certify a flat of a claimed dimension, verified by Gaussian elimination.

> Fix an orientation for each leaf. If its cell containing a uniform input has dimension at least $k$ with probability $p$, a leaf-constant predictor has error at least (1/2 − ε)$`p`$ against an ε-affine extractor for dimension $k$.

For fixed orientations the cells partition each leaf. On every large cell the less frequent color occupies fraction at least 1/2 − ε. Summing those disjoint error contributions gives the bound. On the reachable example {00,01,10}$`{}^{m}`$, orient each test by its first bit. Exactly binom($m , j ) 2^{j}$ rows lie in cells of dimension $j$, so under its uniform distribution this dimension is binomial with parameters $m$ and 2/3.

##### An alternative certificate when every plane is absent

Supply a quadratic map Φ from $m$ bits to $n$ bits and an affine map $R$ with $`R`$Φ($u$) = $u$. Verify this identity and the vanishing of each $`q_{i}`$Φ by testing inputs of weight at most two and four respectively. These evaluations recover all coefficients at the respective degree bounds. This polynomial-time test proves an injective quadratic image of size $2^{m}$ inside the leaf. For $m$ at least the polylogarithmic threshold, the explicit quadratic-source extractor of Chandrasekaran, Goodman and Zuckerman gives fraction 1/2 − $n^{-\Omega (1)}$ of each color on that image. Disjoint witnessed images add. [Quadratic Extractors, Theorem 1.3](https://arxiv.org/abs/2611.07266).

For example, sending $u$ to its coordinates followed by all pairwise products has the displayed left inverse. A contained plane would have independent directions with every two-coordinate minor zero, which is impossible. A bound on the total certified mass for every relevant minimum circuit at the weighted budget is still needed.

<a id="supplement-01-section-7"></a>

#### 7. A conditional oracle separation for record slices

The record construction uses a certified key (H1), an exponentially secure one-bit-stretch generator against nondeterministic tests (H3), and short noninteractive witness-indistinguishable proofs for its compact relation (H4). Its additional hitting-word premise H2 requires that, for every prescribed exponential clock, an E language has an eventual bit graph hard for nondeterministic machines with short advice. E denotes deterministic time $2^{O(n)}$. The following theorem concerns this bit-graph formulation.

> Assume a base oracle $A$ meets H1, H3 and the stated proof assumption for the fixed old record relation, relative to $A$. There is an extension $O = A \oplus Q$ preserving those premises with smaller positive rates, where every $E^{O}$ bit graph has an unambiguous recognizer at the same clock $2^{3n}$ for all sufficiently large input lengths.

Use an oracle model that charges for writing machine queries. A size-$`s`$ circuit has at most $s$ oracle gates, each of width at most $s$. Enumerate deterministic exponential-time oracle machines $`M_{i}`$ with explicit clocks. At slice $n$, for every 1 ≤ $i \le n$ and $`n`$-bit address $x$, sample independently one uniform secret $w$ of length $2^{n}$. Store precisely one positive oracle row with the uniquely encoded fields ($n , i , x , b , w$). Here $b$ is the result of $`M_{i}`$ on $x$ with $A$ and the slices before $n$. This inductive definition is well formed. A unary length prefix and fixed-width fields give query length $2^{n} + 3 n + 2$.

For fixed $i$ run that earlier-slice machine on all length-$`n`$ addresses. Conditional on the old slices the queries are fixed. There are $2^{Oᵢ(n)}$ queries, each with probability at most 2 raised to −$`2^{n}`$ of matching a current or future independent secret. The sum of these failure bounds over $n$ is finite. Almost surely, beyond a finite length for each machine, its full-oracle and truncated computations agree at every address by considering their first differing query. To verify a proposed output bit, guess exactly one secret and test the row. There is one accepting path for the correct bit and none for the other. The time is $`O_{i} ( n 2^{n})`$ and a fixed description suffices.

Only O($s$ log($s +2$)) positive rows have length at most $s$. Hardwire them as equality tests to replace every new oracle gate in an $`s`$-gate distinguisher, at cost O($s^{3}$ log($s +2$)). Keeping, for instance, a fifth of either security exponent preserves H3 and witness indistinguishability for the old record relation. Its verifier, prover, perfect soundness, completeness and proof length carry over unchanged.

<a id="supplement-01-section-8"></a>

#### 8. Why the hard key survives the new oracle

H1 protects a constant fraction of the $2^{m}$ bits of a key against deterministic descriptions at any prescribed exponential clock. The key may depend on that clock. Let $R = 2^{m} , T = 2^{Dm}$ and $u$ = ⌈3 log($m + 2$)⌉. All positive strings up to slice $u$ have combined length polynomial in $m$, since there are $n 2^{n}$ rows of length O($2^{n}$) at slice $n$. Fix these early slices. Each remaining secret is independently uniform with more than $`m`$³ bits.

Run one advised deterministic program on the $R$ addresses in a fixed order, each for $T$ steps. Pad all schedules. To describe its first $s$ distinct positive long queries, record only their first-discovery times. Given a candidate list, reconstruct every query up to its last entry. Use $A$ and the early dictionary for old queries. For a long query answer one at a listed time or on an exact repeat of a discovered string, and zero otherwise. A genuine list must produce $s$ distinct rows with their correct secrets. The possibly correlated data fields impose only additional conditions. Thus its probability is at most $2^{-m³s}$.

> For all descriptions of length at most $R$ together, the probability of $s$ such discoveries is at most $2^{R+1} ( RT) {}^{s} 2^{-m³s}$.

Set $s$ = ⌈$`2R`$/$`m`$³⌉. The bound is eventually at most $2^{-R/2}$ for each fixed $D$. Summability and a countable intersection give one choice of $Q$ that works for every integer clock. Supply the actual discovery list and the early dictionary as auxiliary advice. Their total length is poly($m$) + $`O_{D} ( R`$/$`m`$²) = o($R$). An $`A`$-only simulator can repeat all address runs through the requested one, recording every discovered string for future comparisons. This costs at most $2^{D′m}$ steps for a fixed larger $D′$.

Choose the base key language protected by H1 at $D′$ with rate δ. A new-oracle description shorter than δ$`R`$/2 at clock $D$ would give a base-oracle description shorter than δ$`R`$ at $D′$. The same short bit witnesses are still verified using $A$. This completes the preservation proof. The accompanying replay reconstructs 32,768 finite adaptive transcripts from their discovery times; the probability-one existence statement follows from the proof.

##### Scope for a deterministic record writer

This assumes a base world with the indicated premises and concerns the fixed old relation or any designated countable collection of old relations. It leaves the full proof-system schema for new relations depending on $Q$ unaddressed. An unrelativized implication and deterministic hitting of the actual small-circuit slice sets are separate open questions. A writer tailored to those sets need never construct an H2-hard language.

There is also a direct obstacle for a preselected, compactly decidable region of guaranteed nonimage words. Under the full H4 schema, choose the proof system as follows. Inside the region, append the common decrypted bit and prove header consistency with that bit in the statement. This is another short relation. All valid witnesses there give the same decrypted bit, so witness indistinguishability is preserved. Elsewhere use the original proof. On these selected slices the output is computed by edge membership, proof verification and the displayed bit, costing o($S$) at the monograph’s record cutoff $S$, even on NO graphs. This rules out a uniformly valid argument that arbitrary permissible proof systems make one such selected region hard.

<a id="supplement-01-section-9"></a>

#### 9. Choosing one exact masked-share completion

In Hirahara’s representation a source has weighted parties and monotone formulas. Each unit of weight receives λ independent raw-key bits. Honest records contain masked shares of one fair secret. A satisfying set can recover it on every formula. The partial table specifies the secret on honest records and leaves other rows open. A literal completion writer receives the source and sampled keys and must fill every row consistently. [Hirahara, Lemmas 8.1–8.3 and Theorem 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/).

> For this hard family, a polynomial-time randomized literal writer attaining the authentic YES threshold with inverse-polynomial probability on every YES input exists if and only if NP = RP.

Let $`θ_{Y}`$ be the YES weight budget, $`θ_{N}`$ the NO weight bound, with $`θ_{Y}`$/$`θ_{N}`$ tending to zero in the source regime. The target threshold here is (1 + o(1))$`\lambda θ_{Y}`$/log($`\lambda θ_{Y}`$) for positive $`θ_{Y}`$. Success probability is over the independent raw keys and the writer’s own coins. A fixed larger constant factor strictly inside the source gap gives the same necessity.

**From a writer to RP.** The assignment extraction theorem in §§3.8–3.9 of the supplied monograph uses the specified keys and values of the printed table. On a simultaneous key event of probability at least 1 − $2^{-n}$, an exact cheap completion yields a satisfying assignment below $`θ_{N}`$. The circuit itself need never be recovered. Run the extractor and accept only after checking the assignment’s weight and directly verifying satisfaction. No NO input passes. On YES inputs the successful event loses at most the exponentially small key failure. Polynomially many repetitions amplify the success. The NP-hard gap source is in RP, giving NP = RP. As usual the inverse-polynomial guarantee and negligible error refer to the growth and encoding parameters of the hard source.

**From NP = RP to a writer.** Search for a satisfying assignment of weight at most $`θ_{Y}`$ by fixing its bits in turn. Each prefix-extension test is in NP and can be amplified so all decisions are correct together with constant probability. Verify the final assignment. On success print the completion using its authorized shares. On failure use the all-party completion. Both choices are exact. The successful choice has the claimed YES bound by the monograph’s shared memory construction and Uhlig’s simultaneous-read theorem. [Uhlig, Networks Computing Boolean Functions for Multiple Input Values](https://doi.org/10.1017/CBO9780511526633.013).

This classifies the specified randomized literal-completion route. Deterministic total-table writers, including a different encoding that conceals the assignment from the published table values, remain a separate question. The replay bundle also gives the proof for a modified amplifier tracking every discrete prediction threshold and for public transcripts followed by private classification.

<a id="supplement-01-section-10"></a>

#### 10. A rank test for quadratic circuit cuts

Take the explicit one-bit affine non-malleable extractor $F$ of Li and Zhong for a sufficiently small constant error and entropy $k$ = O(log $n$). For each nonzero translation $a$ and each affine source of dimension at least $k , F ( x)$ is close to a fresh uniform bit even given $F ( x + a)$. In particular their XOR cannot be constant there. [Li and Zhong, Theorem 1.4](https://arxiv.org/pdf/2404.17013#page=5).

Suppose on a $`D`$-dimensional affine set $U$ this bit can be written $g ( W ( x)) + Q ( x)$, with a vector $W$ of quadratic-or-affine features, arbitrary Boolean $g$, and quadratic $Q$. For any nonzero direction $a$ of $U$ form the matrix $`M_{a}`$ of the linear parts on $U$ of $W ( x + a) + W ( x)$. A collision $W ( x + a) = W ( x)$ is precisely a solution to that affine system.

> Whenever a collision exists, rank($`M_{a}`$) ≥ $D - k$. If $Q = 0$, the rank is at least $D - k + 1$.

The collision set is a flat of dimension $D$ − rank($`M_{a}`$). On this flat the derivative of $F$ equals that of $Q$, which is affine. It is constant on a subflat losing at most one dimension. Such a subflat must have dimension below $k$. If $Q = 0$ the whole collision set already has constant derivative. Thus with arbitrarily many affine features and fewer than $D - k$ nonlinear quadratic features, the entire feature map must be injective on $U$.

##### What to test in a minimum circuit

For a product of affine forms ℓ$`m`$, the row of $`M_{a}`$ is $`ℓ_{lin} ( a) m_{lin} + m_{lin} ( a) ℓ_{lin}`$. After recording the affine and product wires that cross a cut of a restricted circuit, consistency and the rank can be checked by elimination. A long sequence of restrictions meeting the monograph’s cost inequalities tightly can now be tested for a forbidden collision, even when arbitrary many affine values cross the cut.

The missing structural statement would force a failing rank test along each putatively tight minimum circuit, or explicitly charge extra gate savings when the feature map remains injective. Sequences with injective feature maps and no surplus are the concrete countertest. The local calculation does not itself prove an unrestricted lower bound above $4n$.

Injectivity also gives a quantitative cost. Suppose the affine exits are $L$, and the remaining exits are products of two affine forms whose slopes are independent on $U$. Let $`b_{j}`$ count products whose two slopes have rank $j$ modulo the row space of $L$. For uniform $x$ on $U$, the output entropies conditional on $Lx$, averaged over $Lx$, are 0, 1/2 and $`H_{2}`$(1/4) for ranks 0, 1 and 2. At rank one exactly half the fibers give a fair bit and the rest give a constant. At rank two the two factors are independently fair on each fiber. Conditional entropy subadditivity therefore gives $D$ − rank($L$) ≤ $`b_{1}`$/2 + $`H_{2}`$(1/4)$`b_{2}`$. Applying this inequality along successive cuts requires accounting for product wires that appear at more than one cut.

<a id="supplement-01-section-11"></a>

#### 11. The discrete prediction thresholds of a partial table

There is a stronger conclusion for a modified masked-share amplifier. Use the polynomial-growth parameters of the monograph, with $n$ parties, ν equally likely formulas, Δ² = O(log $n$) mask positions per formula and λ at least ($`n`$Δ$`w_{max} ) {}^{4}`$ with ν ≤ √λ. Let $`\tau_{k}`$ be the least assignment weight covering at least $k$ formulas. Independently sample λ bits per unit of party weight.

> With probability at least 1 − $2^{-n}$ over the keys, simultaneously for every 1 ≤ $k$ ≤ ν with $`\tau_{k} \gt 0`$, the minimum gate count for honest-record accuracy 1/2 + $`k`$/(2ν) is (1 + o(1))$`\lambda \tau_{k}`$/log($`\lambda \tau_{k}`$).

**Amplification.** Set δ = 1/⌈log($2n$)⌉ and $`a = 1`$/(8νΔ²). Sample Θ(1/δ) pairwise independent raw positions and XOR a uniform subset of them. Two raw words differing on δ of positions then differ on at least 3/8 of base seeds, allowing for zero padding. Take Θ(log(1/$`a`$)) steps on the constant-degree Margulis expander over base seeds, and XOR a second independent random subset of the visited responses. The new sign correlation is the probability of visiting no differing response, at most $a^2$. This uses O(log $n$) seed bits and O(log² $n$) nonadaptive raw reads. If a predictor has advantage ≥ $a$ on several δ-separated raw words, Cauchy–Schwarz bounds their number by (1 − $a^2$)/($3a^2$). A list index and the positions of fewer than δ$`R`$ errors describe a raw word of length $R$ with o($R$) advice given the predictor. [Jimbo and Maruoka on the expander](https://doi.org/10.1145/22145.22155).

**Lower bound.** In the masked table, flag a party if changing one clear share can change the public response distribution in total variation by more than $2a$. This can be tested by enumerating the logarithmic seed and share strings. A witnessing response test predicts that party’s pad with advantage above $a$. The design fixes each other pad by a table of at most √λ bits. The list bound gives descriptions of all flagged keys from one shared description of the predictor. Counting all subsets of parties yields the claimed simultaneous high-probability event. On a formula unauthorized by the flagged set, replacing unflagged shares by fresh fair bits costs at most Δ²$`a`$ in success. At accuracy 1/2 + $`k`$/(2ν), the integer number of authorized formulas is therefore at least $k$. A gate list describes the predictor, yielding the stated leading lower bound.

**Upper bound.** Use a minimizing assignment for $`\tau_{k}`$. Authorized formulas are decoded from one shared key memory, while a constant answer on the others succeeds half the time. The polylogarithmic simultaneous reads permit Uhlig’s leading-constant synthesis. The replay bundle supplies the full argument, including a matching Ω($\delta^{-1}$ log(1/$`a`$)) lower bound on adaptive raw probes for the same coarse list requirement. These optima concern the partially specified mathematical instance; choosing one cheap exact completion without an assignment is covered on §9.

<a id="supplement-01-section-12"></a>

#### 12. From cutwidth to average-case circuit hardness

Use an $`n`$-bit sumset extractor $F$ of error ε at min-entropy log $K$. On every rectangle across any coordinate partition, with each side containing at least $K$ assignments, each color has fraction at least 1/2 − ε. Independent uniform side assignments, padded with zeros in the other positions, sum to the uniform rectangle. Uniform affine flats of size at least $K$ also have this balance: take two independent uniform copies of the direction space and translate one.

##### A rectangle count for approximate computations

Consider a layered unambiguous read-once program for one output color of an approximator. Its query layers inspect distinct variables in a common order and its guess layers read none. Each accepted word has exactly one accepting path. Write $E$ for its edge count, $D$ for the number of layer positions, including endpoints, and $B \ge K$ for a prefix-size threshold greater than one.

At a live vertex $v$ let $`P_{v}`$ and $`Q_{v}`$ be the past and future assignments that reach it and continue from it. Their product is accepted. At any fixed layer these products are disjoint by unambiguity. Even the route of a fixed prefix to a live vertex is unique, because two routes concatenate with the same accepting continuation.

If the color class has size ≥ $B$, assign each accepted word to the first vertex on its path with $`\lvert P_{v}\rvert \ge B`$. This partitions the class into rectangles $`P′_{v} \times Q_{v}`$, because first crossing is determined by that prefix. When $`\lvert Q_{v}\rvert`$ < $K$, charge the words to their entering edge. Its predecessor has fewer than $B$ prefixes and the label of any queried bit is fixed, so at most $BK$ words are charged per edge. When $`\lvert P′_{v}\rvert`$ < $K$, the restricted rectangle uses less than a $`K`$/$`B`$ fraction of the full vertex rectangle. Sum the latter over all layers. A class of size below $B$ can simply be discarded.

> If both output colors have such programs with the same upper bounds, the uniform mass outside disjoint rectangles with two large sides is at most $`2EBK`$/$`2^{n} + 2 DK`$/$`B + 2 B`$/$`2^{n}`$.

Each retained rectangle has constant predicted value. If the exceptional mass is λ, uniform agreement with $F$ is at most 1/2 + ε + λ/2. The small-suffix count uses the number of edges. The small-prefix count uses vertex disjointness within each layer. Charging by edges in both places would lose the exponent needed on the next page.

The supplied monograph uses first crossing on separators of solution sets in §§6.5 and 6.7. Here the rectangles partition both output classes of the whole circuit. The finite checker tests 637 first-crossing partitions in seven-bit programs that guess a checksum of still-unread variables.

<a id="supplement-01-section-13"></a>

#### 13. An explicit bit with exponentially small advantage

McGuire, Schlesinger and Williams derive a global invariant from the wire graph of a trimmed binary circuit. With $s$ gates and $b$ read variables, its cycle rank is $s - b + 1$. Their kernel and simulation lemmas convert an ordering of cutwidth $w$ to an unambiguous read-once program with O($n + s$) layers and O(($s + 1 ) 2^{w} + n$) edges. Complementing the output gate gives the other program. Their graph theorem supplies a constant $M \le 0.2765836097$ such that for any fixed slack ζ > 0 one may take $w$ ≤ ($M$ + ζ)($s - b + 1$) + $`O_{ζ}`$(log²($s + 2$)). Here 1 + 1/$`M \gt 4.6155`$. [Authors’ proof, Theorem 1 and Lemmas SIM and K2C(a)](https://github.com/rrwilliams0/circuit-lb-4.6155n/blob/main/proof.md).

> Fix any η > 0. There is a polynomial-time explicit Boolean family such that every circuit of size at most (4.6155 − η)$`n`$ agrees with it on at most 1/2 + $2^{-\Omega \eta (n)}$ of the uniform inputs, for all large $n$.

For the nonvacuous range of η choose a sufficiently small constant rate δ > 0. Use Li’s 2026 sumset extractor at entropy ⌈δ$`n`$⌉ and take one output bit. Its error is $2^{-\Omega \delta (n)}$. Put $K = 2^{\lceil \delta n\rceil}$ and $`B = K`$². If log $K$ or more inputs are unread, each fixing of the read inputs gives a balanced affine fiber and the result follows immediately. Otherwise $b$ ≥ (1 − δ)$`n - 1`$. Choose δ, then ζ, so small that ($M$ + ζ)(4.6155 − η − 1 + δ) < 1 − 4δ and δ < 1/4. This is possible by the strict size slack. For large $n$ the width is at most (1 − 4δ)$`n`$. All three losses on §12 are $2^{-\Omega \delta (n)}$, proving the stated agreement bound. [Li, Theorem 1.6](https://arxiv.org/pdf/2611.32086#page=6).

Alternatively one fixed bit works for every constant η with advantage $n^{-\Omega (1)}$. Use the published sumset extractor of Chattopadhyay and Liao at polylogarithmic entropy, take $B = K 2^{√n}$ and apply the same calculation. [Chattopadhyay and Liao, STOC 2022](https://arxiv.org/abs/2110.12652).

##### What this says about the monograph’s elimination trace

For Li’s original logarithmic-entropy sumset bit, the authors’ exact lower bound also transfers to the trace identity of §7.1. That bit ignores only O(log $n$) inputs by affine balance. Thus every completed trace in the stated calculus has terminal potential plus total step surplus at least (0.6155 − η)$`n`$ − O(log $n$) for all large $n$. Either quantity can account for this sum. A stronger per-step estimate for every affine disperser remains open. The cutwidth constant and its large computation are inputs from the authors’ manuscript; the transfer and finite rectangle tests here are independent of that certificate computation.

<a id="supplement-01-section-14"></a>

#### 14. Balancing reachable leaves in one read-once program

Suppose a layered program reads each variable once in a fixed order and may also guess. Every input has exactly one full path, terminating at a label that identifies its actual leaf. Let $L$ be the number of reachable labels. The program may share intermediate vertices across labels. Use $E , D , K$ and $B$ as on §12, and assume separate terminal vertices for the different labels.

> Except for uniform mass at most $`ELBK`$/$`2^{n} + DK`$/$`B + LB`$/$`2^{n}`$, the inputs partition into rectangles each lying in its actual leaf, with both sides of size at least $K$.

At a live vertex $v$ keep its full prefix set $`P_{v}`$ and split its suffix set by the terminal label ℓ. Each first-crossing cell is $`P′_{v} \times Q_{v,ℓ}`$. A path to a live vertex is unique for a given prefix, since any accepting continuation would otherwise complete two paths. The first-crossing prefixes are thus common across all terminal labels reachable from $v$.

For a small suffix, charge at most $BK$ assignments per entering edge and per terminal label. This gives the first term. For a small first-crossing prefix, the loss is at most $`K`$/$`B`$ of its full prefix rectangle. All full rectangles $`P_{v} \times Q_{v,ℓ}`$ are disjoint jointly in $v$ and ℓ at one layer, so the second term incurs no factor $L$. Classes of fewer than $B$ words contribute the final term. One can replace $EL$ by the sum over entering edges of the number of reachable labels at the edge’s head.

##### A usable leaf criterion

Call the displayed exceptional bound α. For each leaf, record the fraction of its rows outside the large rectangles. Their weighted mean is at most α. For any 0 < τ < 1, leaves containing all but α/τ of the total input mass therefore have each extractor color on a fraction at least (1 − τ)(1/2 − ε). This conclusion holds simultaneously for every way of assigning output bits to the leaf labels.

For example, if $D$ is polynomial, log $K$ = o($n$), and log($EL$) ≤ (1 − θ)$`n`$ for fixed θ > 0, use $B$ = ⌈$`K 2^{θn/3}`$⌉. All three losses are $2^{-\Omega θ(n)}$. This is a sufficient condition on the program that reports the actual leaf. A small program for just the circuit’s output need only distinguish two labels and need not reveal its elimination leaf. Obtaining this stronger representation or an equivalent mass estimate for every relevant minimum circuit in the weighted calculus remains open.

Earlier rectangle approximations for unambiguous programs and first-edge arguments for strongly read-once linear programs give context for the count. [Sauerhoff, 2000](https://eccc.weizmann.ac.il/eccc-reports/2000/TR00-058/index.html) · [Chattopadhyay and Liao, CCC 2023](https://doi.org/10.4230/LIPIcs.CCC.2023.9).

<a id="supplement-02"></a>

### 10.2  Minimum circuits for code membership

[Standalone Markdown edition](../../../research/reports/Minimum-circuits-for-code-membership.md)



#### Contents

- [1. Main results](#supplement-02-section-1)
- [2. Counting shared signals](#supplement-02-section-2)
- [3. Why a shared bit flips a fixed triple](#supplement-02-section-3)
- [4. Recognizing equality from a truth table](#supplement-02-section-4)
- [5. One gate above the lower bound](supplements-02.md#supplement-02-section-5)
- [6. When half the shared patterns occur](supplements-02.md#supplement-02-section-6)
- [7. Where the auxiliary column comes from](supplements-02.md#supplement-02-section-7)
- [8. NP-completeness when the input is a graph](supplements-02.md#supplement-02-section-8)
- [9. A lower bound that also uses minimum distance](supplements-02.md#supplement-02-section-9)
- [10. A bound from both a code and its projections](supplements-02.md#supplement-02-section-10)
- [11. Counting the bits that decode a projection](supplements-02.md#supplement-02-section-11)
- [12. Excluding a 46-gate circuit](supplements-02.md#supplement-02-section-12)
- [13. The packing obstruction on the controller bits](supplements-02.md#supplement-02-section-13)
- [14. Perfect codes at the minimum](supplements-02.md#supplement-02-section-14)
- [15. An additive-gap reduction to one perfect code](supplements-02.md#supplement-02-section-15)
- [16. Finite checks and executable replay](supplements-02.md#supplement-02-section-16)

<a id="supplement-02-section-1"></a>

#### 1. Main results

*The first two sizes, perfect codes and the role of the input representation*

A circuit receiving a binary word can decide whether it belongs to a code. How small can that circuit be? For a set of $2^{k}$ words whose pairwise Hamming distances are at least three, the supplied monograph gives a lower bound. At the bound and one gate above it, the entire accepted set must be affine. Both sizes admit exact structural tests.

##### Theorem 1. Equality in the code membership bound

Let $S$ be a set of $2^{k}$ binary words of length $p$, where $k \ge 1$, at pairwise distance at least three. Write $`C ( 1_{S})`$ for the fewest gates computing its indicator on all $2^{p}$ inputs. Allow every two-input Boolean operation, arbitrary fan-out, free constants and output polarity. A wire sign can be absorbed into its consuming gates.

```math
C ( 1_{S}) \ge p + k - 1
```

Equality holds exactly when $S$ is a translate of a binary linear space with an ordered basis $`v_{1}`$, …, $`v_{k}`$ having the following property. Each basis vector has precisely three ones. For every $j$, one of its three positions, $`i_{j}`$, occurs in none of the later basis vectors. These positions serve as distinct pivots. The characterization includes coordinates that are constant across the accepted words.

The bound counts how many circuit signals are used more than once. At equality, their values index the accepted words bijectively. The proof shows that flipping one such signal flips the *same three input positions* at every setting of the other signals. This forces an affine parametrization and gives the pivots.

##### Two perfect codes on the same 15 inputs

| Accepted set | Accepted words | Minimum gates |
| --- | --- | --- |
| Binary Hamming code | 2,048 | **25** |
| Vasil’ev code with a two-bit AND twist | 2,048 | **27** |

For both codes, the radius-one Hamming balls about accepted words partition all 32,768 inputs. The one-extra-gate theorem below excludes 26 for the nonlinear code, and a 27-gate construction computes every row. The same construction embeds an arbitrary truth table with an additive gate-size gap linear in its number of input bits. This relates the construction to the Minimum Circuit Size Problem (MCSP), which asks whether an explicit table has a circuit within a supplied gate budget.

<a id="supplement-02-section-2"></a>

#### 2. Counting shared signals

Take a minimum circuit and keep its output cone. Unary gates, gates with a constant operand, and gates with equal operands up to sign can be bypassed. Every primary input is essential because flipping any single coordinate of an accepted word leaves the support. Suppose the trimmed circuit has $g$ gates. Count the two operand wires at each gate, including all uses of primary inputs.

> $`\sum_{v \ne output}`$ (fan-out($v$) − 1) = $2g$ − ($p + g - 1$) = $g - p + 1$.

Call a primary input or gate $shared$ if its signal has at least two uses. Let $d$ count these signals and fix one proposed value for each. Cut their outgoing wires and put the proposed bit at each cut occurrence. The circuit becomes one rooted tree for each shared signal and one for the output. A shared primary input gives a one-leaf tree. Each original input appears as a private variable in exactly one tree. The other leaves are the fixed cut occurrences.

Require each shared tree to produce its proposed bit and the output tree to produce the accepting bit. The resulting sets of private assignments form a Cartesian product. An assignment in the product realizes the proposed values in the original circuit by induction along its gate order. Conversely, every accepted input yields the product indexed by its actual shared values.

##### A read-once tree cannot isolate several distant words

Fix all cut occurrences in one tree. If a level of its Boolean output has at least two private assignments, some two have distance at most two. To prove this, induct on the tree. At a binary root, take the union over accepted pairs of child values. Each nonempty pair contributes a product of child levels. A nonsingleton product supplies a close pair by induction in one child. If every product is a singleton, choose two different products. In each child whose value changes, both Boolean levels are singletons, so that child has only one private bit. The two products therefore differ in at most two bits. A leaf satisfies the claim directly.

Consequently every nonempty product in the cut circuit is a singleton. Its $2^{d}$ possible patterns must cover $2^{k}$ words, giving $k \le d \le g - p + 1$. This proves the lower bound. At equality there are exactly $k$ shared signals, each has exactly two outgoing uses, and $every$ pattern is feasible. Write $`x`$(σ) for its unique accepted input.

##### Each shared signal has one private input

Order the shared signals topologically. Fix the earlier bits entering a shared tree. Both choices of its required output extend to full patterns. Each output level has exactly one private assignment, since substituting a second assignment in a feasible product would produce a second accepted word there. The two levels exhaust the private cube, which thus has exactly two assignments. Its sole input is the pivot $`i_{j}`$. This also covers a shared primary input.

<a id="supplement-02-section-3"></a>

#### 3. Why a shared bit flips a fixed triple

##### Lemma. Disjoint dependence of the private coordinates

In a fixed read-once tree, regard each cut leaf as a separate boundary bit and the required root value as one more bit. Consider settings with exactly one private solution. Each boundary occurrence and the root requirement can be assigned to at most one private coordinate so that each solution coordinate is determined by its assigned bits. The assignment of occurrences is fixed over all such settings.

With no private leaves there is nothing to assign. With one, assign all bits to that leaf. With at least two, descend the unique child containing private leaves until reaching the first gate with private leaves in both children. At each earlier step the other child has a known value. At a feasible setting the resulting unary condition must require a particular value from the private child. Allowing both values would accept every private assignment.

At the first split, both children must attain both Boolean values. Otherwise a private assignment of the constant child could be varied freely. Thus all four pairs of child values occur. A unique solution requires a root level with a single truth-table corner. A binary gate has at most one such level, so the required corner is fixed across all feasible settings. Recurse in each child with its fixed demand. Their boundary leaves are disjoint. Occurrences above the split and the external root requirement can be discarded. This proves the lemma, including for repeated copies of the same signal once their values are tied together.

##### Necessity

Flip $`\sigma_{j}`$ while holding the other shared bits fixed. Its own root demand changes its pivot bit. Its two outgoing occurrences can affect at most two further private coordinates, each in a fixed position by the lemma. The two accepted words are distinct and have distance at least three. Thus all three positions are distinct and flip at every setting. Write $`v_{j}`$ for their indicator vector. Traversing the pattern cube gives

$`x`$(σ) = $`x`$(0) + $`\sum_{j}`$ $`\sigma_{j}`$ $`v_{j}`$ over the binary field.

The parametrization is injective, so the vectors are independent. A later signal cannot enter an earlier tree. Hence no later vector contains $`i_{j}`$, proving the pivot condition.

##### Sufficiency

Translate the input by the coset offset using wire signs. For each pivot in order, recover $`\sigma_{j}`$ by XORing the pivot input with the contributions of earlier vectors in that position. At each nonpivot, XOR its input with all incident contributions and require zero. Besides its own pivot, each vector has two ones, so all updates together cost $2k$ XOR gates. Conjoin the $p - k$ residual tests with $p - k - 1$ gates. The pivots fix the only possible message and the tests check every other coordinate. The total is $p + k - 1$.

<a id="supplement-02-section-4"></a>

#### 4. Recognizing equality from a truth table

Translate an accepted word to zero and compute the rank of the translated rows. A set of size $2^{k}$ is affine exactly when this rank is $k$. In that case form a full-row-rank parity-check matrix $H$ for its direction space. Write $r = p - k$. The columns are nonzero and pairwise distinct, because a zero or a repeat gives a kernel vector of weight one or two.

> Equality holds iff some $r$ independent columns generate all columns by repeatedly adding two present columns whose sum belongs to $H$.

To see this, start with the ordered weight-three basis in Theorem 1. The nonpivot columns of $H$ are independent. Any dependence on them would give a nonzero kernel word omitting every pivot, whereas the first participating basis vector contributes its pivot uncancelled. There are $r$ nonpivots. Add the pivots in reverse order. The three columns indexed by each basis vector sum to zero, so the other two columns already present produce its pivot.

Conversely, record the two parents of each added column. Its defining sum gives a weight-three kernel word. In reverse order of addition the new columns are pivots. The $k$ resulting words are independent and span the kernel. This condition is the existence of a *line-closure basis* in the simple binary column matroid. Only one generating basis is required. [Falk, Corollary 3.8](https://arxiv.org/abs/math/0010167).

##### An explicit-table algorithm

Check distance by inspecting all one- and two-bit flips of each accepted row. After the affinity test, enumerate the at most $2^{p}$ column subsets of size $r$. For each independent subset, compute its closure and record the parents of each addition. All work per subset is polynomial in $p$. The running time is $2^{p}$ poly($p$), polynomial in the explicit table length. A successful basis produces a minimum circuit. Failure certifies at least one more gate. Thus a deterministic SAT reduction whose outputs always satisfy this promise and use this exact cutoff would imply P = NP.

##### A pair with exact costs eight and nine

On seven coordinates, take the span of the indicators of two disjoint triples, leaving the seventh bit fixed at zero. Both generators have pivots, giving exactly eight gates. Instead take disjoint blocks of sizes three and four and require all bits in each block to agree. The three nonzero words have weights 3, 4 and 7. Only one has weight three, so eight gates are impossible. Five pairwise equality tests and four conjunctions give exactly nine gates. The two supports have the same length, cardinality four and minimum distance three.

More generally, for a nonconstant affine membership test with repeated nonzero check columns, fold an equal pair into one input by XOR. The saving is exactly one gate because fixing the removed essential input to zero recovers the folded function and removes at least one reader. Discard zero columns as dummy inputs. With $p$ essential inputs and $t$ distinct columns, the floor is $p - 1 + t - r$, and equality is the same closure test on the distinct columns. An independent set of columns leaves a singleton coset, whose membership test costs $r - 1$ gates.
