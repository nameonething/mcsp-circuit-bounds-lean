# What can a cutoff learn from the whole graph?

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/global-queries/README.md)

## Contents

- [1. Main results](#section-1)
- [2. The graph writer and the test family](#section-2)
- [3. Putting the cover boundary at the required order](#section-3)
- [4. Why short global transcripts have cheap and costly labelings](#section-4)
- [5. Consequences for exact cutoffs](#section-5)
- [6. Allowing mistakes on both sides](#section-6)
- [7. From parity bias to an expected-query bound](#section-7)
- [8. Improving the cubic and quartic masks](#section-8)
- [9. The exponent and its numerical consequences](#section-9)
- [10. Computing every surviving contribution](#section-10)
- [11. What a local cover selector must remember](#section-11)
- [12. A constraint on the 14-input benchmark](#section-12)
- [13. A smaller allowance on triangle-rich cubic cores](#section-13)
- [14. Two routes to the unrestricted cutoff](#section-14)

<a id="page-1"></a>
<a id="section-1"></a>

## 1. Main results

*Research supplement*

The monograph encodes a labeled graph as a Boolean truth table. Its cutoff writer has to choose a gate budget large enough on every YES graph and smaller than the table’s minimum circuit on every NO graph. A query that can combine every adjacency row looks considerably stronger than reading a single row. How many such answers does the writer need?

> On an explicit infinite sequence of graph orders N, every correct cutoff needs Ω(N) adaptive sums of arbitrary row functions modulo a fixed prime. With two-sided error, even the XOR of arbitrary functions of all rows costs Ω(N/log N) queries in the worst case.

The linear result also holds for randomized cutoffs that are always correct on either one of the two sides and have fixed positive success on the other. An exact algebraic description of a suitable comparison bit must involve interactions among Ω(N) rows. These statements place restrictions on the information available to the writer. Reading the complete graph and computing an unrestricted polynomial-time cutoff remains open.

### A second result answers a quantitative question in Chapter 4

For the translated graph families, the ordinary circuit upper bound for a cubic polynomial mask improves from $N^{41/51+o(1)}$ to $N^{4/5+o(1)}$. The quartic upper bound improves from $N^{77/89+o(1)}$ to $N^{49/57+o(1)}$. Both circuits must handle every valid seed and every field address. Pages [8](#page-8)–[10](#page-10) give the general fixed-degree bound.

Pages [11](#page-11)–[13](#page-13) treat hidden optimal covers, the 14-input benchmark and a triangle-sensitive one-bit allowance. Page [14](#page-14) gives two concrete targets for the unrestricted cutoff. The archive contains the full proofs and finite checks. The deterministic polynomial-time many-one reduction from SAT to a single explicit ordinary MCSP instance remains open. [Hirahara and Ilango](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

<a id="page-2"></a>
<a id="section-2"></a>

## 2. The graph writer and the test family

*Model*

Let H be the double subdivision of a connected simple cubic graph. Its N vertices have distinct labels. Write the sorted neighbors of label u, encoded as their integer labels plus one, into coefficient slots 3u, 3u+1 and 3u+2. Pad an unused slot with zero. The coefficients belong to the public polynomial basis of the first binary field K of order at least 6N. They specify $`P_{H}`$(X). The table is the binary coordinate inner product of z with $`P_{H}`$(x). Coordinate masks and interpolation recover every adjacency row.

Let C(H) be the minimum unrestricted fan-in-two Boolean gate count of the table. The source answer is YES when the minimum cover has size at most N/2+⌊√N⌋. A correct integer cutoff s obeys s≥C(H) on YES and s<C(H) on NO. A query modulo p returns the sum of $`f_{u}`$($`R_{u}`$) over labels u. Each $`f_{u}`$ is an arbitrary function of that complete row. The functions may depend on all earlier responses.

### An explicit source for communication lower bounds

Put four rails on a circle of 4t+1 layers. For each coordinate of two strings x,y, use four consecutive matchings given by $`r^{x_{i}}`$, $`s^{y_{i}}`$, $`r^{-x_{i}}`$, $`s^{-y_{i}}`$, where r rotates four positions and s reflects them. The final matching is the identity. A coordinate turns a rail halfway around exactly when both bits are one. After one lap, the total turn is a half-turn precisely when the binary inner product IP(x,y) equals one.

At the first layer attach rails 0,1 to one hub, rails 2,3 to another, and join the hubs. Duplicate this graph, joining each remaining degree-two vertex to its twin. It is connected and cubic. When IP=0 an odd longitudinal cycle remains. When IP=1 start with rail colors 0,0,1,1. The odd lap lands at a rail of the opposite color, so alternating colors around the wires is consistent. The hubs extend the coloring, and the twins receive opposite colors. Thus the core is bipartite precisely when IP=1. Each mutable row after subdivision belongs to one source bit.

### Four matchings for one coordinate with both input bits set

Each column names the next rail for the given incoming rail. Read the four columns from left to right.

| Incoming rail | First matching | Second matching | Third matching | Fourth matching |
| --- | --- | --- | --- | --- |
| 0 | 1 | 0 | 3 | 0 |
| 1 | 2 | 3 | 0 | 3 |
| 2 | 3 | 2 | 1 | 2 |
| 3 | 0 | 1 | 2 | 1 |

The marked path is $0\to1\to3\to2\to2$. With either input zero it returns to rail $0$.

<a id="page-3"></a>
<a id="section-3"></a>

## 3. Putting the cover boundary at the required order

*Construction*

For a cubic graph on n vertices, α≤n/2. Equality holds exactly in the bipartite case by counting the edges incident to a maximum independent set. Inserting a two-port block with independent-set optima (j,j,j,j−1) when neither, either, or both ports are forbidden increases α by exactly j. An old independent set extends by j. If both old ends are occupied after expansion, dropping one repairs the old edge and pays for the block’s loss of one.

Use the six-vertex $`K_{3,3}`$ with its port edge removed for the neutral block. It adds three to α. For the positive block use two adjacent ports, each joined to the subdividing vertex of a $`K_{4}`$ with one edge subdivided. This block has twelve vertices and adds five to α. Double subdivision adds the old edge count to both the minimum cover and independence numbers. Thus cover excess over half the final order equals the old cubic excess n/2−α.

> Set N=24⌈b²/24⌉. Insert b positive blocks and enough neutral blocks to reach N after double subdivision. For large integer b, ⌊√N⌋=b. The resulting graph is YES exactly for IP=1.

The input core has 32t+12 vertices. Take t a multiple of three, small enough to leave a linear run of neutral blocks. The number of neutral blocks is (N−128t−48−48b)/24. The four labels per old vertex can be assigned to the vertex and its three incident halfports. Inside the repeated blocks every interior sorted neighbor slot is a translate of a fixed slot. Coordinate bits of a translated code are periodic unions of intervals. Computing their geometric sums gives an O(log⁴ N) circuit for each regular baseline.

### What a few changed rows cost

At this field width, editing at most δN complete rows increases the ordinary minimum by O(δ log(2/δ)N)+o(N) for fixed small δ. A proof partitions the coefficient array into square blocks and shares partial XORs within each binary layer of field multiplication. The leading constant is uniform in δ. This is what lets a small positive fraction of changed labels stay below a chosen linear gate threshold. The detailed proof in the archive includes the circuit costs. [Binary bilinear rank of field multiplication](https://arxiv.org/abs/1003.1864)

<a id="page-4"></a>
<a id="section-4"></a>

## 4. Why short global transcripts have cheap and costly labelings

*Permutations*

Mark the old vertices in the neutral padding. Each mark has three private, fixed subdivision neighbors. Permute the M=Θ(N) marked labels. The permutations produce distinct graphs and distinct tables. For a fixed input and q frozen queries, the vector of their answers equals a constant plus the sum of $`w_{i,π(i)}`$ over marks i, for some vectors in $`F_{p}^{q}`$. A marked row identifies the physical mark at its label. A fixed neighbor’s row depends on the single label assigned to its mark.

### A short representative near every permutation

On a nontrivial cycle of π, bypass v by fixing it and sending its predecessor to its former successor. One can choose at least a third of all moved vertices with disjoint pairs of affected assignment rows. Any subset of those bypasses may be applied together. The changes in the vector of answers add.

In $`F_{p}^{q}`$, any list of more than (p−1)q vectors has a nonempty zero-sum subsequence. In the group algebra the augmentation ideal is generated by q elements $`X_{j}`$−1, each with pth power zero. Therefore a product of more than (p−1)q factors 1−$`X^{v}`$ vanishes. Without a nonempty zero subsum its coefficient at the identity would be one. A minimum-support representative of any answer vector can therefore move at most 3(p−1)q marks. Rebasing the weight matrix gives this distance bound from every starting permutation.

Each set of permutations giving the same answers consequently has size at least M! divided by the size of a radius-3(p−1)q ball. For q a sufficiently small multiple of N this supplies $2^{\Omega (N \log  N)}$ tables. Counting ordinary circuits forces one table above K=⌈κN⌉, for a small absolute κ. The representative near the identity has a table below K, by the sparse circuit bound and a small enough t/N. Freezing an adaptive path reproduces each answer in order.

A complete row read prescribes at most one marked assignment. Freeze the assignments from the row reads first and extend that partial bijection by moving at most 2q labels. The remaining symmetric group still supplies both representatives. This allows complete rows and modular measurements to be interleaved at unit cost.

> The graph’s YES or NO status is fixed across these labelings. A short transcript cannot tell whether its ordinary table lies below or above the same linear circuit threshold.

<a id="page-5"></a>
<a id="section-5"></a>

## 5. Consequences for exact cutoffs

*One-sided error and degree*

If the cutoff is perfectly correct on YES, simulate it at the identity labeling and declare YES on truncation. Every short YES path has a costly representative and must return s≥K. Canonical NO inputs are cheap, hence a correct completed NO path has s<K. Conversely, for perfect NO correctness choose a single public permutation costly on all positive source inputs. It exists by the factorial orbit count and a union bound over at most $2^{2t}$ input pairs. Default to NO on truncation. A short NO path has a cheap representative, while a correct short YES path at the chosen permutation has s≥K.

Alice and Bob can simulate an adaptive global query with two prime-field residues. All rows involving a source change depend on just one party’s bit. A monochromatic inner-product rectangle has at most $2^{t}$ input pairs because differences on one side are orthogonal to the span of the other. A protocol that recognizes a fixed fraction of either color without error on the other must communicate at least t−O(1) bits. Markov truncation with t=Θ(N) now gives Ω(N) expected queries on some input on the fallible side. Finiteness of each order permits a common probability-one set of tapes on the perfect side.

### An exact representation over any field

For every exact cutoff s, the bit 1[s≥⌈κN⌉] has row degree Ω(N). Row degree d means agreement on the admissible graphs with a sum of arbitrarily many functions, each depending on at most d complete labeled rows. On a private-label permutation, such a function is a polynomial of degree at most d in permutation-matrix entries.

If this polynomial vanishes on every permutation moving at most 3d indices, it vanishes on all permutations. Induct on support. At larger support choose d+1 disjoint bypasses. The alternating sum over their toggles vanishes term by term, because each monomial misses at least one bypass. Every nonempty toggle lowers support. This argument works in all characteristics.

A second cubic core uses a ring of three-column odd prisms with one rung removed per module. One controlled seam in each module can cross to make its two ports oppositely colored, or stay straight to retain a triangle. The graph is bipartite precisely at the all-zero input, under the chosen convention. For every nonzero input the comparator vanishes on small permutations, hence everywhere if d is small. At a permutation costly for the zero input the comparator must equal NOR on t=Θ(N) source bits. Its unique multilinear polynomial has degree t over every field.

This also covers exact queries that sum arbitrary functions of b rows per term. When a query has A possible field answers, Lagrange interpolation expresses each branch indicator in row degree at most b(A−1). Multiplying along a decision path and summing over accepting leaves bounds the comparator’s degree by the largest path total. That total must be Ω(N), even when the answer alphabets and row counts differ at each node.

<a id="page-6"></a>
<a id="section-6"></a>

## 6. Allowing mistakes on both sides

*Feedback padding*

For two-sided error, a completion chosen after seeing the coins cannot supply a common hard distribution. Instead use the same inner-product graph with t=Θ(N/log N) and give each neutral block a private switch. Place the two old ends u,v of an interior edge and their adjacent subdivision vertices at local positions 0,1,2,3. The switch transposes the last two labels. Each affected row reveals only that bit.

In a width-24 block with base divisible by eight, the sorted plus-one codes change by binary XOR 7,7,3,3 at coefficient offsets 0,3,6,9. For switch word d of length m=Θ(N), put S(T)=ΣdᵢTⁱ and let h be the initial number of vertex rows. The polynomial correction is $`X^{3h}`$(7+7X³+3X⁶+3X⁹)S($X^{72}$), where 3 and 7 denote field-coordinate words. Uniform bits give $2^{m}$ distinct tables for each source input. Almost all require more than g=⌊γN/log N⌋ gates for sufficiently small absolute γ.

### A distribution whose every table is cheap

Choose a random binary irreducible polynomial f of degree k and a random binary linear functional ℓ on its extension field. Set dᵢ=ℓ(αⁱ), with α the class of the indeterminate. Its reciprocal H satisfies HS=A+$`T^{m}`$B for binary polynomials A,B of degree below k. The recurrence cancels the entire middle of the product. Since k exceeds the writer’s field degree, H has no roots at any table address. [Alon, Goldreich, Håstad and Peralta](https://www.wisdom.weizmann.ac.il/~oded/PSX/aghp.pdf)

Take k a small fixed multiple of N/log N. Each short binary polynomial costs O(k) ordinary gates. Split it into square-root-length rows of baby powers and precompute all subsets of groups of ⌊(log₂ k)/4⌋ powers. Each row needs only O(√k/log k) field-word additions, and all rows together cost O(k log N/log k). The remaining multiplications and lookup preparation are o(k). Dense word evaluation similarly costs O(t+√N polylog N) for the arbitrary core prefix, using the binary layers of multiplication. Choose the constants in k and t after γ. Every feedback table then costs at most g.

### Transposing the middle labels

| Neutral-block labeling | Consecutive vertex labels on the path |
| --- | --- |
| Original | $0,2,3,1$ |
| Middle labels transposed | $0,3,2,1$ |

The numbers are offsets within one neutral block. In both panels the two end vertices are filled and the two middle vertices are hollow.

<a id="page-7"></a>
<a id="section-7"></a>

## 7. From parity bias to an expected-query bound

*Two-sided proof*

For a nonempty parity mask V of degree below m, its signed bias under feedback padding is Pr[f divides V]. Averaging the linear functional gives zero otherwise. At most (m−1)/k degree-k irreducibles divide V, and there are at least $`2^{k-1}`$/k to choose from for large k. Thus the bias is at most ε=2m/$`2^{k}`$.

On a fixed source and random tape, each global XOR is an affine equation in the switch bits. An arbitrary Boolean function of a single switch is affine in that switch. A full-row read also has at most two outcomes. A leaf of a depth-q adaptive tree imposes q or fewer parity equations. The product of their indicators has Fourier coefficient absolute sum at most one. Its probability changes by at most ε when uniform padding is replaced by feedback padding. Every decision event consequently changes by at most $`2^{q}`$ε.

Alice and Bob simulate the cutoff on public uniform padding. On inner product one, almost every table exceeds g. On inner product zero, feedback padding always produces a table costing at most g, and a short transcript has almost the same distribution on uniform padding. Hence the bit 1[s>g] would compute the inner product with bounded error on both colors.

To quantify this, truncate at q=⌊min(k/3,t/10)⌋. A worst-input expectation below q/48 adds at most 1/48 to the failure probability. The distributions differ by o(1) at this depth. Two communicated bits per query suffice, even for the raw full-row option, because the row is either public or determined by one party’s bit. This yields constant advantage with at most 2q+1 communicated bits.

The inner-product sign matrix W satisfies WWᵀ=$`2^{t}`$I. Cauchy–Schwarz bounds the absolute signed uniform mass of any rectangle by $2^{-t/2}$. A D-bit public-coin protocol has correlation at most $2^{D-t/2}$ by summing the rectangles on each fixed tape. At D≤t/5+1 this contradicts the constant advantage. [Chor and Goldreich](https://epubs.siam.org/doi/10.1137/0217015)

> Some graph therefore requires Ω(N/log N) expected queries with per-input success 2/3. This covers mixed access to full rows and global parity sums. Whether the two-sided bound can be raised to Ω(N) remains open.

<a id="page-8"></a>
<a id="section-8"></a>

## 8. Improving the cubic and quartic masks

*Polynomial masks*

Chapter 4 uses a different table. A seed supplies a polynomial f of degree at most h modulo the first prime p>N². The edge with identifier Nu+v is retained when the least residue of f(Nu+v) lies below the trial budget. On the stated repeated or connected consecutive-block graph families there are constantly many translated edge types. Each contributes a weighted sum of wʲ over accepted indices. The circuit must evaluate all seeds, including the validity test.

For h fixed at three or higher, introduce q extra powers of the block index in each coefficient row of the quadratic auxiliary. Here q is a nonnegative fixed integer. Write R(s)=s(s+1)/2 and put

```math
I=R(2h+q)+R(h+q)+R(q),\qquad J=h+3q+3.
```

On a block of B indices use the lattice of p²C₀+pC₁(y−f)+A(y−f)² with degree limits 2h+q, h+q and q respectively. Scale coefficient xⁱyʲ by BⁱNʲ/p². The basis is triangular in y and its scaled determinant is $B^{I} (N/p)^{J}$. Every sufficiently short vector vanishes integrally at every accepted point. Fixed-dimensional LLL gives a basis whose product of lengths is at most a constant times the determinant. [Lenstra, Lenstra and Lovász](https://doi.org/10.1007/BF01457454)

If the short relations have a common irreducible quadratic factor F, each is Uᵢ(x)F. Their leading coefficients in y do not vanish identically modulo p, by the normalized shortness bound. Hence the defining congruences modulo p² and p cancel the multiplier, coefficient by coefficient. Writing F=$`A_{F}`$y²+P₁y+P₀, its normalized discriminant D=(P₁²−4$`A_{F}`$P₀)/p² is an integer polynomial. If its degree is at least three, a nonzero coefficient and the scaling force the normalized length of F to be at least a constant times $`B^{3/2}`$/N.

### What the extra shifts buy

At most q+1 independent multiples of F can be present. In increasing degree order, k independent integral multipliers have degrees at least 0 through k−1. Their scaled norms contribute an additional factor $B^{k(k-1)/2}$ to the product lower bound. In fixed degree the norm of a product is at least a constant times the product of coefficient norms, by compactness and the absence of zero divisors.

<a id="page-9"></a>
<a id="section-9"></a>

## 9. The exponent and its numerical consequences

*Polynomial masks*

Choose B=⌊$`N^{\beta}`$/(log N)²⌋, at least one, where β is the smaller of 1/3 and the minimum, over integers 0≤k≤q+1, of

```math
\frac{J-k}{I-3k/2-k(k-1)/2}.
```

At k=0 the determinant tends to zero, so some relation is short. For k≥1, the determinant upper bound divided by the lower bound for k multiples of a quadratic with discriminant degree at least three is at most a constant times $`B^{I-3k/2-k(k-1)/2}`$/$`N^{J-k}`$. The logarithmic slack forces this ratio to zero. All surviving common quadratic factors have discriminant of degree at most two. A second relation with no common quadratic factor yields rational components or finitely many indices by resultants.

### Upper exponents, each with an additive o(1)

| Mask degree | Extra shifts | Earlier exponent | New exponent |
| --- | --- | --- | --- |
| $3$ | $1$ | $41/51$ | $4/5$ |
| $4$ | $1$ | $77/89$ | $49/57$ |
| $5$ | $2$ | $123/137$ | $181/203$ |

The wider lattice improves both previous formulas at every integer h≥3. For h≥9, already q=⌊h/2⌋ gives reciprocal block exponent at most 17h/8, strictly below both earlier reciprocals. For degrees three through eight the strict comparisons use direct rational arithmetic. The full inequalities and the replay are in the archive.

As h tends through fixed integers, take q=⌊(√5−1)h/2⌋. Then hβ tends to 2√5−4≈0.47214, improving the previous polynomial-denominator constant √2−1≈0.41421. With q/h→a=(√5−1)/2 the limiting value at k=q+1 is (1+2a)/(5/2+3a+a²). At this value the successive multiplier penalties satisfy β(q+3/2)<1, so the final k controls the minimum for large h. Differentiating the expression in a gives the displayed choice.

The quadratic mask still has the earlier upper exponent 15/23. The fixed-degree comparison above concerns h≥3. The ordinary size on arbitrary graph labelings and the gap for affine masks also remain open.

<a id="page-10"></a>
<a id="section-10"></a>

## 10. Computing every surviving contribution

*Arithmetic details*

For a rational component V(x)y=W(x), remove common polynomial factors after reserving denominator zeros. If Vf−W is nonzero modulo p, check its boundedly many roots in the block. Otherwise a nonconstant reduced denominator must take a signed divisor of the nonzero integer resultant Res(V,W) whenever W/V is integral. Enumerate divisors and test the candidate indices. A constant denominator gives fixed-degree congruences and boundedly many real interval conditions.

For an irreducible quadratic reserve the roots of its leading coefficient, including roots modulo p. At all remaining indices an accepted y gives the integer Z=(2$`A_{F}`$y+P₁)/p with Z²=D(x). Conversely a solution yielding integral y in the permitted range automatically has the original residue. Each x has at most one valid y and then one Z. A constant D gives rational branches. A quadratic D=ax²+bx+c gives (2ax+b)²−a(2Z)²=b²−4ac. The bounded norm-equation routine in the archive handles nonzero norms by primitive residue classes and two-dimensional lattice reduction. Zero norm splits into rational lines or a single point.

For linear D=ax+b, substitute x=(Z²−b)/a. Even when $`A_{F}`$ varies with x, the resulting y is rational in Z. A nonconstant reduced denominator again yields divisors of a resultant. A constant denominator gives polynomial congruences and interval bounds for both x and y. Their solutions form $N^{o(1)}$ disjoint progressions of Z. The usual fixed-degree root lifting, divisor bound and nonuniform factoring estimate cover polynomial-height inputs. [Lenstra and Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf)

Along such a progression the index x is an integer-valued quadratic. Split by parity to make the coefficients integral. For x(j)=a₂j²+a₁j+a₀ with values in [0,B), differences bound its coefficients and the length. Translate the linear coefficient modulo 2|a₂|. For each leading magnitude a=O(B), the O(a) remainders need O(1+B/a) prefix positions each. A shared collection of O(B²) weighted prefix entries, joined to all block queries by sorting, evaluates these progressions exactly. Geometric sums handle the linear case and w=0 is tested at exponent zero. Since β≤1/3, this cost fits N/B up to subpolynomial factors. This completes the $`N^{1-\beta +o(1)}`$ construction including the final mask dot product.

<a id="page-11"></a>
<a id="section-11"></a>

## 11. What a local cover selector must remember

*Nonlinear addresses*

Consider q gadgets whose choices range over the full product of alphabets of sizes Lᵢ. In block i port vᵢ,ₜ is ignored by the decoded Boolean function exactly at choice t. An ignored input can be toggled anywhere without changing the function. All decoders share one address map into M addresses, give zero at the empty input and one on graph edges. The decoded functions may otherwise be arbitrary.

Assume the port degrees are at most Δ, the different blocks’ sets of port neighbors are disjoint, and an essential port has an ignored neighbor. Require a positive singleton value for every essential port neighbor. Maximality of all ignored independent sets gives these last two properties. When each neighboring vertex’s ignored status depends only on its own block, the following bound holds.

```math
\log_2 M\ \ge\ \frac{1}{\Delta}\sum_i\log_2 L_i.
```

For one block, a neighbor has a profile C consisting of the choices where it is ignored. Every profile is proper since this neighbor touches a port ignored at some choice. Let Xₜ contain the distinct profiles containing t, and Yₜ the profiles of the neighbors of port t. Then Xₜ and Yₜ are disjoint, |Yₜ|≤Δ, and Xₛ meets Yₜ for every s≠t. In a random ordering of profiles the events “every element of Xₜ precedes every element of Yₜ” are disjoint. Their probabilities give the set-pairs inequality. It implies the average of log₂(1+|Xₜ|) is at least (log₂ Lᵢ)/Δ. [Bollobás](https://doi.org/10.1007/BF01904851)

Choose a maximizing baseline per block, then use the empty probe or one baseline-ignored neighbor from each profile. Two different tuples of probes are distinguished by changing just one block. In every other block their probes remain ignored. Thus the unions of the probes require distinct addresses, proving the product estimate.

If a neighboring status may depend on at most k other fixed coordinates, independently retain each block with probability 1/(k+1) and discard probes affected by other retained blocks. Averaging and a lower chord bound for the logarithm preserve a factor $`k^{k}`$/$`(k+1)^{k+1}`$ of the result. For fixed degree and locality this rules out compressing qb independently selectable bits to $2^{o(qb)}$ addresses. The complexity of extracting one optimum from an unrestricted nonlinear encoder remains open.

The proof can also measure actual changes at a baseline. For each representative count other parameter directions along which its ignored status can change with that one coordinate varied. The same thinning argument lower-bounds the profile-weighted mean of this count by (Σᵢ log₂ Lᵢ)/(eΔ log₂ M)−1. This necessary sensitivity condition allows overlapping neighborhoods and imposes no fixed bound on a vertex’s global parameter dependence.

<a id="page-12"></a>
<a id="section-12"></a>

## 12. A constraint on the 14-input benchmark

*Finite circuit structure*

The monograph’s 14-input tables have the same ordinary minimum by an input permutation. For either table, a circuit made entirely from essential nonlinear binary gates needs at least 27 gates. An unrestricted 25-gate realization, if it exists, must contain at least two XOR or XNOR gates. The unrestricted interval remains 25 through 84.

Each address is a six-bit code, with 40 valid codes. Two mode bits select equality, old adjacency, directed incidence or triangle adjacency. The equality and graph sections make every primary binate. For each pair, the full-support two-bit sections either include parity or display different exceptional corners. For a pair involving an address bit, parity occurs or both corner coordinates vary. Equality gives this for pairs of address bits. For a mode and an address, use the non-equality mode’s zero diagonal and its essential dependence on that address bit. The explicit graph and all pair cases are detailed in the archive.

Trace the unique-use path from each primary until its first branching signal or the output. Two primaries reaching the same stopping signal have a first merger. If both incoming paths and that gate are nonlinear, all full-support sections have one fixed exceptional corner. A terminal all-nonlinear path makes its primary unate. Both possibilities are excluded. Thus a fully nonlinear circuit needs 14 different branching signals, whereas a connected g-gate circuit on 14 primaries has branching excess g−13. This forces g≥27.

At 25 gates the branching excess is twelve. With a single affine gate, only one group may merge or end at the output. Three primaries in that group would force a nonlinear merger with a fixed corner coordinate for a pair involving an address bit. Thus two terminal primaries must merge at the sole affine gate. If their nonlinear premerger paths have lengths a,b, deleting the paths and taking a Boolean derivative gives upper bounds 23−b and 23−a on the respective derivative sizes. The monograph reports lower bounds of 23 for all derivatives, forcing a=b=0. A direct exclusive XOR of the two primaries removes an input under their affine shear, contradicting the reported full support of all those shears.

The original row file, labeling and 84-gate witness were unavailable in the attached material. The 27-gate restricted bound uses the four-mode construction alone. The two-affine-gate conclusion additionally uses the monograph’s reported derivative and shear data. The finite replay constructs independent controls and checks the pair and path statements; the exact ordinary size is unresolved.

<a id="page-13"></a>
<a id="section-13"></a>

## 13. A smaller allowance on triangle-rich cubic cores

*One-bit incidence writer*

Let t be the fraction of vertices of a connected simple cubic core lying in triangles. For its double subdivision H on N vertices, a deterministic polynomial-time one-bit writer attains τ(H)−1+c(t)N gates with

> $c(t)=\frac{1000007}{60676744}(1-2\eta t)$. For all such cores $\eta=\frac{2179299}{3145001000}$. For vertex-disjoint triangles $\eta=\frac{97}{7500}$.

The previous fixed bound is c(0)≈0.0164809. An independent set I in the core yields a cover OR exceeding the optimum gate count by α−|I|. The improvement comes from a better cut guarantee at vertices on triangles, which increases the independent set obtainable from that cut. The global optimum coefficient over all cubic cores remains open.

### Certifying the local number

At a vertex i of an isolated triangle i,j,k let ℓ be the third neighbor. Use the hyperplane rounding and local improvements of Halperin, Livnat and Zwick. Take θ to be the angle between i and ℓ, and 2u the angle between j and k. Pairwise sign probabilities give the vertex an expected score at least 1+(2u+θ−$`\theta_{j\ell}`$−$`\theta_{k\ell}`$)/(6π), against SDP contribution 2/3+(1−cos θ)/4. The triangle constraint fixes the angle between i and the negative bisector of j,k. Two metric inequalities bound how far both j,k can lie from ℓ. These facts reduce the ratio check to two angular parameters. [Halperin, Livnat and Zwick](https://www.cs.tau.ac.il/~zwick/papers/cubic-MAXCUT-SODA.pdf)

A rational interval certificate covers all 2,097,152 cells of that domain, proving a local ratio of at least 119/125. The all-core nontriangle estimate 0.9326 remains a published input. The gain for isolated triangle vertices is at least (2/3)(119/125−0.9326)=97/7500 each before the fixed rounding slack.

Shared triangles form diamonds apart from K₄, which is solved directly. Conditional on the colors at its two external terminals, a diamond contributes exactly five plus a signed equality edge. Packing nonadjacent diamonds gives one cut bound. In a second bound, switch the middle edges between diamonds in two copies of the graph, apply the isolated-triangle result, restore the edges and keep the better copy. The larger bound yields the stated η. The replay checks 4,612 conditional optima in these replacements. [Cubic independent-set approximation](https://doi.org/10.1007/S002240000113)

<a id="page-14"></a>
<a id="section-14"></a>

## 14. Two routes to the unrestricted cutoff

*Open research problems*

The sketch lower bounds allow unlimited work between queries. An algorithm with access to the entire ordered graph can still read every row in polynomial time. Two specific conditions would bridge that gap.

### Can the ordinary minimum be certified on a hard family of NO inputs?

Seek a polynomial-time SAT-to-graph map that preserves the square-root YES condition and whose NO images admit polynomially short, sound certificates of their exact ordinary gate counts. An unrestricted polynomial-time cutoff would then give an NP verifier for UNSAT. It would compute the cutoff and check that the certified minimum strictly exceeds it. Every NO input would have a certificate. A sound certificate could never pass on a YES input.

The certificate only needs to exist on the negative side, which gives this approach more room than computing circuit minima on every graph. Its lower-bound part must reach the exact cutoff boundary. A one-gate deficit can already matter if the writer returns the true minimum minus one.

### Can two ordinary tables have equal size while their graphs straddle the cover boundary?

For same-order labeled graphs, an identity $`P_{H′}`$(X)=$`P_{H}`$(X+c) preserves the minimum ordinary gate count. In the public binary basis the translation complements a fixed subset of input bits and is reversible. If exactly one of the graphs is YES, its cutoff must exceed the other’s cutoff. A polynomial construction encoding a hard complementary promise into this orientation would therefore turn two cutoff calls into a decision procedure for that promise.

There is a concrete first test at c=1. The transformed constant coefficient is the XOR of the plus-one codes of all old cubic vertices, since degree-two codes occur evenly. That word must be a legal first neighbor. All the transformed rows must then be valid, sorted and reciprocal, and the two graphs must have different cover answers. Finding an admissible pair or deriving an invariant against it precedes any hardness conclusion.

### A narrower numerical target

An Ω(N) two-sided parity bound would follow from a sufficiently cheap field-word evaluator for fixed binary polynomials of degree cN, with gate cost a(c)N/log N where a(c) tends to zero. The verified four-rail layout expresses both source strings by translated binary coefficient patterns. The archive also gives a separate way to increase the hard label entropy using layered permutations. Both circuit constructions remain open.

### Proof notes and reproducibility

The [replay guide](../replays/global-queries/README.md) describes the programs and their scope. The [verification transcript](../replays/global-queries/verification.md) records the finite checks.

- [Global row queries and one-sided cutoffs](../replays/global-queries/global-row-cutoffs.md)
- [Feedback padding and two-sided error](../replays/global-queries/two-sided-feedback.md)
- [Answer alphabets and mixed access](../replays/global-queries/bounded-alphabets.md)
- [Wider quadratic lattices for translated polynomial masks](../replays/global-queries/multiple-relations.md)
- [Bounded norm equations for lattice enumeration](../replays/global-queries/prerequisites/bounded-norms.md)
- [Local selectors and product covers](../replays/global-queries/selector-product.md)
- [Affine gates in the 14-input benchmark](../replays/global-queries/cubic-affine-gates.md)
- [Triangle-sensitive cubic approximation](../replays/global-queries/cubic-triangles.md)
- [Rational certificate for the angular estimate](../replays/global-queries/triangle-ratio.md)
- [Two open routes to unrestricted cutoffs](../replays/global-queries/ordinary-open-problems.md)
