[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-02-section-5"></a>

#### 5. One gate above the lower bound

**Theorem 2.** Keep the hypotheses of Theorem 1 and set $L = p + k - 1$. The inequality $`C ( 1_{S}) \le L + 1`$ holds exactly for affine sets with the following property. From a basis of their original parity-check columns one can generate every column by two-term sums, using at most one additional vector in the column span. A missing auxiliary vector may be taken to be the sum of two original columns. Every nonlinear support satisfying the hypotheses requires at least $L + 2$ gates.

The code test first tries the original column set. If that fails, it tries each of at most $`p ( p - 1)`$/2 pair sums as an auxiliary column. It still runs in $2^{p}$ poly($p$) time on the explicit table. The converse direction is immediate from Theorem 1. Adjoining a distinct nonzero column increases length and dimension by one and yields a code at its floor $L + 2$. Set the extra coordinate to zero. This recovers the original coset and removes at least one gate reading the essential new input.

##### A stronger read-once lemma

In a tree cut at its shared signals, give every boundary-leaf occurrence and the root demand its own formal bit. These bits can be partitioned among a *validity test* and the individual private coordinates, with unused bits permitted. The test is true exactly when the demanded level has one private solution. When true, each private coordinate of that solution is a function of its own assigned bits. This assertion includes settings outside the eventual set of feasible circuit patterns.

With no private leaves the test compares the computed value with the demand. A single private leaf equals the demand. At a gate with one private child, write $u$ for the value of the boundary-only sibling and $b$ for the demand. An XOR-type gate passes $b \oplus u$ ⊕ constant down as the new demand. Replace the child’s demand occurrence by that whole bundle. For a nonlinear gate, exactly one value of $u$ enables a bijection in the private child. Any other value gives zero or at least two solutions. Assign the enabling test to validity and pass $b$ ⊕ constant down.

With two private children, uniqueness requires the fixed singleton corner of a nonlinear gate, by the preceding read-once argument. Test its required root value and recurse separately with the two fixed child demands. An XOR-type gate here has no unique preimage. The subtrees use disjoint leaves, proving the partition by induction. Finally tie occurrences belonging to the same shared signal. Each occurrence retains its assigned role.

##### The case of one signal with three uses

If the circuit has $L + 1$ gates, its excess fan-out is $k + 1$. With $k$ shared signals, all patterns occur and one shared signal has three uses. Every other pattern direction flips a fixed triple. Subtract these linear contributions. Only one binary variable remains, so the last direction is constant too and flips three or four positions. The earlier pivot argument still applies. A weight-four step expresses a pivot column as a sum of three known columns. Form the sum of two of them as the single auxiliary vector.

<a id="supplement-02-section-6"></a>

#### 6. When half the shared patterns occur

It remains to treat $d = k + 1$ shared signals, each with two outgoing uses. Exactly half of the $2^{d}$ patterns are feasible. Call this set $P$. A pattern belongs to $P$ exactly when every tree has a unique private solution. A nonempty product cannot have a second assignment because its words have distance at least three. The validity tests of the stronger lemma therefore describe $P$ exactly.

Each shared bit $`\sigma_{j}`$ has three formal occurrences, one root demand and two boundary leaves. Let $B$ contain every index that has an occurrence assigned to validity. Membership in $P$ depends only on these bits. For $j$ in $B$, at most two occurrences can affect private coordinates, so two patterns differing only at $j$ cannot both be feasible. Exactly half of the cube is feasible, hence each pair along each such direction has exactly one member in $P$. It follows that $B$ is nonempty and

> $P$ = { σ | $`\oplus_{j \in B}`$ $`\sigma_{j} = b`$ } for a constant $b$.

Indeed its indicator toggles along every direction in $B$ and stays fixed along the others. Write $A$ for those other indices. Each flip in $A$ stays feasible, so it changes a fixed triple of private coordinates. Subtract those constant linear contributions, equivalently examine the slice on which the $A$ bits are zero.

##### The constrained bits enter each private coordinate as at most one literal

For $j$ in $B$, let $`D_{j}`$ be the set of private coordinates to which its occurrences were assigned. It has size at most two. Flipping any two distinct $B$ bits stays feasible. If both were assigned to coordinate $i$, the union of their destinations has at most three positions. Distance forces the pair flip to change all three, including $i$, on every feasible pattern.

Three distinct $B$ bits cannot be assigned to one coordinate. The three pair flips among them compose to the identity, yet that coordinate would toggle three times. Thus a coordinate depends on at most two of these bits. For $\lvert B\rvert \ge 3$, the projection of the parity hyperplane onto any two bits is full. If two occur at the coordinate, their local function satisfies $f ( x$ ⊕ 1, $y$ ⊕ 1) = 1 ⊕ $f ( x , y)$. Its two independent truth values give just the four signed projections. With $\lvert B\rvert = 2$, the feasible pair has only one free bit, so any varying coordinate can use a literal of an assigned member of the pair. With one constrained bit its value is fixed.

We have proved affinity of the entire decoded word. More precisely, it has the form $c$ + ∑ $`\sigma_{j} v_{j}`$ on $P$. For $j$ in $A$ the vector has weight three. The $B$ vectors have weight at most two, their supports are disjoint, and any selected coordinate lies among the destinations of that bit’s occurrences.

<a id="supplement-02-section-7"></a>

#### 7. Where the auxiliary column comes from

Order the shared signals topologically and let $h$ be the last index in $B$. All indices except $h$ have distinct private pivots. For $j$ in $A$, flip its bit alone. For $j$ in $B$ other than $h$, flip its bit together with $h$. In either case all settings earlier than $j$ are fixed, yet both demands of its private tree occur with unique solutions. That tree has exactly one private input, and that input toggles. Call it $`i_{j}`$.

The tree for $j$ sees only earlier boundary signals and its own demand. The formula for its pivot therefore uses no later index. For a constrained $j$ the paired flip forces its pivot’s chosen literal to be $`\sigma_{j}`$ up to sign, since $h$ is absent. For a free $j$ the single flip puts its pivot in $`v_{j}`$. Substituting the parity equation for $`\sigma_{h}`$ gives a triangular basis of $k$ directions for the affine code. They are $`v_{j}`$ for free $j$ and $`v_{j} + v_{h}`$ for constrained $j \ne h$. The added summand has no pivot earlier than $h$. Thus the original nonpivot check columns are a basis by the same first-pivot argument as before.

##### Generate the columns in reverse order

Let $H$ be the parity-check matrix of the direction space. A free vector $`v_{j}`$ has zero syndrome. All constrained vectors have the same syndrome $t$ = *H v*$`{}_{h}`$, since flipping any two gives a code direction. Start with the nonpivot columns and run the signal order backwards.

A free pivot is the sum of its two previously available partners. At index $h$, every position of $`v_{h}`$ is already available. Produce $t$ as their sum. There are at most two such positions. Each remaining constrained pivot is then $t$ or the sum of $t$ and one available column. If $\lvert B\rvert = 1$, take $`v_{h} = 0`$ and there is no constrained pivot to generate. If $`\lvert B\rvert \ge 2 , v_{h}`$ cannot be zero because the paired flip with any other constrained bit must have weight at least three. The simplicity of $H$ then gives $t \ne 0$. A sum already present can simply be reused. This proves necessity in Theorem 2 with an original basis and at most one missing pair sum.

##### A family that needs the extra gate

Take two copies of every bit of an even-parity $`s`$-bit word, for $s \ge 3$. The resulting code has length $2s$, dimension $s - 1$ and minimum distance four. Its code directions all have weight at least four, so Theorem 1 excludes the floor. A circuit checks $s$ pairs for equality, calculates parity in $s - 1$ gates and conjoins all conditions with $s$ gates. Its exact size is $3s - 1$. An ordered basis with all but one vector of weight three would miss this entire family.

<a id="supplement-02-section-8"></a>

#### 8. NP-completeness when the input is a graph

Let a connected simple graph have $v$ vertices and $p$ edges, with $v \ge 2$. Give each edge an input bit. The output is one if every vertex has even degree in the selected edges. This is one ordinary Boolean function with unrestricted fan-out. Supplying the graph specifies the entire function using polynomial space in $p$.

Its parity-check matrix is the binary vertex-edge incidence matrix with one vertex row removed. Its rank is $v - 1$. A basis is a spanning tree. Three columns sum to zero exactly when their three edges form a triangle. Both statements follow because a dependent edge set contains a cycle, and the omitted parity check is the sum of the others. A nonzero even subgraph of a simple graph has at least three edges. A tree gives a singleton code whose indicator is the all-zero test.

> The cycle-space indicator reaches $2p - v$ gates exactly when some spanning tree generates every edge by completing triangles.

In a connected graph this is precisely weak triangle saturation with $v - 1$ initial edges. Triangle completion cannot join components, so a successful initial set of that size must itself be a spanning tree. Tancer and Tyomkyn prove NP-hardness of deciding this condition on connected graphs. A tree and an ordering of the added edges give a polynomially checkable YES certificate. Together with Theorem 1 this proves NP-completeness of the stated $graph-input$ circuit-size test. [Tancer and Tyomkyn, Theorems 1 and 3](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/note-on-the-computational-complexity-of-weak-saturation/F5D93134697F6E76099CCBA449E807D4).

##### A two-gate gap on succinct inputs

Make two copies of the graph and identify their omitted vertices. The two column configurations now lie in complementary direct summands. If a tree generates the original graph, bases in both copies generate the doubled graph. Otherwise one auxiliary vector cannot suffice. By Theorem 2 we may start with an original basis, which splits into bases of the two summands. An auxiliary in one summand leaves the other copy’s closure unchanged. A mixed auxiliary can first be obtained only as the sum of its two unique pure components, which must both already be present. Its only use with a pure column that gives another pure column exchanges those same two components. Thus it adds no pure column. This proves NP-hardness of distinguishing the doubled floor from at least two gates above it.

For example, two 4-cycles meeting at one vertex have floor nine. Neither 4-cycle has a triangle, so eleven gates are necessary. Six equality tests and five conjunctions attain eleven. For the general graph reduction, writing the explicit table costs $2^{p}$ bits. The one-extra algorithm is polynomial in this table length. A polynomial-size explicit encoding retaining the same promise and cutoff would therefore imply P = NP.

Of the 728 connected labelled graphs on five vertices, 556 reach the floor. The replay tests triangle completion and column generation independently on each graph.

<a id="supplement-02-section-9"></a>

#### 9. A lower bound that also uses minimum distance

The distance assumption gives a second estimate for supports of arbitrary cardinality. Let $M \ge 2$ words of length $p$ form a set $S$ of minimum distance δ ≥ 3. Then

```math
C ( 1_{S}) \ge p + \lceil log_{2} M\rceil  + \delta  - 4
```

For δ = 3 this recovers the cardinality bound. The estimate is exact for every two-word support at distance at least three.

##### Keep the larger cofactor until two words remain

Start with a minimum circuit. While more than two words remain, first remove any coordinate on which they all agree by fixing it to that bit. Each such coordinate is essential to the current indicator, so at least one gate disappears. The surviving rows stay the same distance apart.

Now each remaining coordinate takes both values among the words. For any two coordinates, the four sets of suffixes allowed by their four settings are pairwise disjoint. A suffix shared by two settings would give two words at distance at most two. At least two of the four sets are nonempty. If just two are nonempty, the empty set gives a third distinct residual. If three or four are nonempty, there are already three distinct residuals.

Take a first gate of the normalized circuit. If its two primary inputs each fed only that gate, their four settings could transmit only two different residuals. Thus one of them feeds at least two distinct gates. Fix this input to retain the larger half of the accepted words. Its two readers become unary or constant, saving at least two gates. Renormalize and repeat. Each such step strictly decreases the number of words, and the larger half of at least three contains at least two. If $t$ steps of this kind occur before two words remain, then 2 ≥ $`M`$/$`2^{t}`$, so $t$ ≥ ⌈$`log_{2}`$ $`M`$⌉ − 1.

Suppose the final pair differs in $h$ ≥ δ of its $p′$ remaining positions. Fixing its common coordinates costs at least $p′ - h$ gates. On the differing coordinates, input signs turn the pair into the all-zero and all-one words. Schnorr’s exact all-equal bound is $2h - 3$. Conjoining the common literals attains the resulting pair bound $p′ + h - 3$. The preceding restrictions have saved at least $p - p′ + t$ gates, which proves the estimate. [Schnorr, The combinational complexity of equivalence](https://www.sciencedirect.com/science/article/pii/0304397576900736).

##### The 24-bit example in §5.15

Multiply each binary polynomial of degree less than 12 by $x^{11} + x^{9} + x^{7} + x^{6} + x^{5} + x + 1$, then append a parity bit to the 23 coefficients. The replay counts 1, 759, 2,576, 759 and 1 words at weights 0, 8, 12, 16 and 24. Linearity gives δ = 8. The inequality yields **24 + 12 + 8 − 4 = 40 gates**, improving the monograph’s lower bound of 39 for this same table. The next argument gives 46.

For the binary simplex code taking all nonzero linear forms on $d$ message bits, $p = 2^{d} - 1 , M = 2^{d}$ and every nonzero word has weight $2^{d-1}$. For $d \ge 3$ the bound gives $p + d + 2^{d-1} - 4$ gates.

<a id="supplement-02-section-10"></a>

#### 10. A bound from both a code and its projections

**Theorem 3.** Let $S$ contain at least two length-$`p`$ words at minimum distance at least five. Suppose its projection onto any set of fewer than $h$ coordinates is the entire cube there, with integer $h \ge 2$. Put $k$ = ⌈$`log_{2} \lvert S\rvert`$⌉. Then

```math
C ( 1_{S}) \ge 2p - 1 - \lfloor (p - k)/h\rfloor
```

For a linear code one can take its dual minimum distance as $h$. A missing pattern in a projection means that the projected linear space is proper. A nonzero linear form vanishes on it, giving a dual word supported on those coordinates. Translation preserves the conclusion for cosets.

##### How far one can move inside the validity formula

In the stronger read-once lemma, the validity predicate itself is read-once in its formal occurrences. For a tree with no private variables, compare its boundary formula with the root demand. At a private leaf validity is constant. At a one-private-child XOR pass the XOR of the demand and the disjoint sibling formula downwards. At a one-private-child nonlinear gate conjoin the sibling’s enabling test with the child test and pass a signed demand. At a two-private-child nonlinear split conjoin the demand test with both fixed-corner child tests. At a two-private-child XOR validity is identically false. Each step uses the demand at most once and combines tests on disjoint formal occurrences. Taking the conjunction over all cut trees preserves this read-once property.

For donor $j$ write $`r_{j}`$ = fan-out − 1. Its root demand and its uses supply $`r_{j} + 2`$ tokens. Let $`b_{j}`$ count tokens allocated to validity and $`a_{j}`$ those allocated to decoded coordinates. Their sum is at most $`r_{j} + 2`$. If $`b_{j} = 0`$ its bit may be flipped in any feasible pattern. Its two decoded words must be distinct, so $`a_{j} \ge 5`$.

Fix every donor except those with $`r_{j} = b_{j} = 1`$. The remaining validity formula is read-once in the actual donor bits. If it had two satisfying patterns, it would have a pair differing in at most two bits by the lemma on §2. Each of those bits affects at most two private coordinates. The two decoded words would differ in at most four positions. Thus each fixing yields at most one word. At least $k$ donors have ($`r_{j} , b_{j}`$) different from (1, 1).

##### Why the bound needs information in both directions

Minimum distance limits how many accepted words the validity formula can encode with single occurrences. Full projections limit how many input coordinates can be decoded from shared bits with few occurrences. The second count is on the next page.

<a id="supplement-02-section-11"></a>

#### 11. Counting the bits that decode a projection

Group each donor’s $a$ data occurrences into pairs and a possible singleton. Allow one separate bit for each such group. The original decoded values occur when all copies of the same donor agree. This relaxation supplies $B$ = ∑⌈$`a_{j}`$/2⌉ bits, each affecting at most two output coordinates. There are $P$ = ∑⌊$`a_{j}`$/2⌋ pairs.

Make a graph on the $p$ decoded coordinates. A bit used at two different coordinates is an edge. Charge a bit used at only one coordinate to that vertex, and disregard unused bits. A component with $v$ vertices uses at least $v - 1$ bits from distinct edges. If the number is below $v$, the component is a tree, using exactly $v - 1$ bits. Its coordinates can realize at most $2^{v-1}$ patterns, so the projection hypothesis forces $v \ge h$. Such a component consumes at least $h - 1$ of the pairs. There are at least $p - B$ such components, since each contributes a deficit of exactly one. Hence

```math
(h - 1 ) p \le  (h - 1 ) B + P
```

A donor with $a$ data slots contributes ($h - 1$)⌈$`a`$/2⌉ + ⌊$`a`$/2⌋ to the right side. A (1, 1) donor has $a \le 2$ and contributes at most $h$. Any other donor with $r = 1$ has $b \ge 2$ and $a \le 1$. With $r = 2$ it must have $b \ge 1$ since four slots cannot change five coordinates. It has $a \le 3$. For $r \ge 3 , a \le r + 2 \le 2r - 1$. In all three cases its contribution is at most $hr - 1$. At least $k$ such discounts occur. Since ∑$`r_{j} = g - p + 1`$, rearranging and rounding proves Theorem 3.

##### A 46-gate lower bound for the 24-input benchmark

The 12 generating rows in the polynomial construction are pairwise orthogonal, including each row with itself. Their dimension is 12, so the code equals its dual. The weight counts on §9 give both minimum distances equal to eight. Thus the indicator needs at least **48 − 1 − ⌊12/8⌋ = 46 gates**.

More generally a proposed binary generator matrix and coset offset require O($`p`$²) proof bits. A deterministic verifier computes the primal and dual weight minima by enumeration, compares membership with every supplied table row and applies Theorem 3. Its time is $2^{p}$ poly($p$), polynomial in the explicit input size. This verifies a global lower bound on unrestricted circuits without enumerating circuit descriptions. Its cutoff grows linearly in $p$.

<a id="supplement-02-section-12"></a>

#### 12. Excluding a 46-gate circuit

For the 24-bit code, assume equality at 46 gates. The total excess $e$ = ∑$`r_{j}`$ is 23. Write $Q ( a)$ = 7⌈$`a`$/2⌉ + ⌊$`a`$/2⌋. Then 168 ≤ ∑$`Q ( a_{j})`$. A (1, 1) donor in the previous proof has allowance $8r$, every other donor has allowance $8r - 1$, and at least 12 donors have the latter allowance. The total slack over 168 is therefore at most 8 · 23 − 12 − 168 = 4.

In this paragraph $r , b , a$ refer to one donor. A donor with $b = 0$ must change at least eight coordinates. For $r = 1$ the only possible profiles are ($b , a$) = (1,2), (1,1) or (2,1). Any remaining profile loses at least seven from its allowance. For $r = 2$ only (1,3) survives, since $`Q`$(2) = 8 and the allowance is 15. For $r = 3$ a zero-guard donor has only five slots and is impossible. With a guard it has at most four data slots, losing at least seven. For $r \ge 4 , a \le r + 2 \le 2r - 2$, so $Q ( a)$ ≤ 8($r - 1$), again losing at least seven.

| Type | Excess r | Validity b | Data a | Count |
| --- | --- | --- | --- | --- |
| Controller | 1 | 2 | 1 | $H$ |
| One occurrence in validity | 1 | 1 | 2 or 1 | of which $u$ have one data slot |
| Three data slots | 2 | 1 | 3 | $m$ |

The surviving profiles give ∑$`Q = 184 - H - m - u`$, so $H + m + u \le 16$. Call all noncontrollers middle signals. Fix the $H$ controller bits. The global validity formula is read-once in the middle signals. Two distinct feasible patterns in this fiber would give a feasible pair differing in at most two middle signals, hence in at most six decoded coordinates. Distance eight forbids this. There is at most one solution per controller setting, and exactly 4,096 controller settings are feasible.

##### Decode the middle signals a second time

Apply the stronger read-once lemma to this same validity tree with the middle signals as private variables and the two occurrences per controller as boundary bits. The new validity test specifies a unique middle solution. Every controller contributes at least one occurrence to this test. Otherwise it could flip freely, changing at most its one directly decoded coordinate and two middle signals, each of which changes at most three coordinates. This would give two codewords at distance at most seven. Thus a controller can influence at most one middle signal through its other occurrence.

<a id="supplement-02-section-13"></a>

#### 13. The packing obstruction on the controller bits

Call a controller low if it can affect no middle signal with three data slots. For two feasible controller settings a single low controller can account for at most three changed primary coordinates, and any controller for at most four. These are bounds on the union of the fixed destinations of the changed tokens. They apply even if changing just one controller would leave the feasible set. Distance eight rules out neighboring feasible settings and every pair at distance two using a low controller. A pair at distance two that controls the same three-slot signal changes at most 2 + 3 = 5 coordinates. Thus any feasible pair at distance two must control two distinct three-slot signals.

The paired-data graph on §11 has exactly 23 available bits after splitting. Indeed a three-slot donor yields two bits and contributes two units of excess. Each other donor yields one bit and contributes one. There are 24 vertices, so some component is deficient. It is a tree on at least eight coordinates and uses only pairs. Every pair comes from a middle signal, with at most one pair per such signal. Projection onto any seven of these vertices is full. Therefore at least seven distinct middle signals vary among the accepted words. At most $m$ of them have three slots. Each varying middle signal requires a controller occurrence, and no controller can affect two middle signals. Hence at least 7 − $m$ controllers are low.

> The 4,096 feasible settings have disjoint radius-one neighborhoods along the low directions. Thus 1 + 7 − $m \le 2^{H-12}$.

There must be at least 12 controllers. For $H = 12$, 13 or 14, the left side is at least 4, 5 or 6 respectively since $m \le 16 - H$. The right side is 1, 2 or 4. At $H = 15$ or 16 there is at most one three-slot signal. Then every distance-two pair of feasible settings is excluded, so ordinary radius-one balls are disjoint. This would require $H + 1 \le 2^{H-12}$, false at 15 and 16. No further value of $H$ is possible. The assumed 46-gate circuit cannot exist.

##### A range for the benchmark

The scalar indicator of the supplied 24-bit code therefore needs at least **47 gates**. A systematic encoder using 35 shared XORs, followed by 12 equality tests and 11 conjunctions, gives an upper bound of **58 gates**. The companion replay supplies its gate list and tests every one of the 16,777,216 input words. These two bounds use the same polynomial generator, coordinate order and full two-input Boolean basis.

<a id="supplement-02-section-14"></a>

#### 14. Perfect codes at the minimum

A binary one-error-perfect code has disjoint radius-one balls covering its ambient cube. If its length is $p \ge 3$, the ball size $p + 1$ divides $2^{p}$, hence $p = 2^{r} - 1$. Its cardinality is $2^{p-r}$ and its minimum distance is at least three. Any affine such code has exactly $2^{r} - 1$ distinct nonzero parity-check columns in binary $`r`$-space. They are all the nonzero vectors, which identifies a Hamming code up to coordinate permutation and translation. [Hamming’s construction](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x).

Starting from the $r$ units, split off one nonzero coordinate of each vector of weight at least two. Both summands have lower weight. The closure test therefore succeeds at every Hamming length. Theorem 1 also gives the converse among all perfect codes of that length.

> The minimum is $2p - r - 1$. Exactly the affine Hamming codes attain it.

For length seven, begin with columns 1, 2 and 4. The sums 1 ⊕ 2, 1 ⊕ 4, 2 ⊕ 4 and 3 ⊕ 4 add columns 3, 5, 6 and 7. Processing these additions backwards takes eight XOR gates, two per added column. The remaining three syndrome bits must all be zero, which takes two more gates. This is an optimal ten-gate membership circuit.

##### How a perfect code can carry an arbitrary Boolean function

Put $m = 2^{r} - 1$ and let $`H_{m}`$ be the Hamming code whose check columns are the numbers 1 through $m$ in binary. The $m - r$ nonunit positions are information coordinates. Their values can be assigned freely and determine the unit positions uniquely. Choose $n \le m - r$ of these, indexed by $I$. For any Boolean $f$ on $n$ bits define a length-($2m + 1$) code by the Vasil’ev construction. [Hergert on Vasil’ev codes](https://doi.org/10.1007/BFb0062993).

$`S_{f}`$ = { ($u , u + y$, parity($u$) + $`f ( y_{I})`$) | $u$ ∈ {0,1}$`{}^{m} , y \in H_{m}`$ }.

Two distinct words with equal $y$ differ twice in each changed $u$ position and also in the last bit for an odd number of changes. Their distance is at least three. For different $y$, the total distance in the first two blocks is at least the distance between the two $y$ words, already at least three. There are $2^{2m-r}$ centers. Multiplying by the ball size $2m + 2 = 2^{r+1}$ gives the whole cube. Allowing $`f`$(0) = 1 merely translates the last coordinate.

If $f$ is affine, this parametrization is affine. Conversely, intersect an affine $`S_{f}`$ with $u = 0$ and project onto $`y_{I}`$ and the last bit. This gives the graph of $f$, so affinity of the code forces affinity of $f$. In particular, for $m = 7$ and the product of the bits at column labels 3 and 5, the length-15 code is nonlinear. Its floor is 25, so Theorem 2 gives at least 27 gates. The construction on the next page attains 27.

Four rows witness the obstruction. Encode ($u , v , t$) by $u + 128 v + 16 , 384t$. Rows 0, 896 and 3,200 are accepted. Their binary XOR is 3,840, which is rejected. An affine set contains the XOR of any three of its points. Together with the size and distance checks, these four values rule out every 26-gate circuit.

<a id="supplement-02-section-15"></a>

#### 15. An additive-gap reduction to one perfect code

Given the explicit $`2^{n}`$-bit table of $f$, choose the least $r \ge 2$ with $m - r \ge n$, where $m = 2^{r} - 1$. Then $m$ = O($n$) for $n \ge 1$. Let $F$ be the membership bit of $`S_{f}`$. Its complete table is produced by evaluating the definition on all $2^{2m+1}$ rows, in polynomial time in the source table length.

```math
C ( f) - m + 2 r + 1 \le C ( F) \le C ( f) + 4m - r + 1
```

**Upper bound.** On an input ($u , v , t$), form $y = u + v$ in $m$ XORs. Check membership in $`H_{m}`$ in $2m - r - 1$ gates and compute $`f ( y_{I})`$ using $C ( f)$ gates. Parity of $u$ takes $m - 1$ XORs. Two further binary gates test $t$ = parity($u$) + $`f ( y_{I})`$, and one AND combines the tests. Every nonlinear function of two information bits costs one gate, so these twists attain exactly two gates above the perfect-code minimum at every base Hamming length $m \ge 7$.

**Lower bound.** For nonconstant $f$, fix $u = 0$ and $t = 1$. Some codeword survives. At every intermediate restriction, flipping a still-to-be-fixed coordinate of that word gives a rejected word by distance. Thus the coordinate is essential and setting it removes at least one reading gate. All intermediate cofactors remain nonconstant, since some free $v$ bit can also be flipped. The restricted circuit costs at most $C ( F)$ − ($m + 1$).

To use it on an arbitrary input $x$ of $f$, put $x$ into the chosen information positions, set the other information bits to zero, and compute the unit positions of the unique Hamming word. Start the unit accumulators at zero. Process the nonunit columns in reverse closure order, XORing each current accumulator into each of its two parents. This preserves the represented syndrome and costs at most 2($m - r$) gates. The final unit values are exactly the required check bits. Feeding the systematic word into the restricted circuit returns $f ( x)$. Rearrangement gives the lower inequality. For a constant $f$, its code is affine and its exact size $4m - r$ also satisfies the inequality.

##### The source promise and its limit

An input with $C ( f) \le s$ maps to YES at cutoff $s + 4 m - r + 1$. If $C ( f)$ > $s + 5 m - 3 r$, the same query is NO. This is a deterministic many-one reduction from additive-gap MCSP to ordinary scalar MCSP with perfect-code support. Taking $n = m - r$, a counting argument gives some $f$ with $C ( f)$ = Ω($`2^{n}`$/$`n`$), since size-$`g`$ gate lists use O(($g + 1$) log($n + g + 2$)) bits. At the same length $2m + 1$, some perfect-code indicators therefore need Ω($`2^{m}`$/$`m^{2}`$) gates.

##### What remains open for Levin’s question

The graph construction has a SAT source and an exponentially long truth table. The perfect-code construction produces a polynomial-length truth table from an MCSP source with an additive O($n$) promise. A deterministic polynomial-time reduction from SAT to a single ordinary MCSP instance remains open. [Hirahara and Ilango, FOCS 2025](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf) · [Goldberg, Juvekar and Kabanets, 2026](https://eccc.weizmann.ac.il/report/2026/091/).

<a id="supplement-02-section-16"></a>

#### 16. Finite checks and executable replay

The accompanying Python program checks truth words in little-endian row order, with bit $x$ giving the answer at address $x$. It uses only the Python 3.10+ standard library. The all-length conclusions on the preceding pages follow from the mathematical proofs.

##### An independent circuit enumeration

For three and four input bits, the replay builds every reachable wire set through the penultimate gate, identifying each truth word with its complement. For each pair of available wires it tries XOR and the four conjunctions of signed operands. Together with output polarity these cover all essential binary gates. Repeated and unary wires can be bypassed. All four eligible two-word supports on three inputs attain three gates. Of the 40 on four inputs, 32 attain four gates. These raw circuit minima agree with the criterion.

##### Checking the structural step

The checker generates all 28,473 all-essential read-once five-variable functions up to output complement by combining functions on disjoint variable sets. It computes the unique-solution validity bit from each truth table, reserves its essential tokens and tests whether disjoint sets of the remaining tokens determine the individual coordinates on all valid settings. It tries every private block size from one to five. Permutations cover every choice of the block.

##### Four-word codes and perfect codes

For a four-word affine plane, two distinct weight-three directions suffice because each has a position outside the other. The replay compares this test with the column algorithm and evaluates every constructed witness for a representative containing zero. Counts below include every translation.

| Arity | Distance ≥ 3 | Affine | At the floor | One gate above |
| --- | --- | --- | --- | --- |
| 5 | 120 | 120 | 120 | 0 |
| 6 | 36,400 | 2,800 | 1,600 | 1,200 |

For Hamming lengths 3, 7 and 15 the generated circuits have 3, 10 and 25 gates, respectively. The replay compares each with a separately evaluated syndrome. For every one of the 16 two-bit payloads it checks the 15-bit perfect packing and reads the payload back through the systematic section. For each of the eight nonlinear payloads it also checks its 27-gate circuit on every input.

##### Running the checks

The first command runs the finite checks. The second reads the three-input table accepting only 000 and 111 and prints its optimal three-gate circuit. The third emits the full perfect-code table and target cutoff for a one-input source.

`python -B code_membership.py` `python -B code_membership.py --arity 3 --word 81` `python -B code_membership.py --arity 1 --word 2 --embed-cutoff 0`

<a id="supplement-03"></a>

### 10.3  When affine choices preserve circuit size

[Standalone Markdown edition](../../../research/reports/Affine-decoder-costs-and-one-table-MCSP.md)



#### Contents

- [1. Reconstruction costs and total decoders](#supplement-03-section-1)
- [2. A gate-exact test for one header](#supplement-03-section-2)
- [3. Which access structures pass the test?](#supplement-03-section-3)
- [4. Counting parties across many headers](#supplement-03-section-4)
- [5. The law of the unused vertices](#supplement-03-section-5)
- [6. Concentration and the cost of conditioning](#supplement-03-section-6)
- [7. Writing one ordinary MCSP instance](#supplement-03-section-7)
- [8. What the sampled measurements must reveal](#supplement-03-section-8)
- [9. Certifying a circuit-size-preserving fiber](supplements-03.md#supplement-03-section-9)
- [10. Many unseen addresses at an exact cutoff](supplements-03.md#supplement-03-section-10)
- [11. Two original graph tables near the code distance](supplements-03.md#supplement-03-section-11)
- [12. Choosing record slices with limited advice](supplements-03.md#supplement-03-section-12)
- [13. Giving different edges different words](supplements-03.md#supplement-03-section-13)
- [14. The one-gate gap for a matrix input](supplements-03.md#supplement-03-section-14)
- [15. When the samples themselves decide the source](supplements-03.md#supplement-03-section-15)
- [16. Evidence and remaining questions](supplements-03.md#supplement-03-section-16)

<a id="supplement-03-section-1"></a>

#### 1. Reconstruction costs and total decoders

An honest ciphertext determines a label on a sampled address. Many total decoders can agree there. Choosing among them can change both the minimum circuit size and the set of secret keys the decoder uses. This note gives exact tests for those changes and a sufficient condition for writing one ordinary Minimum Circuit Size Problem (MCSP) instance.

For one binary linear sharing header, the best completion over all Boolean circuits costs the minimum weight of an affine reconstruction vector minus one. A public balance test identifies when every affine choice achieves this optimum. If the header is supplied as a matrix, deciding whether one gate can be saved is NP-complete.

##### 1.1 One immediate consequence

Give each of $k$ disjoint $`\tau`$-vertex edges its own copy of the same local problem. A one-vertex decoder works on each edge. Yet a uniform choice among the valid affine decoders attains the minimum total of $k$ vertices with probability $(\tau /2^{\tau -1})^{k}$. For $\tau = 3$ the probability is $(3/4)^{k}$, even though choosing a cover here is computationally easy. Section 6 gives the exact information cost of changing that probability.

##### 1.2 What the writer can use

If every potential completion exceeding the allowed circuit size differs from the true witness on sufficiently likely public measurements, Gaussian elimination constructs one full truth table. An independent sample verifies prediction accuracy while allowing the MCSP query to decide the table’s size. Missing addresses may occupy almost the entire truth table. Sections 7–10 give the hypotheses, proofs, symmetries and examples.

These results use all sixteen binary Boolean operations, with fanout, free constants and signed output. The general deterministic reduction from SAT to one ordinary MCSP instance remains open. Sections 11–13 return to the monograph’s two writers. Sections 14–15 give the one-gate hardness proof and an obstruction for short ciphertexts with affine honest supports. [ECCC report, §1](https://eccc.weizmann.ac.il/report/2026/091/download/)

<a id="supplement-03-section-2"></a>

#### 2. A gate-exact test for one header

Let $L$ be a binary subspace of $`q`$-bit share vectors. A nonzero linear form on $L$ gives the secret. Let $p$ be a fixed pad, so the specified ciphertexts are $p+L$. Choose one reconstruction vector $u$ for the clear shares, and write $V = L^{\perp}$. All affine decoders on this header are indexed by a vector $w$ in $u+V$. On ciphertext $c$ their output is $w\cdot c + w\cdot p$. The constant follows by using the clear zero share. [Hirahara, Lemmas 4.5 and 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)

For $w$ of weight $h \ge 1$ the exact ordinary gate cost is $h-1$. An XOR tree attains it. A live circuit using $h$ distinct primary inputs has at least $h-1$ binary gates, by counting edges in its connected ancestor graph. Every $w$ here is nonzero because the original secret is nonconstant.

Any total completion, including a nonlinear one, depends on some set $S$ of essential inputs. Thus the secret on $L$ factors through projection onto $S$. A linear form on that projected space extends to its entire coordinate space, giving a reconstruction $w$ supported on $S$. The circuit needs at least $\vert S\vert -1$ gates. Minimizing proves the unrestricted optimum equals $`\min_{w\in u+V} \mathrm{wt} (w)-1`$.

##### 2.1 Coordinate balance

Let $`v_{1},\ldots,v_{r}`$ be a basis of $V$. For coordinate $i$ form the $`r`$-bit column $`g_{i} = (v_{1i},\ldots,v_{ri})`$. For each occurring pattern $g$ let $d(g)$ be the number of its positions where $u$ has a zero minus the number where $u$ has a one.

Every affine extension attains the unrestricted optimum if and only if $d(g) = 0$ for every nonzero column pattern $g$. Computing the patterns, grouping identical columns and tallying the signs takes polynomial time.

For $\alpha$ uniform in $`F_{2}^{r}`$, the weight of $`w = u + \sum \alpha_{j} v_{j}`$ is one half of $`q - \sum_{g} d(g)(-1)^{\alpha \cdot g}`$. The characters are orthogonal. The weight is constant precisely when all its nonconstant coefficients vanish. Its variance is $`\sum_{g\ne 0} d(g)^{2}/4`$. Changing the representative $u$ can only reverse signs within whole patterns, so the property is intrinsic.

If $R$ is the difference between greatest and least gate cost, then $`\sqrt{\sum_{g\ne 0} d(g)^{2}} \le R \le \sum_{g\ne 0} \vert d(g)\vert`$. The first bound follows from variance $\le R^{2}/4$, obtained by bounding the squared deviation from the midpoint. The second follows directly from the weight formula.

<a id="supplement-03-section-3"></a>

#### 3. Which access structures pass the test?

In a balanced pattern $g \ne 0$, split the coordinates into $`A_{g}`$, where $u$ is one, and $`B_{g}`$, where $u$ is zero. These sets have equal sizes. For each $\alpha$ the corresponding reconstruction selects $`A_{g}`$ or $`B_{g}`$ according as $\alpha \cdot g$ is zero or one. The positions with $g = 0$ have fixed coefficients.

Pair each coordinate of $`A_{g}`$ with a different coordinate of $`B_{g}`$. Swapping all pairs in the toggled patterns sends $u$ to the selected vector. The input swaps and an output sign for the pad preserve ordinary circuit size. They map the entire family of extensions to itself. Coordinate balance therefore supplies explicit cost-preserving transformations as well as a numerical gate test.

##### 3.1 One binary share per party

Give the clear vector the uniform law on $L$. A party set $S$ recovers the secret exactly when some $w$ in $u+V$ is supported on $S$. Indeed the secret factors through projection onto $S$ precisely when it vanishes on that projection’s kernel. A linear form on the projected space extends to all bits in $S$. For an unauthorized set, a vector in the projection kernel toggles the secret, so that both secret values are equally likely given its shares.

In the balanced case the minimal authorized sets are exactly the supports obtained by these coordinated $`A_{g}/B_{g}`$ choices, plus the fixed one-positions. There are $2^{r}$ of them. Conversely such a system of independent generator rows and balanced blocks gives a linear sharing scheme when $u$ is outside $V$, by taking $L = V^{\perp}$ and secret $u\cdot c$.

All supports have equal cardinality, and distinct binary vectors have distinct supports. Thus none properly contains another. The characterization counts parties individually here. Bundled shares use the test in Section 4.

For two copies of a single secret bit, the affine reconstructions select either copy and both take zero gates. For three copies the reconstruction vectors are 001, 010, 100 and 111. The first three are free wires and the fourth costs two XOR gates. Shared honest labels alone do not select a cheapest total affine decoder.

<a id="supplement-03-section-4"></a>

#### 4. Counting parties across many headers

A party may own several bit positions or supply keys at several headers. Write the whole vector of reconstruction coefficients in the form $w(\alpha) = u + G\alpha$, with $\alpha$ uniform on a binary cube of dimension $r$. This covers independently chosen affine decoders as well as publicly specified affine constraints coupling the headers. Group the coefficient positions by party. Give party $P$ a positive rational weight $`h_{P}`$.

Let $`E_{P}`$ be the event that every coefficient belonging to $P$ is zero. The cost $W$ is the sum of the weights of the parties used at least once. For each $P$ compute $`p_{P} = \Pr (E_{P})`$. For each pair compute $`p_{PQ} = \Pr (E_{P} \cap E_{Q})`$. An inconsistent binary system has probability zero. A consistent system of $`\mathrm{rank}\,j`$ has probability $2^{-j}$.

$`E[W] = \sum_{P} h_{P}(1-p_{P})`$.     $`\mathrm{Var} (W) = \sum_{P,Q} h_{P}h_{Q}(p_{PQ}-p_{P}p_{Q})`$. Every possible reconstruction has the same weighted party cost exactly when this rational variance is zero.

Both equations follow by expanding the sum of the indicators of the complementary events. At most quadratically many linear systems suffice. All denominators from probabilities have polynomial bit length. The same computation applies after fixing any prefix of $\alpha$, with the unfixed bits uniform.

##### 4.1 Constructing two choices with different costs

When the variance is positive, examine both choices for the next bit. If their conditional means differ, complete the lower-mean branch by repeatedly choosing the lower conditional mean, and the higher-mean branch by choosing the higher. The two results lie strictly on opposite sides of the original mean. If the means coincide, follow a child of positive variance. Such a child exists by the law of total variance. Before all coordinates are fixed a split of the means must occur.

This is an exact test of key participation. Gate sharing, precomputed information and alternative circuits can affect the minimum gate count of a whole decoder across headers. Fixed-header gate counts in Section 2 and party costs answer different questions.

<a id="supplement-03-section-5"></a>

#### 5. The law of the unused vertices

Let a finite hypergraph have vertex set $`[n]`$ and nonempty edges. Repeated edges represent independent headers. At edge $e$ each vertex receives the same clear secret bit, possibly masked by fixed pads at that header. A valid affine reconstruction selects an odd subset of $e$. Choose such a subset uniformly at each edge, independently across edges. Let $U$ be the union of the selections and $I$ its complement. Write $`d_{v}`$ for the number of edge occurrences containing $v$.

For every $`A \subseteq [n], \Pr (A \subseteq I)`$ equals $`2^{-\sum_{v}\in A d_{v}}`$ if A contains no whole edge. It equals zero if A contains an edge.

On an edge wholly within A at least one vertex must be selected. On a different edge, fixing the $\vert e \cap A\vert$ specified coefficients to zero leaves at least one coefficient free to satisfy the odd parity. The probability of those zeroes is exactly $2^{-\vert e \cap A\vert}$. The product over edges gives the formula, including isolated vertices.

##### 5.1 The whole joint distribution

Expanding $`\prod_{v}[1+(z_{v}-1)1_{v\in I}]`$ and taking the expectation gives the multivariate generating function

```math
E[\prod_{v\in I} z_{v}] = \sum_{A \mathrm{independent}} \prod_{v\in A} 2^{-d_{v}}(z_{v}-1).
```

Its coefficients specify the distribution of $I$. Let $\alpha$ be the maximum number of vertices in an independent set. Since $I$ is always independent, $\Pr (\vert I\vert =\alpha)$ is the sum of $`2^{-\sum_{v}\in A d_{v}}`$ over the independent A of size $\alpha$. This is exactly the probability of using a minimum vertex cover. On a $`d`$-regular graph with $`i_{\alpha}`$ maximum independent sets, it is $i@4P\text{ computes the full table}6@$.

When every edge has size at least $\tau \ge 2$, the unused-vertex indicators are $`(\tau -1)`$-wise independent. On any set of fewer than $\tau$ vertices every joint all-ones moment factors, and inclusion-exclusion then gives the product law. For singleton edges the joint distribution formula still holds, while $\Pr (v \in I)$ is zero wherever a singleton edge forces $v$.

##### 5.2 Two overlapping triples

For edges {1,2,3} and {3,4,5} the common vertex alone covers both. Of the 16 equally likely pairs of reconstruction vectors, one uses just that vertex. The counts using exactly 1, 2, 3, 4 and 5 vertices are respectively 1, 8, 2, 4 and 1. The average of $11/4$ vertices agrees with the marginal calculation in Section 4.

<a id="supplement-03-section-6"></a>

#### 6. Concentration and the cost of conditioning

For $`z_{v} \ge 1`$, removing the independence restriction in the generating function only increases the sum. Hence its value is at most $`\prod_{v}[1+2^{-d_{v}}(z_{v}-1)]`$. In a $`d`$-regular hypergraph with $d \ge 1$ put $p = 2^{-d}$. With equal $z = \exp (t)$, Markov’s inequality and minimization over $`t \gt 0`$ give, for $p \lt a \lt 1$,

$\Pr (\vert I\vert \ge an) \le \exp (-n D(a \Vert p))$, where $D(a \Vert p) = a \ln (a/p) + (1-a) \ln ((1-a)/(1-p))$.

This bound requires no independence of the entire vertex family. For a matching of $k$ edges of size $\tau$, the exact probability $`p_{0}`$ of a minimum cover is $(\tau /2^{\tau -1})^{k}$, since each edge must select a singleton.

##### 6.1 How much dependence can change the answer?

Let $P$ be the uniform law on all valid edge choices. For an event of probability $`0 \lt p_{0} \lt 1`$, the least entropy loss relative to $P$ among joint laws attaining event probability $b$ is

```math
b \log_{2}(b/p_{0}) + (1-b) \log_{2}((1-b)/(1-p_{0})).
```

Decompose relative entropy by the event and its complement. The remaining two conditional divergences are nonnegative and vanish if the two conditional laws are those of $P$. Since $P$ is uniform, the divergence is the full available entropy minus the new Shannon entropy. Thus the displayed cost is achievable as an information bound even if sampling the conditional law is computationally difficult. In particular forcing an optimal cover in the matching costs exactly $`k(\tau -1-\log_{2} \tau)`$ bits of entropy.

##### 6.2 One exact moment determines all independent-set counts

Let $B = 2^{n+1}$ and substitute $`z_{v} = 1 + 2^{d_{v}}/B`$. The moment becomes $`\sum_{j=0\ldots n} i_{j}/B^{j}`$, where $`i_{j}`$ counts independent $`j`$-sets. Each digit $`i_{j}`$ is below $B$. Multiplying by $B^{n}$ and reading base $B$ recovers them all, including $\alpha$. All bit lengths are polynomial for explicit edges. To place every $`z_{v}`$ within $1/B$ of one, use $B^{s}$ as the radix instead, with $`s = 1 + \lceil \max (d_{v})/(n+1)\rceil`$. Exact evaluation thus includes the independent-set decision problem even for ordinary graphs. Estimating a few moments by sampling has a different precision requirement.

<a id="supplement-03-section-7"></a>

#### 7. Writing one ordinary MCSP instance

On input $z$ of length $n$, a polynomial-time sampler returns a label $B$ and an $`m`$-bit address $X$, with $N = 2^{m}$ polynomial in $n$. Let $C(T)$ denote the minimum ordinary circuit size for a full table $T$. Fix a computable threshold $S$. Assume every circuit of at most $S$ gates has prediction error at least $`e_{0}`$ on a NO input. A size-$`S`$ circuit may depend arbitrarily on that input.

Suppose an algorithm using training samples outputs one full table or rejects. On YES, with probability at least $1-\delta$, it outputs a table $T$ satisfying $C(T) \le S$ and true prediction error at most $`e_{1} \lt e_{0}`$. Training, sampling, $N$ and $`1/(e_{0}-e_{1})`$ are polynomially bounded, and the error cutoffs are computable.

Validate $T$ on $v$ fresh samples, independently of everything used to choose it. If its error fraction is at most $`(e_{0}+e_{1})/2`$, output $(T,S)$. Otherwise, or if training rejected, output the fixed ordinary NO instance (two-input AND, cutoff zero).

Writing the pair takes polynomial time. On YES the chance of an erroneous answer is at most $`\delta + \exp (-v(e_{0}-e_{1})^{2}/2)`$. On NO it is at most $`\exp (-v(e_{0}-e_{1})^{2}/2)`$. Conditional on the training result, a small table on NO has true error at least $`e_{0}`$, and a larger table is already an ordinary NO instance. The independent Bernoulli indicators satisfy Hoeffding’s bound in either case. The writer never evaluates $C(T)$.

Under fair-message encryption, NO distinguishing advantage at most $\varepsilon$ for every size-$`S`$ circuit gives $`e_{0} = (1-\varepsilon)/2`$. This follows by expanding the accuracy of a fixed predictor under the two equally likely messages. Both cutoff and table belong to the ordinary, single-output problem. [Goldberg and Kabanets, Definition 39 and Lemma 58](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2025.34)

The validation sample bound depends on the error gap and target confidence. It has no circuit-count term. That saving relies on validating a single previously chosen table. A writer choosing the table using the validation outcomes would need a separate analysis.

<a id="supplement-03-section-8"></a>

#### 8. What the sampled measurements must reveal

Suppose the writer can compute polynomial-size public features $`\phi (x) \in F_{2}^{k}`$ and a public bit $b(x)$ for each address. Write $`T_{a}(x) = b(x)+a\cdot \phi (x)`$. On YES some $`a^{*}`$ gives a table of size at most $S$ and labels every honest sample correctly. Each example supplies one linear equation in a. The writer rejects inconsistency, sets free variables to zero in a fixed elimination order, and prints all $N$ values of the resulting table.

Call a difference $h$ unsafe for this witness if $`C(T_{a*+h}) \gt S`$ or its prediction error exceeds $`e_{1}`$. Let $`p_{h} = \Pr [h\cdot \phi (X)=1]`$. If $t$ independent training samples are used, then

```math
\Pr (\text{any unsafe solution remains}) \le \sum_{h \mathrm{unsafe}} (1-p_{h})^{t}.
```

In particular $`p_{h} \ge \theta`$ for all unsafe $h$ suffices with $t \ge (k \ln 2 + \ln (1/\delta))/\theta$.

Indeed a particular difference survives precisely when all sampled equations vanish on it. This has probability $`(1-p_{h})^{t}`$. The statement applies to any tie-breaking rule. The same quantity is a lower bound on the probability that this particular bad solution remains available. It does not lower-bound the error of an interpolator specially designed to avoid it. Combined with Section 7 this proves the randomized one-query claim.

If sampled rows distinguish every nonzero difference in table values with mass $\ge \theta$, the writer recovers the witness table exactly. Alternatively, all differences invisible on the whole honest support may be harmless, for example by the symmetry test in Section 9. Two identical coefficient descriptions of a table need never be distinguished.

##### 8.1 Deterministic versions

With logarithmically many sampler coins enumerate all tapes, and solve all equations. It suffices on YES that every solution on the full support has size $\le S$. On NO a small solution would predict every sample correctly. The same argument works with a polynomial-time list of tapes hitting each positive-mass unsafe difference on YES and the prediction-error test of every size-$`S`$ circuit on NO. A generator that fools these tests to error below their promised minimum mass gives such a list by seed enumeration. This is an additional property when the tapes are long.
