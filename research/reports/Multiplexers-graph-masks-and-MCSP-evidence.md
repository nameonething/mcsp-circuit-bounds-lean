# Multiplexers, graph masks and evidence for ordinary MCSP

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/circuit-evidence/README.md)

*This report established the twenty-gate lower bound and recorded the remaining case. The later [exact eight-data result](Exact-size-of-the-eight-data-multiplexer.md) proves that the minimum is 21.*

## Contents

- [1. Circuit bounds and ordinary MCSP](#section-1)
- [2. When several data inputs force gates](#section-2)
- [3. The finite certificate for nineteen gates](#section-3)
- [4. A higher-degree denominator for graph masks](#section-4)
- [5. Solving each lift and optimizing the bound](#section-5)
- [6. Two integer relations from the squared modulus](#section-6)
- [7. Bounded integer points and shared power sums](#section-7)
- [8. The exponent for a quadratic mask](#section-8)
- [9. A symmetry obstruction for ordinary MCSP reductions](#section-9)
- [10. Why the matching NO table has a small circuit](#section-10)
- [11. Exactly how many fixed global parities suffice](#section-11)
- [12. Interaction, ordinary queries and sharp row evidence](#section-12)
- [13. A better guarantee from the full-budget quadratic key](#section-13)
- [14. Vanishing bias with the same quadratic-length key](#section-14)
- [15. Projections of quadratic leaves with small representations](#section-15)
- [16. A rank test on an individual full table](#section-16)
- [17. The structure forced at nineteen gates](#section-17)
- [18. Checking the three possible selector circuits](#section-18)
- [19. Fixing one of the eight data inputs](#section-19)

<a id="section-1"></a>

## 1. Circuit bounds and ordinary MCSP

An eight-data multiplexer needs at least **20 De Morgan gates**. The standard selector tree uses 21. More generally, a multiplexer with $D$ data inputs needs at least **$`2D + \log_{2} D + 1`$** gates for every power of two $D \ge 8$.

The monograph asked whether 18 gates suffice. Simultaneous restrictions and an exhaustive census of five-input functions exclude 18. At 19 gates, those restrictions leave at most five gates outside tightly constrained groups of data inputs. Enumerating the possible connections excludes 19 as well. Sections 2–3 and 17–19 give both stages and a restriction on any possible 20-gate circuit.

### 1.1 Further results

**Polynomial masks.** On the two consecutively labelled graph families in the monograph, the circuit-size exponent for quadratic masks falls from $2/3$ to **$`15/23`$**. For cubics it falls from $9/11$ to **$`41/51`$**. The combined construction improves the upper bound for every fixed degree from two onward. Sections 4–8 give the lattice argument, bounded norm equation algorithm and weighted summation.

**Reduction and verification.** A coordinate-permutation-equivariant reduction from the full additive-generation language, with cutoff determined by arity, weight, formal rank and triple count, would put NP in quasipolynomial time. At the exact quadratic ordinary gate cutoff, a fixed global linear sketch requires exactly one bit less than the entire table. An interactive proof uses polynomial communication and one table pass. Sections 9–12 give the assumptions and bounds.

**Quadratic leaves.** For all sufficiently large $n$, one $`O(n^{2})`$-bit key gives absolute signed bias at most $n^{-1/3}$ on every full-budget rank-two leaf with at least $n^{3}$ points. The key has a deterministic exponential-time construction. A separate polynomial-time evaluator handles projections of a class of leaves. Sections 13–15 give both conclusions.

Section 16 gives a checkable rank bound for individual tables. The accompanying archive contains the proofs and executable checks. The deterministic reduction from SAT to a single ordinary MCSP instance and the full uniform quadratic disperser remain open.

<a id="section-2"></a>

## 2. When several data inputs force gates

A multiplexer with $D$ data bits outputs the one indexed by its $`\log_{2} D`$ selector bits. Binary AND and OR each cost one gate. Constants, signs and fan-out are free. After fixing any data, each remaining data bit is still essential at its own address. We always trim gates outside the output cone and simplify constant or unary gates.

### 2.1 A simultaneous restriction

Suppose each free data bit $`x_{i}`$ occurs at a single direct gate $`G_{i}`$. Let $`t_{i}`$ be the value of $`x_{i}`$ that forces this gate to be constant. The $`G_{i}`$ are distinct. If $`G_{i}`$ also directly read the uniquely used $`x_{j}`$, setting $`x_{i}`$ to $`t_{i}`$ would erase $`x_{j}`$, although it can still be selected. Each $`G_{i}`$ has a path to the output avoiding all other $`G_{j}`$. Indeed, fix every $`x_{j}`$ with $j \ne i$ at $`t_{j}`$. These other readers become constants, and the output can still depend on $`x_{i}`$.

Fix any proper subset $R$ of the free data to their respective $`t_{i}`$. At least $2\vert R\vert$ distinct gates can be deleted, even when their paths to the output meet.

In the union of the avoiding paths, choose one successor toward the output for each vertex. Every chosen path ends at the output and has no data reader in its interior. Each newly clamped $`G_{i}`$ is the first deleted gate and sends a token along its chosen outgoing wire. Process gates in topological order. Each arriving token certifies that the value on its incoming wire is constant. One arrival makes the gate constant or unary. Delete it and stop that token. Two arrivals make the output constant. Delete the gate and send one token on the chosen successor.

At most two tokens enter a gate. Each incoming wire can carry at most one. Every processing step therefore consumes exactly one net token and deletes a distinct gate outside the initially clamped readers. Two tokens cannot arrive at the final output because at least one free data input remains selectable. All $\vert R\vert$ tokens are consumed. Replacing the deleted gates in topological order implements the restricted function.

### 2.2 A data bit read more than once

If $`x_{i}`$ has $u \ge 2$ distinct direct readers, fix it to force the last such reader in a topological order. All $u$ readers can be deleted. The last cannot be the output because either value still leaves another selectable data input. It has a consumer outside the direct readers, which can also be deleted. This saves at least three gates. Every fixed value of an essential data bit saves at least one gate. Either case will be needed in the recurrence.

<a id="section-3"></a>

## 3. The finite certificate for nineteen gates

Represent a cofactor by eight symbols in ${0,1,\ast}$, one per address. A star is an independently selectable data bit. For two stars there are $28 \times 64 = 1,792$ labelled states. Selector flips and permutations reduce the star positions to Hamming distance one, two or three. All five variables are essential. A census through seven gates gives the lower bounds 5, 6, 7, 8 on respectively 168, 432, 704, 488 labelled states. The last class contains every case absent from the search.

Use AND gates with signed distinct incoming wires. Exhaust every live gate list. Primary variables are named by first appearance, and that occurrence is made positive by flipping the corresponding target input. Include all signed permutations of the target inputs and both output signs. Among equivalent topological orders and names take the lexicographically least sequence of operand pairs, each sorted larger index first. A pair already available when an earlier gate was chosen cannot be lexicographically smaller. A minimum circuit contains no constant, duplicate or complemented-duplicate intermediate signal. These normalizations leave a representative of every minimum.

At sizes 4, 5, 6, 7 there are respectively 4, 123, 2,756 and 57,401 live wirings after the order pruning. The checker evaluates their permitted signs. It also includes the monograph’s separate four-data cofactor, recovering its seven-gate minimum. The full target set has 147,200 distinct signed and permuted five-input words.

### 3.1 Combining the restrictions

Let $B$ be the computed lower bound for each smaller state. For each free position $i$ with child bounds $`b_{0}, b_{1}`$, both $`1 + \max (b_{0},b_{1})`$ and $`2 + \min (b_{0},b_{1})`$ are valid. If some data has several readers the bound is $`\min_{i} [3 + \min (b_{0},b_{1})]`$. In the single-reader case minimize over all profiles $t$. For each profile maximize over fixed positions $R$ and their values $v$, leaving at least two stars. The candidate is $`2\lvert R\rvert-\mathrm{dist}(v,t|_R)+B(\mathrm{child})`$. Fix matches first by Section 2, then save at least one per mismatch. Take the minimum of the two reader cases and the maximum with the ordinary restrictions.

The minimum lower bounds at two through eight stars are **5, 7, 10, 12, 15, 17, 19**. At eight stars the multiple-reader alternative gives 20. Sections 17–18 exclude the remaining 19-gate case. To pass from $D$ to $2D$, freeze the unselected half of the data. Absorbing restrictions save at least two gates per fixed bit, and fixing the half selector then removes at least one gate. This yields $C(2D) \ge C(D) + 2D + 1$ and, from $C(8) \ge 20$, gives the bound in Section 1. [Carmosino, Dang and Jackman, Theorem 12](https://arxiv.org/pdf/2604.23958).

An earlier manuscript states $`2D + \log_{2} D`$ over a range including $D = 4$, where three two-data multiplexers use nine gates. The deletion certificate above independently proves that expression for $D \ge 8$ before the additional finite exclusion. [Dang, On Tightening the Bounds of Multiplexer](https://raw.githubusercontent.com/nathandang97/nathandang97.github.io/80f19e18fc6a4a5326a70f2140281705b17489dd/documents/manuscripts/MUX_lb_preprint.pdf).

<a id="section-4"></a>

## 4. A higher-degree denominator for graph masks

On the two graph families of monograph §§4.5–4.6, each edge type reduces to the weighted sum of $w^{j}$ for $0 \le j \lt m$ with $f(j)$ mod $p \lt k$. Here $m,k \le N, N^{2} \lt p \lt 2N^{2}$, the coefficients of $f$ and field input $w$ vary with the row, and $\deg f \le h$ is fixed. There are constantly many edge types and seam contributions. The field output is finally paired with its mask. The graph order $N$ here is independent of the truth-table length used in the later sections.

Write $R(u) = u(u+1)/2$. For any fixed denominator degree $d \ge 0$ and $h \ge 2$ the complete table has an exact ordinary circuit of size $N^{1-\beta +o(1)}$, where

```math
\beta = (d+1)/(R(d)+R(h+d)).
```

Split each index run into blocks of length $B = \lfloor N^{\beta}\rfloor$. Translate a block to $0 \le x \lt B$ and use $f$ for the translated polynomial. Seek integer polynomials $D,P$ with $\deg D \le d, \deg P \le h+d$ and $P \equiv$ Df mod $p$. Leave $`P_{0}`$ free until the end. The nonconstant congruences give a lattice of index $p^{h+d}$ because each $`P_{i}`$ is an independent residue coordinate. Scale $`D_{j}`$ by the factor $B^{j}/N$ for $0 \le j \le d$, and $`P_{i}`$ by $B^{i}/p$ for $1 \le i \le h+d$. The scaled determinant is $B^{R(d)+R(h+d)}/N^{d+1} \le 1$.

Fixed-dimensional lattice basis reduction gives a nonzero lattice point with all scaled coordinates bounded by a constant depending on $h,d$. Clearing scaling denominators costs polynomially many bit operations in $\log N$. If $D$ vanished identically, every $`P_{i}`$ with $i \ge 1$ would be a multiple of $p$ of magnitude $o(p)$, and the vector would be zero. Take $`P_{0}`$ as a least residue of $`D_{0}f(0)`$. Throughout the block, $\vert D(x)\vert = O(N)$ and $\vert P(x)\vert = O(p)$. For large $N$ every nonzero $D(x)$ is invertible modulo $p$. [Lenstra, Lenstra and Lovász](https://doi.org/10.1007/BF01457454).

Test the at most $d$ integer roots of $D$ directly using the original condition. At every other $x$ the condition is equivalent to $(P(x) + \ell p)/D(x)$ being an integer in [$`0,k`$) for one unique integer $`\ell`$. Since $`k\vert D(x)\vert + \vert P(x)\vert = O(p)`$, a constant list of $`\ell`$ suffices. When $`k=0`$ the block is empty. The next section treats exact divisibility, including common factors of the two polynomials.

<a id="section-5"></a>

## 5. Solving each lift and optimizing the bound

For $Q = P + \ell p$ reduce $Q/D$ over the rationals to $A/H$ with integer coefficients and no common polynomial factor. A common scalar clears all coefficient denominators. Fixed-degree rational arithmetic keeps every coefficient at size $N^{O(1)}$. Exclude the roots of the original $D$ throughout. If $A = 0$, the entire remaining block lies on this lift. If $H$ is a nonzero constant, normalize its sign. Then $A(x) \equiv 0$ mod $H$ and $0 \le A(x) \lt kH$ reduce to the prime-power residue classes and the integer intervals of monograph §4.6.

For nonconstant $H$ the integer resultant $r = \mathrm{Res} (H,A)$ is nonzero. The adjugate of the integer Sylvester matrix gives integer polynomials $U,V$ with $UH + VA = r$, up to sign. This includes nonzero constant A. At an integer solution $H(x)$ divides $A(x)$, hence $H(x)$ divides $r$. Enumerate each signed divisor $v$ of $\vert r\vert$ and each integer root of $H(X) - v$. There are at most $\deg H$ per divisor. Check the block bounds, $D(x) \ne 0$ and the exact quotient before summing. Each eligible $x$ occurs for a unique divisor. This cancellation step also handles $Q$ and $D$ sharing some, but not all, of $`D`$’s roots.

The integers to be factored have $O(\log N)$ bits at fixed $h,d$. The divisor bound gives $N^{o(1)}$ candidates. The monograph’s common successful tapes for subexponential-time integer factorization give exact nonuniform circuits of size $N^{o(1)}$ on this bounded range. Integer root isolation at fixed degree takes $\mathrm{poly} (\log N)$ time. The constant-denominator case recombines prime-power classes by the Chinese remainder theorem and sums each progression by binary powering. This includes field inputs $w = 0,1$. The cost is $N^{o(1)}$ per block. [Lenstra and Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf).

### 5.1 Choosing the denominator degree

Let $t = d+1$ and $J = h(h-1)/2$. Then $1/\beta = t + h - 1 + J/t$. Choose the smallest positive integer $t$ satisfying $t(t+1) \ge J$. At equality the next integer ties. For $h = 2,3,4$ the best exponents remain $2/3, 9/11$ and $7/8$. Every fixed $h \ge 5$ improves strictly on both constant and linear denominators. At $h = 5$ choose $d = 2$ to obtain $28/31$. At $h = 6$ choose $d = 3$ to obtain $47/51$. $As h$ grows, $\beta \sim 1/((1+\sqrt{2})h)$.

The finite replay checks 704 modular blocks, including 643 cancellations across individual lifts, and checks the optimum over denominator degrees for $h$ from 2 to 100. The next three sections use the square of the prime to improve the smaller degrees. The degree-one gap remains open.

<a id="section-6"></a>

## 6. Two integer relations from the squared modulus

Let $H = y-f(x), I = R(2h)+R(h)$ and $B$ be the block length. Use all polynomials $`G = p^{2}C_{0}(x) + pC_{1}(x)H + AH^{2}`$, where $`\deg C_{0} \le 2h, \deg C_{1} \le h`$ and $A$ is an integer. Write $`G = P_{0}(x) + P_{1}(x)y + Ay^{2}`$. On an eligible pair, $G$ is divisible by $p^{2}$. Scale each coefficient of $x^{i}y^{j}$ by $B^{i}N^{j}/p^{2}$. A fixed number of terms then ensures that a vector of sufficiently small constant norm gives $\vert G(x,y)\vert \lt p^{2}$ everywhere in the box, so $G$ vanishes at every eligible pair.

The triangular basis in powers of $H$ shows that the scaled lattice determinant is $\Delta = B^{I}(N/p)^{h+3}$. Its dimension is $3h+3$. Take $B = \lfloor N^{\beta}/(\log N)^{2}\rfloor$, with $\beta = (h+2)/(I-3/2)$, truncating at one. In the degrees used here $\Delta$ tends to zero. Fixed-dimensional LLL finds two independent vectors approximating the first two successive minima within constant factors. The first is short. If both are sufficiently short, they give two exact equations. Otherwise the second successive minimum is bounded below and Minkowski’s second theorem implies that the first returned vector has norm $O(\Delta)$.

If $A = 0$, the first relation is rational in $y$, with only finitely many vertical exceptions. For $A \ne 0$ define the integer polynomial $`q = (P_{1}^{2}-4AP_{0})/p^{2} = C_{1}^{2}-4AC_{0}`$. When only the first vector is short its coefficient of $x^{i}$ is $O(\Delta^{2}(p/N)^{2}/B^{i}) = O(B^{2I-i}/N^{2h+4})$. Our choice of $\beta$ and log slack makes this $o(1)$ for $i \ge 3$. Thus every such coefficient is zero. At an eligible pair $`Z = (2Ay+P_{1}(x))/p`$ is integral and $Z^{2} = q(x)$ has degree at most two. Sections 7–8 solve all these branches.

When both equations are short, they cannot share a quadratic factor in $y$. Any such factor would have constant leading coefficient in $y$, since the first equation does. Both equations would then be scalar multiples, contradicting independence. Cancel their gcd. It is constant or rational in $y$. The remaining simultaneous zeros project to the finitely many roots of a nonzero resultant, or of a vertical polynomial. Evaluate the original mask at these candidates.

On a rational component $Dy = Q$, cancel common factors and reserve all exceptional roots. If Df$`-Q`$ is nonzero mod $p$, only its finitely many field roots can be relevant. Otherwise, except at the roots of $D$ mod $p$, integrality and range suffice. Use the signed-divisor or constant-denominator progression procedure in Section 5, count each $x$ once and test the reserved points directly. All degrees are fixed.

<a id="section-7"></a>

## 7. Bounded integer points and shared power sums

For $Z^{2} = ax^{2}+bx+c$ with $a \ne 0$ set $X=2ax+b, Y=2Z$ and $m=b^{2}-4ac$. This gives $X^{2}-aY^{2}=m$ with polynomial coordinate bounds. At $m=0$ a positive square coefficient produces two rational branches. Otherwise only the origin is possible at zero norm. Nonzero $m$ admits $N^{o(1)}$ candidates and the same nonuniform circuit cost. The argument below is separate from computing fundamental units.

Write $a=dv^{2}$ with squarefree signed $d$. Replace $Y$ by vY and divide out the gcd $g$ of the coordinates. Enumerate $g^{2}$ dividing $m$. A primitive pair $U,V$ then solves $U^{2}-dV^{2}=e$ with $e=m/g^{2}$. A zero coordinate is direct. Otherwise $V$ is invertible modulo $\vert e\vert$, so $U \equiv zV$ mod $\vert e\vert$ where $z^{2} \equiv d$. Each prime dividing both $d$ and $e$ has valuation one in $e$ for a solution. Unit roots contribute at most two choices per odd prime and four at two, hence there are $N^{o(1)}$ root classes. Factor, lift and use the Chinese remainder theorem.

The lattice of one root class has determinant $\vert e\vert$. For $`d \gt 0`$, symmetry allows $`U,V \gt 0`$. Split $V$ into dyadic bands $J \le V \lt 2J$. The norm equation gives $\vert U-\sqrt{d} V\vert \le \vert e\vert /J$. Approximate $\sqrt{d}$ by a rational $r$ within $1/(8J^{2})$ and scale to $(V/J, J(U-rV)/\vert e\vert)$. The lattice now has covolume one and the target vectors lie in a ball of radius four. For $d \lt 0$, scale the two coordinates by $\lfloor \sqrt{e}\rfloor +1$ when $`e \gt 0`$, obtaining a bounded ball of comparable covolume. With a reduced basis, either only the line through the origin meets the ball, giving at most two primitive vectors, or line spacing and point spacing are both bounded below. There are then constantly many candidates. Undo all scalings and verify the original equation. The archive gives precise integer tests.

A constant $q(x)$ is a rational branch or empty. A linear $q(x)=ax+b$ gives $x=(Z^{2}-b)/a$. Enforce integrality of $x$ and of $`(Z-C_{1}(x))/(2A)`$ by fixed-degree congruences in $Z$ after clearing denominators. They give $N^{o(1)}$ residue classes. Range constraints are polynomial inequalities with constantly many intervals. On each resulting progression the index $x$ is quadratic in its progression counter. For a fixed $x$ the mask determines at most one accepted $Z$ because $0 \le y \lt k \lt p$. These observations permit exact summation without duplicate indices.

For $h \ge 3$ the block exponent in Section 6 is less than $1/3$. A shared dictionary of $O(B^{2})$ field values suffices for every quadratic-index progression inside any block. Section 8 gives the indexing. Sort all queries and dictionary records once to distribute the needed values. The number of records fits the $N/B$ block budget, up to $N^{o(1)}$ factors.

<a id="section-8"></a>

## 8. The exponent for a quadratic mask

For the shared dictionary, split parity if needed so $x(j)=c+bj+aj^{2}$ has integer coefficients. Lengths below five are direct. If $v \ge 5$ indices lie in [$`0,B`$), second differences at step about $`v/2`$ give $`\vert a\vert =O(B/v^{2})`$, then $`\vert b\vert =O(B/v)`$. Write $`b=2au+s`$ with $`0\le s\lt 2\vert a\vert`$, treating $`a=0`$ by geometric summation. A shift by $`u`$ gives two prefix queries on $`w^{ai^{2}+si}`$ with $`\vert i\vert =O(B/\vert a\vert)`$. For each of $`O(B)`$ signed a there are $`2\vert a\vert`$ residues and $`O(B/\vert a\vert)`$ positions. Precompute in $`O(B^{2} \mathrm{polylog}\,N)`$ gates. Signed exponents use $`w^{-1}`$ when $`w \ne 0`$. At $`w=0`$ only index zero can contribute. Sorting and prefix scans implement all query lookups together.

For $h=2$ take $\beta =8/23$. When the second relation is too long, write $`P_{1}=u x^{2}+v x+w_{0}`$ and $u/(2A)=s/t$ in lowest terms, with $t$ positive. In the linear-discriminant case, comparing the quartic and cubic coefficients of $`P_{1}^{2}-4AP_{0}`$ gives $t^{2}$ dividing A and $t$ dividing $v$. If the quadratic coefficient of $f$ vanishes modulo $p$ use the affine routine. Otherwise $s \ne 0, p$ does not divide $t$, and $`t f_{2} \equiv -s`$ modulo $p$. The latter follows from $`P_{1}=pC_{1}-2`$Af.

When $`t\gt N/B`$, divide the nonconstant and $y$ coefficients of $`2Ay+P_{1}`$ by $t$ and choose its constant modulo $p$. Their first-modulus scales are $O(\Delta N/t) = O(\Delta B) = o(1)$, since $\Delta =O(B^{13}/N^{5})$ and $\beta \lt 5/14$. This is one bounded first-modulus lift. When $t\le N/B$ and $\vert s\vert \le p/B^{3}$, Dirichlet approximation supplies $1\le g\le B$ with $`\vert`$gt $`f_{1}\vert`$ modulo $p$ at most $O(p/B)$. Now gt$`\le N`$, and $\vert gs\vert \le p/B^{2}$. Again a constant denominator gives boundedly many lifts and geometric progressions. In the remaining case $`\vert s\vert \gt p/B^{3}`$.

Here $x(j)$ is quadratic with leading coefficient $\alpha$. The actual residue $y(j)$ is quartic with leading coefficient $-(s/t)\alpha^{2}$. Both are integers throughout each admitted progression. For length at least five, $2\alpha$ is integral, and the fourth difference of $y$ is integral, so $t$ divides $6(2\alpha)^{2}$. Thus $\vert (s/t)\alpha^{2}\vert \ge \vert s\vert /24$. A fourth difference with step about one quarter of the length, using $0 \le y \lt N$, bounds the length by $O(1+(B^{3}/N)^{1/4})$.

Direct summation gives exponent $61/92$ and fast multipoint evaluation gives $121/184$. Sharing across blocks improves both. The coefficient $`f_{2}`$ is common to every translation within an edge type. From $t^{2}$ dividing A and $`P_{0}`$’s integral quartic coefficient $(A/t^{2})s^{2}$, we have $t = O(\sqrt{\Delta} N)$ and $\vert s\vert = O(\sqrt{\Delta} p/B^{2})$. Any two reduced fractions $s/t$ are equal modulo $p$, and the absolute cross-product difference divided by $p$ is $O(\Delta N/B^{2}) = O(B^{11}/N^{4}) = o(1)$. They are the same rational number.

After parity splitting, $\alpha$ is integral. Each length-five-or-longer progression satisfies $t$ dividing $24\alpha^{2}$ and $\vert \alpha \vert = O(\sqrt{Nt/\vert s\vert})$. Thus $\alpha$ is a multiple of an integer at least $\sqrt{t/24}$, obtained by factoring $t$, with only $O(1+\sqrt{B^{3}/N})$ possible multipliers. Cache the relevant $\alpha$ values using $`O(B \mathrm{polylog}\,N)`$ records per multiplier by the shifted-prefix construction above. Dyadic ranges of $\vert \alpha \vert$ allow a fixed circuit layout for the row-dependent $t$. This total fits $N/B$. The quadratic exponent is **$`15/23`$**. The cubic, quartic and quintic exponents are **$`41/51, 77/89`$ and $`123/137`$**.

<a id="section-9"></a>

## 9. A symmetry obstruction for ordinary MCSP reductions

For a set A of nonzero binary addresses, let $\mu (A)$ be the fewest seeds generating A by sums that stay in A. Let $\rho (A)$ be the dimension of the space on formal generators $`e_{a}`$ modulo the formal sums of three generators for additive triples. The first companion proved NP-completeness of deciding $\mu = \rho$ from a complete characteristic table. Its normalized language takes the odd strict minority support, translates it by the XOR of its addresses and requires zero to be absent. The initial graph hardness comes from [Tancer and Tyomkyn](https://arxiv.org/abs/2501.12096).

Suppose a polynomial-time reduction works on that full language, its output is indexed by a fixed number of input addresses, and permuting input coordinates permutes these output addresses in the same way. If its cutoff depends only on input arity, support size, formal rank and number of additive triples, then NP has quasipolynomial-time algorithms.

Use inputs with minority bit one. Let $w$ be the weight, $h = w-\rho$, and $j$ the number of additive triples minus $h$. These are additive under disjoint union with no cross triple. Choose a fixed valid NO core $C$. Four fixed blocks with $\mu = \rho$ and total XOR zero have $(w,h,j)$ equal respectively to (5,0,0), (6,0,0), (3,1,0) and (10,3,1). The first two are independent unit vectors and their sum. The third is a triangle. The fourth contains three unit vectors and all their pair sums. Add four isolated points tagged 100,010,001,111 in fresh coordinates, and put the XOR of the six old points in the payload of the last tag. The six points have rank three and four triples. The four tags correct the XOR.

These four vectors span the entire integer lattice of statistics. Subtract $j$ copies of the fourth to match the last coordinate, then triangles to match the second. The first two weights differ by one, giving any remaining weight difference. In the difference between an input A and $C$, attach negative coefficients as tight blocks on the A side and positive ones on the $C$ side. Both sums now agree in all three statistics and keep their original seed deficits. If the common weight is even add one triangle to each. The copy counts are polynomial in the old table length, since each pair belongs to at most one triple.

Section 10 constructs realizations in $O(\log(\text{input length}))$ address bits for which the padded NO has a large group of coordinate symmetries. The argument uses correctness on the full language. Writers working only on an original SAT image, or using additional instance-specific cutoff information, remain outside its scope.

<a id="section-10"></a>

## 10. Why the matching NO table has a small circuit

For a block $L$ with nonzero elements a, give its copy with binary tag $z$ the addresses $`(a,(a_{i}z)_{i})`$. Give different block types disjoint head coordinates. In a triple inside one block the heads $a,b,a+b$ are distinct. Independence of $a,b$ forces the three tags to agree in each bit position. Thus the blocks have no cross triples, and every copy still has zero XOR. The source side can use consecutive tags. Choose the common address arity $d$ large enough for all copies and the old source addresses, using only $O(\log(\text{input length}))$ bits in total.

On the NO side use constant head coordinates and a constant number $m$ of rows containing $`p`$-bit tags. Leave unused bits fixed at zero and ensure $2^{p}$ exceeds every copy count. Fix $`h = \lceil \log_{2}(p+1)\rceil`$ initial positions of each tag. Permute the remaining $q = p-h$ positions simultaneously in every row. This acts by ordinary coordinate permutations. For each possible fixed header and each Hamming weight $i$ on the $q$ moving bits there is an orbit of size $\binom{q}{i}$. There are $2^{h} \ge q$ copies of every such size. Unions of these orbits realize every cardinality through $2^{p}$. Indeed, the orbit size at $i$ is at most $q$ times that at $i-1$. Once all sizes through $n$ have been realized, adding copies of a size at most $n+1$ extends the interval without gaps.

Use a union of orbits of the prescribed size for each block’s tag set. The padded NO has the required statistics and is fixed by this permutation group. At any tuple of $t$ output addresses its orbit is specified by the fixed heads and headers and the histogram of the $q$ columns of mt bits. For fixed $m,t$ there are polynomially many orbit types in $d$. Compute all counts by binary addition and use an arbitrary lookup on the $O(\log d)$ summary bits. Any equivariant output on this NO has an ordinary circuit of size $\mathrm{poly} (d)$, independently of which output values the writer assigns.

A correct cutoff must be smaller than that NO circuit size. Its matched hard input receives the same cutoff. Enumerate and test all circuits up to this bound on the written table. The running time is $2^{\mathrm{poly} (d)}$ and $d$ is logarithmic in the SAT input size. This proves the conditional obstruction in Section 9.

### 10.1 A limit of symmetric vertex encodings

There is also a sharp affine-symmetry bound for the six-wise-independent labels used in the source reduction. For $2^{\ell}$ vertex names with $\ell \ge 6$, making every affine permutation of the names lift to an affine transformation of their labels requires at least $\ell (\ell +1)/2$ label bits. The label $I + xx^{T}$ in symmetric-matrix coordinates attains equality. With coordinate permutations of names alone the leading coefficient $1/2$ persists. The archive gives both proofs.

<a id="section-11"></a>

## 11. Exactly how many fixed global parities suffice

Here $n$ is the number of input variables, $N = 2^{n}$ is the full table length, and $s = n^{2}$. Let $E$ denote all tables of ordinary unrestricted binary circuit size at most $s$. For a fixed linear map $H$ over the binary field, a decider whose only input about the table $T$ is HT can distinguish the two sides of the exact cutoff precisely when $E$ is constant on the cosets of $\ker H$.

For all sufficiently large $n$ the additive stabilizer of $E$ consists of just the zero table and the all-one table. A fixed deterministic linear sketch that preserves every exact-cutoff decision therefore needs rank at least $N-1$. This rank suffices.

The stabilizer is a linear space closed under input-coordinate flips because these flips preserve ordinary circuit size. It is therefore closed under Boolean derivatives. If it contains any nonconstant function, differentiate it in all but one coordinate of a highest-degree monomial. The result is an affine member $`x_{i} + a(x_{-i})`$ with nonzero coefficient on $`x_{i}`$. For every cheap $`(n-1)`$-variable $g$, stabilization makes $`x_i+g+a`$ cheap. For a nonconstant $`h, C(x_{i} + h) = C(h)+1`$. One XOR suffices, while fixing $`x_{i} = 0`$ deletes a direct reader. Constants already cost zero.

It follows that $g \mapsto g+a$ injects the $`(n-1)`$-input tables of size at most $s$ into those of size at most $s-1$. This is impossible if some $`(n-1)`$-input function has size exactly $s$. To obtain one, choose $`u = \lceil \log_{2}(16s \log_{2}(s+2))\rceil`$. Counting gives a $`u`$-input table above $s$. Along a path from zero changing one entry at a time, each change costs at most $u$ gates by XORing with a minterm. Immediately before first exceeding $s$ the cost $g$ is at least $s-u+1$. AND with $s-g$ fresh variables. Each adds exactly one gate, by setting its new variable to one. For large $n$ at least $u$ fresh variables are available, and dummy coordinates preserve the size.

The kernel must consequently be contained in the one-dimensional span of the all-one table. The sketch consisting of $T(x)+T(0)$ for $x \ne 0$ reaches the bound because the output sign is free. Any proof string seen alongside the same fixed sketch has the same set of possible transcripts on a coset. The statement allows unlimited postprocessing. At a promise gap between $s$ and As, the zero fiber alone still forces rank at least $N-O(As \log (n+As))$ by counting gate lists.

<a id="section-12"></a>

## 12. Interaction, ordinary queries and sharp row evidence

There is a public-coin interactive proof for $`C(T) \gt n^{2}`$ using $\mathrm{poly} (n)$ total communication and a single sequential pass over an arbitrary $`N`$-entry table. Encode all $`s`$-gate lists by $B = O(s \log (n+s))$ bits $w$. The claim is that for every $w$ there exist an address $x$ and a trace $z$ of the gate outputs on $x$ such that the final output differs from $T(x)$. Invalid pointers denote zero and shorter lists pad by projections. Arithmetize gate checks, pointer selection and the final disagreement. The matrix has individual degree at most $2s+3$ and accesses the table through its multilinear extension once.

Use the QBF protocol with multilinearization after each Boolean quantifier. For $m = B+n+s$ there are $O(m^{2})$ rounds. Challenges are fresh field elements. A field of polynomial size gives perfect completeness and soundness error at most $1/3$ by a univariate root bound. Each transcript has polynomially many bits in $n$. At the final challenge, recursive interpolation evaluates the table extension with $N-1$ pairwise combines in one pass and $O(n)$ field words. The honest prover is computationally unbounded. [Lund, Fortnow, Karloff and Nisan](https://lance.fortnow.com/papers/files/ip.pdf). [Shen, degree reduction](https://doi.org/10.1145/146585.146613).

### 12.1 A verifier may need nearly every row

For fixed $A \ge 1$ and all sufficiently large $n$ there are balanced $T$ with $`C(T) \gt As`$ and a distribution on size-$`s`$ tables with error at most $2^{-(1-o(1))n/A}$ at every address. Reserve $`r = \lceil \log_{2}(8An \log_{2} n)\rceil`$ lookup bits $y$ and one balance bit $b$. Let $`m_{0} = n-r-1`$. Choose an arbitrary $`m_{0}`$-bit word $p(y)$ on $`L = \lceil (1+\eta)As \log_{2}(As)/m_{0}\rceil`$ active addresses, zero elsewhere, with $`\eta = 1/\sqrt{\log_{2} n}`$. Some graph $T = b$ XOR $`[z=p(y)]`$ is hard by compact depth-first counting of gate lists. Its description count has leading exponent $`As \log_{2}(As)`$, while the free words offer $`m_{0}L`$ bits.

For a random binary matrix $H$ with $`\ell = \lfloor (1-5\eta)m_{0}/A\rfloor`$ rows, replace equality by $Hz=Hp(y)$. Every false equality has probability $2^{-\ell}$. A shared block-XOR circuit for $Hz$ costs $o(\eta s)$. For the entire $`\ell`$-output active lookup of $M=\ell L$ bits, split the low minterms into blocks of roughly $`\log_{2} M`$ and precompute all their subset ORs. Combining one choice per block for each output and high prefix costs $`(1+O(\log \log M/\log M))M/\log_{2} M`$ gates. The sum, including the final comparison, fits $s$. The archive gives the rounding and leading constants.

A cheating prover on a cheap table can simulate the honest hard-table strategy. Until an inspected entry differs, their coupled transcripts agree. A fixed positive acceptance gap thus requires $\Omega (2^{\ell})$ expected ordinary queries on the hard input. At $A = 1$ the worst-case minimum row-certificate size is **$`N^{1-o(1)}`$** in its lower bound and at most $N$, fixing its leading exponent. The hard examples are obtained by counting. A polynomial-length static deterministic certificate for all hard tables remains open.

<a id="section-13"></a>

## 13. A better guarantee from the full-budget quadratic key

Use the monograph’s original $`K = \lceil (102n+50)/50\rceil, L=3(n+1)K, R=16(L+2), s=8R, k=\lfloor \log_{2}(s/2)\rfloor`$ and $d=\lceil k/2\rceil$. There are at most $2^{L}$ lists of $K$ tests $ab+c=0$ with affine binary forms. The field $F$ has $2^{m}$ elements with $m$ the first $2\cdot 3^{j} \ge n+R$. For a point $x$ form $`\psi_{x}(Z)`$ with one monomial $Z^{j}$ for every subset $S$ of the support of $x$ of size at most $d$, where $j$ is the binary mask of $S$. The keyed bit is the dot product of $\beta$ with the binary coordinates of $`\psi_{x}(\alpha)`$.

A uniform pair $(\alpha,\beta)$ gives each color at least one third of every common zero set of size at least $s$, with failure probability $2^{-\Omega (L)}$. The same evaluator admits a deterministic choice of such a key in $2^{(13.240+o(1))L}$ time. At the original one-sixteenth share the coefficient falls below 2.510.

For a set $V$ with $v \ge s$ points and $t \le R$, make $t$ parallel copies of each formal $`\psi_{x}`$ row and truncate its binary linear matroid to $`\mathrm{rank}\,t`$. Every $T$ contained in $V$ has row rank at least $\min (t, \vert T\vert /4)$, using the cube Hilbert-function bound and $d \ge \lceil k/2\rceil$. Thus every subset of copies has size at most $v$ times its rank. Matroid partition yields $v$ independent $`t`$-element batches, with every point used exactly $t$ times. A minority fraction holding separately in every batch also holds on all of $V$. [Golovnev, Guo, Hatami, Nagargoje and Yan, Corollary 4](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.41). [Edmonds, matroid partition](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf).

At $t=R$, any nontrivial parity of the batch outputs has bias less than $2^{n-m}$. Its formal polynomial is nonzero of degree less than $2^{n}$. Uniform $\beta$ removes the bias unless this polynomial vanishes at $\alpha$. Fourier expansion bounds each $`R`$-bit pattern’s probability by $2^{1-R}$. With binary entropy $`H_{2}`$, the probability that some qualifying leaf has a color fraction below $\rho$ is bounded by $`2^{L+n+2-(1-H_{2}(\rho))R}`$. This proves the displayed guarantee and allows other fixed $\rho$ with $`H_{2}(\rho)\lt 15/16`$.

For deterministic choice, take $t$ near $`(L+n+2)/(1-H_{2}(\rho))`$. Fix $\alpha$ bit by bit to avoid all nonzero batch combinations. For a prefix coset A, count the bad roots by the degree of the gcd with its squarefree subspace polynomial, computed modulo each combination. Fix $\beta$ by the exact conditional probability of bad patterns, using linear equations on the remaining bits. Time is $2^{L+t+O(n)}$ with $2^{O(n)}$ workspace. Each point can then be evaluated in polynomial time with the selected key. Polynomial-time uniform selection for all dimensions remains open.

<a id="section-14"></a>

## 14. Vanishing bias with the same quadratic-length key

The same evaluator gives nearly equal color counts on larger supports. For all sufficiently large $n$, one $`O(n^{2})`$-bit key works for all varieties of the full weighted budget. On every variety $V$ of size at least $n^{3}$, each color occupies at least **$`(1-n^{-1/3})\vert V\vert /2`$** points. More generally any fixed support $n^{2+\eta}$ with $`\eta \gt 0`$ permits inverse-polynomial bias, with exponent depending on $\eta$. A deterministic key search costs $2^{O(n^{2})}$ time and $2^{O(n)}$ space.

For a scale $2^{u}$ put $B$ equal to the number of monomials of degree at most $d$ on $u$ bits. For an initial cube segment of size $j \le 2^{u}$, the number of its points of weight at most $d$ is at least $jB/2^{u}$. Both events are decreasing in the product order and are positively correlated under the uniform distribution. The sharp Hilbert bound makes this a row-rank lower bound for every $`j`$-point set. Thus on every $V$ of size at least $2^{u}$ the partition proof gives independent formal batches of $B$ rows, with equal multiplicity. $B$ can exceed the number of binary coordinates of the field.

Write $Z$ for the average output sign on one batch. For any positive integer $k'$, expand its $`2k'`$-th moment. The terms in which every row occurs an even number of times have total expectation at most $(2k'/B)^{k'}$, by pairing positions. Every other term is a nontrivial formal parity with bias at most $2^{-R}$. Hence $`E[Z^{2k'}] \le (2k'/B)^{k'} + 2^{-R}`$. At $`j = \lfloor \log_{2}(B/L)\rfloor \ge 24`$ choose $k' = \lceil 10L/j\rceil$. Markov’s inequality and a union bound over all scales and batches give bias at most $2^{-\lfloor 4j/9\rfloor}$, except with probability $2^{-\Omega (L)}$. For $`u \approx 3\log_{2} n`$ the row count $B$ is $`n^{3H_{2}(1/3)+o(1)}`$. Since $`(4/9)(3H_{2}(1/3)-2) \gt 1/3`$ the claimed exponent follows.

Derandomize the sum of the scaled even moments by conditional expectations. Group index tuples by the set of rows of odd multiplicity. There are at most $2^{O(L)}$ such subsets per batch at these parameters. Their coefficients depend only on their size and follow a two-neighbor recurrence. The same affine-prefix root counts as in Section 13, followed by conditional linear parities, evaluate the sum exactly. The archive gives the simultaneous bounds and finite replay.

The sharp rank formula also reduces concrete support thresholds. At $n = 24$ the original threshold was 480,256 points. A deterministically selected original-family key achieves one third of each color from **56,388** points, or one sixteenth from **5,811** points with a key chosen for that share. The finite verifier checks the threshold calculations and all 1,048,576 possible keys on a smaller field example.

<a id="section-15"></a>

## 15. Projections of quadratic leaves with small representations

Use Li’s explicit one-bit sumset extractor of error $\varepsilon$ at min-entropy $k = O(\log n)$. Put $M=2^{k}$ and $\gamma =1/2-\varepsilon$. In a layered graph label each edge by an $`n`$-bit vector. Let $V$ be the distinct sums along all source-to-sink paths and $E$ the number of edges after trimming. Different paths may have the same sum. If $b$ is the size of the smaller color class on $V$, then $\vert V\vert \le E(M-1) \max (M-1,\lfloor b/\gamma \rfloor)$. [Li, Theorem 1.7](https://arxiv.org/pdf/2303.06802).

At a vertex, every prefix sum plus every suffix sum belongs to $V$. If both sets have size at least $M$, each color has count at least $\gamma$ times the larger size, by independence and the maximum atom of a sum. Follow each path to the first edge on which the suffix count falls below $\max (M,\lfloor b/\gamma \rfloor +1)$. The source of this edge has fewer than $M$ prefixes. Each such edge accounts for at most the corresponding product of counts. Summing over edges proves the inequality. In particular $`\vert V\vert \gt E(M-1)^{2}`$ suffices for dispersal.

### 15.1 The probability law after projection

Give edges Markov transition probabilities. Let $p$ be the largest atom of the final sum and $D$ the sum, over layers, of their maximum outdegrees. If $p \le 1/(64EDM^{2})$, each output color has probability at least $3\gamma /4$. To prove this, stop when the maximum suffix atom first reaches $t=\sqrt{Ep/D}$. Conditional on that edge, prefix and suffix are independent. An event with prefix peak $`\gt 1/M`$ has probability $\le Mp/t$, since its two peak values can be concatenated. A child suffix peak $`\gt 1/M`$ from a parent below $t$ requires transition probability $\lt Mt$. The two failures together have mass $\le EMp/t + DMt = 2M\sqrt{EDp}$. Use the sumset extractor on every other stopping event.

Order $q$ local tests on at most $d$ linear forms each. At a cut store their values on the intersection of the linear spans used before and after it, of maximum dimension $w$. Append neutral tests to span any missing coordinates. Compatible assignments glue on the sum of two subspaces. Give each transition its contribution in a successively extended basis, then apply the desired affine projection to the edge labels. There are at most $q2^{w+d}$ edges. With $d\le 3$ for rank-two tests, logarithmic $w$ gives polynomial support thresholds at the full weighted budget. Uniform paths project with maximum atom equal to maximum fiber size divided by the leaf size.

The restriction has content. A plane-free support of size at least three needs exactly its cardinality in edges in any such graph. The Veronese quadratic graph reaches that obstruction with $2^{u}$ points on $u+\binom{u}{2}$ bits. The archive includes the matching proof, an explicit projected Hamming-ball family and examples with highly unequal fibers. Arbitrary reachable leaves remain open.

<a id="section-16"></a>

## 16. A rank test on an individual full table

For a bit table $T$ on $n$ essential variables and a subset $S$ of the variables, flatten the table into a matrix with row index $x$ restricted to $S$ and column index $x$ restricted to its complement. Let $r(S)$ be its binary rank. Set $h(\varnothing) = r(\varnothing)$. For nonempty $S$ take its larger of $r(S)$ and the smallest $`h(S\setminus\{i\})`$ over $i$ in $S$. Then $h$ of the full set is the least, over all variable orders, of the maximum rank encountered at a prefix. All matrices and the $`2^{n}`$-state recurrence can be evaluated deterministically in polynomial time in the full table length.

In a layered unambiguous read-once program with a fixed variable order, the accepting pairs at any cut form a disjoint union of rectangles, one per state. Prefix and suffix paths through a common state concatenate. Therefore each flattening matrix is the sum of at most one rank-one indicator per live state there. This also holds over the binary field. The program’s width in states is at least $h$ of the full set. For a wire-graph ordering of cutwidth $w$, the boundary has at most $2^{w}$ assignments at each layer, so $`\log_{2} h \le w`$.

The external cutwidth theorem gives $`w \le (M+\zeta)(g-n+1)+O_{\zeta}(\log^{2}(g+2))`$ for a trimmed $`g`$-gate circuit, any fixed $`\zeta \gt 0`$, with $M \le 0.2765836097$. Hence $h$ provides an ordinary asymptotic gate lower bound for each family on which it is large. At a balanced split a random binary square matrix of dimension $m=2^{n/2}$ has probability $\le 4\cdot 2^{-u^{2}}$ of $`\mathrm{rank}\,\le m-u`$. Union-bound over $`u`$-dimensional kernel subspaces using the binary Gaussian binomial formula, then over at most $2^{n}$ splits. For odd $n$ take a square submatrix of the wider flattening. With high probability $`\log_{2} h \ge \lfloor n/2\rfloor -o(1)`$. For these tables the rank test certifies the asymptotic coefficient $1+1/(2M)$, at least 2.8077, on ordinary gate count. The constants in the lower-order term come from the wire-graph theorem. [McGuire, Schlesinger and Williams, SIM and K2C(a)](https://github.com/rrwilliams0/circuit-lb-4.6155n/blob/main/proof.md).

### 16.1 What the finite checks establish

The rank calculation agrees with direct optimization over all orders on all 256 three-input tables. Two reproducible examples have optimal maximum ranks 14 on eight inputs and 30 on ten. The asymptotic coefficient uses the authors’ external cutwidth certificate. The archive supplies the table-rank computation, multiplexer census and recurrence, modular arithmetic checks, quadratic sampling checks and proofs of the verification results.

The eight-data De Morgan minimum is either 20 or 21. Sections 17–18 give the size-19 exclusion. Converting an arbitrary SAT instance to one exact ordinary MCSP instance still requires a uniform writer with a common YES and NO cutoff. Other remaining questions include the unrestricted polynomial-time key at the full quadratic budget, the reachable-leaf argument for every relevant minimum circuit, and a short static certificate of quadratic ordinary circuit hardness.

<a id="section-17"></a>

## 17. The structure forced at nineteen gates

Extend the five-input census of Section 3 by one gate layer. At eight gates it has 1,200,765 wirings and 486,356,960 final evaluations. It finds witnesses in 34 of the 39 target orbits through size eight. The recurrence on all labelled states now gives respective lower bounds of **13, 15 and 17** whenever five, six and seven data inputs remain free. At the full table, the single-reader bound at the 256 possible absorbing profiles is 19 on eight profiles, 20 on 126 and 21 on 122. The eight exceptional selector tables are the two constants and the six signed selector literals.

Assume a trimmed 19-gate circuit. Each datum has a single direct reader or three deletions would contradict the seven-free bound. Express every gate as AND with signed wires. Write $`y_{i}`$ for the datum XOR its absorbing bit, and write its reader as $`G_{i} = y_{i}`$ AND $`W_{i}`$. At the baseline all $`y_{i} = 0`$, and the output is the selector table of absorbing bits. Turning on $`y_{i}`$ changes exactly address $i$.

### 17.1 Following the unique successors

Start a group at each signal NOT $`G_{i}`$. When two active groups meet, merge them by AND. Their resulting flag $B$ equals the conjunction of their member signals NOT $`G_{i}`$. A group on $r$ members uses $r$ readers and $r-1$ merges. Fixing its members absorbingly forces every one of these $2r-1$ gates to constants. For $r \le 3$ at most $2r$ gates may disappear, by the free-data bounds above.

Thus a group with at most three members has precisely one successor, since the output still depends on the other data. This successor must read $B$ positively. A negative occurrence would force the successor constant, removing one further gate on its route to the nonconstant output. Its successor cannot be another data reader because each member has the avoiding path proved in Section 2.

Process the gates in topological order. If a gate receives exactly one active group $B$, close the group there. The closing gate computes $V$ AND $B$ for its other signed input $V$. If a merge reaches four or more members, stop it there and keep its output as a formal input $X=\neg B$. Its fan-out may be arbitrary. Groups cannot split while active and their closing gates are distinct.

A closed group costs $2r$ gates. A stopped group costs $2r-1$. With $k$ stopped groups, the eight data account for $16-k$ gates and the remaining selector circuit has at most $3+k$ gates. The only cases are $k = 0, 1$ or 2. In the last case both stopped groups have four members.

<a id="section-18"></a>

## 18. Checking the three possible selector circuits

With zero or one stopped group, set every formal input to zero and bypass each closing gate along $V$. Retain all other gates, including gates used only for guards. The resulting circuit $H$ has at most three or four gates on the three selectors and constant zero. Exhaust all signed AND lists of the required length, permitting redundant padding and taking any wire as output.

In this circuit a switched datum clamps one wire $v$ to a bit $t$ on a nonempty set $S$ of its receiving sockets, under a signed guard $W$. The output position counts as a socket. Signs account for either clamp bit. In the induced original order the baseline guard source occurs before the first affected receiving gate. A member of a stopped group clamps zero to one on a set shared with the other members. If $I$ is the output change from inverting $v$ on $S$, then **$`I`$ AND ($v$ XOR $t$) AND $`W`$** must equal the unit table at the datum’s address. The search tries all wire, socket, bit and guard choices meeting this condition.

Choose one surviving option at each address. For every pair, switch both data. Their output difference must be exactly the two corresponding addresses. When two physical clamps reach a common socket, they lie on one branch of bypassed copies of the same wire. Their affected socket sets are nested, with either order possible at equality. Disjoint cuts can be treated independently. A guard may itself read the other clamp if it was originally fed by the same source. The search tries each permitted order and guard connection, rejects cycles, and allows choices to vary across pairs. This includes every physical circuit. It leaves **zero** candidates among 154,440 ordered three-gate lists and 16,216,200 four-gate lists.

### 18.1 Two stopped groups

There are five other gates on three selectors and two formal inputs $X,Y$. If $X$ is formed first, all four of its guards are independent of both flags. The later four guards are independent of $Y$. Write $`d_{x}`$ for the output difference obtained by toggling $X$ alone from baseline. A guard for address $i$ in the earlier group must satisfy $`d_{x}`$ AND $`W = e_{i}`$ at baseline. The later group obeys the corresponding rule with $`d_{y}`$. Try all choices of flags, temporal orders, signed guards, roots, baseline polarities and partitions of the eight addresses into two sets of four.

A duplicate signed wire on the five independent formal inputs can be eliminated in the original circuit order. The enumeration then canonicalizes the remaining names and gate order as in Section 3, retaining wires used only for guards. It considers 16,950 unsigned topologies and 281,017 signed realizations. Across 11,596,276 root and baseline trials, **zero partitions** survive even the single-data tests. The archive includes the full contraction proof and both search programs. Each search family accepts a known 21-gate circuit as a positive control.

All three cases exclude 19 gates. The exact choice between 20 and 21 remains open. In the archive, run `verify.py` for the seven-gate census and `multiplexer/extended/verify_twenty.py` for the eight-gate census and the complete exclusion.

<a id="section-19"></a>

## 19. Fixing one of the eight data inputs

Fix any one data input to either Boolean value and leave all three selectors free. The resulting function needs **at least 18 gates**. It uses at most 19, since fixing a leaf in the 21-gate tree reduces one three-gate multiplexer to a single AND or OR. Input relabelling and simultaneous data and output complementation reduce all sixteen cofactors to the case $`x_{7}=0`$.

Assume a $`17`$-gate circuit for that cofactor. The five-input census and deletion recurrence give 15 gates whenever six data remain and 13 when five remain. Every free datum has one reader. Among the 128 absorbing profiles, four yield a deletion lower bound of 17, sixty-four yield 18, and sixty yield 19. The four exceptional baseline tables are 0, 15, 51 and 85 when the truth-table bit at address $i$ has weight $2^{i}$. Each is constant or a signed selector.

Apply the contraction of Section 17, now stopping a group as soon as it has at least three members. Groups of one or two members have a unique successor reading the neutral polarity. Each closed group costs $2r$ gates and each stopped group costs $2r-1$. There are at most two stopped groups. With zero or one, the remaining circuit has three or four gates. The socket and pair tests in Section 18 now require seven chosen addresses and exactly the specified one- or two-address differences on all eight rows. Members of a stopped group share one constant-zero carrier and its receiving sockets. No candidate survives.

### 19.1 The two possible pairs of stopped groups

Two stopped groups can contain three and four data, or three each. In the first case the five remaining gates have two formal flag inputs. A partition of seven addresses into the two group sizes must be realizable by signed guards and the corresponding one-flag output differences. The search tries all omitted addresses, group orders and baseline settings. No such partition survives.

In the second case keep the seventh datum’s one-member group as a third formal flag and keep its closing AND among the remaining six gates. The singleton flag has exactly one reader. Its baseline value on the signed wire entering that AND must be one. Order the three groups by the times their formal signals become available. A guard for one group may use only the selectors, constants and remaining gate outputs independent of that flag and every later flag. Enumerate the possible six-gate circuits on three selectors and three formal inputs, with the one-reader and baseline condition on the singleton.

There are 410,142 unsigned topologies, 16,008,455 irredundant signed realizations and 358,432,121 admissible flag, root and baseline trials. None splits seven distinct addresses into admissible sets of sizes 3, 3 and 1. A known 19-gate seven-data circuit passes the same response test. The archive gives the full case analysis and $`C`$# sources.

Fixing any one datum at an absorbing value saves at least two gates, so the cofactor result also proves $C(8) \ge 20$ directly. In a $`20`$-gate circuit, each datum would have one direct reader. That reader would have one successor consuming its neutral polarity. A third deletion would leave at most 17 gates for a cofactor requiring 18.
