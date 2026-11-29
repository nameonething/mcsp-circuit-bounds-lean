[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-04-section-12"></a>

#### 12. Interaction, ordinary queries and sharp row evidence

There is a public-coin interactive proof for $`C(T) \gt n^{2}`$ using $\mathrm{poly} (n)$ total communication and a single sequential pass over an arbitrary $`N`$-entry table. Encode all $`s`$-gate lists by $B = O(s \log (n+s))$ bits $w$. The claim is that for every $w$ there exist an address $x$ and a trace $z$ of the gate outputs on $x$ such that the final output differs from $T(x)$. Invalid pointers denote zero and shorter lists pad by projections. Arithmetize gate checks, pointer selection and the final disagreement. The matrix has individual degree at most $2s+3$ and accesses the table through its multilinear extension once.

Use the QBF protocol with multilinearization after each Boolean quantifier. For $m = B+n+s$ there are $O(m^{2})$ rounds. Challenges are fresh field elements. A field of polynomial size gives perfect completeness and soundness error at most $1/3$ by a univariate root bound. Each transcript has polynomially many bits in $n$. At the final challenge, recursive interpolation evaluates the table extension with $N-1$ pairwise combines in one pass and $O(n)$ field words. The honest prover is computationally unbounded. [Lund, Fortnow, Karloff and Nisan](https://lance.fortnow.com/papers/files/ip.pdf). [Shen, degree reduction](https://doi.org/10.1145/146585.146613).

##### 12.1 A verifier may need nearly every row

For fixed $A \ge 1$ and all sufficiently large $n$ there are balanced $T$ with $`C(T) \gt As`$ and a distribution on size-$`s`$ tables with error at most $2^{-(1-o(1))n/A}$ at every address. Reserve $`r = \lceil \log_{2}(8An \log_{2} n)\rceil`$ lookup bits $y$ and one balance bit $b$. Let $`m_{0} = n-r-1`$. Choose an arbitrary $`m_{0}`$-bit word $p(y)$ on $`L = \lceil (1+\eta)As \log_{2}(As)/m_{0}\rceil`$ active addresses, zero elsewhere, with $`\eta = 1/\sqrt{\log_{2} n}`$. Some graph $T = b$ XOR $`[z=p(y)]`$ is hard by compact depth-first counting of gate lists. Its description count has leading exponent $`As \log_{2}(As)`$, while the free words offer $`m_{0}L`$ bits.

For a random binary matrix $H$ with $`\ell = \lfloor (1-5\eta)m_{0}/A\rfloor`$ rows, replace equality by $Hz=Hp(y)$. Every false equality has probability $2^{-\ell}$. A shared block-XOR circuit for $Hz$ costs $o(\eta s)$. For the entire $`\ell`$-output active lookup of $M=\ell L$ bits, split the low minterms into blocks of roughly $`\log_{2} M`$ and precompute all their subset ORs. Combining one choice per block for each output and high prefix costs $`(1+O(\log \log M/\log M))M/\log_{2} M`$ gates. The sum, including the final comparison, fits $s$. The archive gives the rounding and leading constants.

A cheating prover on a cheap table can simulate the honest hard-table strategy. Until an inspected entry differs, their coupled transcripts agree. A fixed positive acceptance gap thus requires $\Omega (2^{\ell})$ expected ordinary queries on the hard input. At $A = 1$ the worst-case minimum row-certificate size is **$`N^{1-o(1)}`$** in its lower bound and at most $N$, fixing its leading exponent. The hard examples are obtained by counting. A polynomial-length static deterministic certificate for all hard tables remains open.

<a id="supplement-04-section-13"></a>

#### 13. A better guarantee from the full-budget quadratic key

Use the monograph’s original $`K = \lceil (102n+50)/50\rceil, L=3(n+1)K, R=16(L+2), s=8R, k=\lfloor \log_{2}(s/2)\rfloor`$ and $d=\lceil k/2\rceil$. There are at most $2^{L}$ lists of $K$ tests $ab+c=0$ with affine binary forms. The field $F$ has $2^{m}$ elements with $m$ the first $2\cdot 3^{j} \ge n+R$. For a point $x$ form $`\psi_{x}(Z)`$ with one monomial $Z^{j}$ for every subset $S$ of the support of $x$ of size at most $d$, where $j$ is the binary mask of $S$. The keyed bit is the dot product of $\beta$ with the binary coordinates of $`\psi_{x}(\alpha)`$.

A uniform pair $(\alpha,\beta)$ gives each color at least one third of every common zero set of size at least $s$, with failure probability $2^{-\Omega (L)}$. The same evaluator admits a deterministic choice of such a key in $2^{(13.240+o(1))L}$ time. At the original one-sixteenth share the coefficient falls below 2.510.

For a set $V$ with $v \ge s$ points and $t \le R$, make $t$ parallel copies of each formal $`\psi_{x}`$ row and truncate its binary linear matroid to $`\mathrm{rank}\,t`$. Every $T$ contained in $V$ has row rank at least $\min (t, \vert T\vert /4)$, using the cube Hilbert-function bound and $d \ge \lceil k/2\rceil$. Thus every subset of copies has size at most $v$ times its rank. Matroid partition yields $v$ independent $`t`$-element batches, with every point used exactly $t$ times. A minority fraction holding separately in every batch also holds on all of $V$. [Golovnev, Guo, Hatami, Nagargoje and Yan, Corollary 4](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.41). [Edmonds, matroid partition](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf).

At $t=R$, any nontrivial parity of the batch outputs has bias less than $2^{n-m}$. Its formal polynomial is nonzero of degree less than $2^{n}$. Uniform $\beta$ removes the bias unless this polynomial vanishes at $\alpha$. Fourier expansion bounds each $`R`$-bit pattern’s probability by $2^{1-R}$. With binary entropy $`H_{2}`$, the probability that some qualifying leaf has a color fraction below $\rho$ is bounded by $`2^{L+n+2-(1-H_{2}(\rho))R}`$. This proves the displayed guarantee and allows other fixed $\rho$ with $`H_{2}(\rho)\lt 15/16`$.

For deterministic choice, take $t$ near $`(L+n+2)/(1-H_{2}(\rho))`$. Fix $\alpha$ bit by bit to avoid all nonzero batch combinations. For a prefix coset A, count the bad roots by the degree of the gcd with its squarefree subspace polynomial, computed modulo each combination. Fix $\beta$ by the exact conditional probability of bad patterns, using linear equations on the remaining bits. Time is $2^{L+t+O(n)}$ with $2^{O(n)}$ workspace. Each point can then be evaluated in polynomial time with the selected key. Polynomial-time uniform selection for all dimensions remains open.

<a id="supplement-04-section-14"></a>

#### 14. Vanishing bias with the same quadratic-length key

The same evaluator gives nearly equal color counts on larger supports. For all sufficiently large $n$, one $`O(n^{2})`$-bit key works for all varieties of the full weighted budget. On every variety $V$ of size at least $n^{3}$, each color occupies at least **$`(1-n^{-1/3})\vert V\vert /2`$** points. More generally any fixed support $n^{2+\eta}$ with $`\eta \gt 0`$ permits inverse-polynomial bias, with exponent depending on $\eta$. A deterministic key search costs $2^{O(n^{2})}$ time and $2^{O(n)}$ space.

For a scale $2^{u}$ put $B$ equal to the number of monomials of degree at most $d$ on $u$ bits. For an initial cube segment of size $j \le 2^{u}$, the number of its points of weight at most $d$ is at least $jB/2^{u}$. Both events are decreasing in the product order and are positively correlated under the uniform distribution. The sharp Hilbert bound makes this a row-rank lower bound for every $`j`$-point set. Thus on every $V$ of size at least $2^{u}$ the partition proof gives independent formal batches of $B$ rows, with equal multiplicity. $B$ can exceed the number of binary coordinates of the field.

Write $Z$ for the average output sign on one batch. For any positive integer $k'$, expand its $`2k'`$-th moment. The terms in which every row occurs an even number of times have total expectation at most $(2k'/B)^{k'}$, by pairing positions. Every other term is a nontrivial formal parity with bias at most $2^{-R}$. Hence $`E[Z^{2k'}] \le (2k'/B)^{k'} + 2^{-R}`$. At $`j = \lfloor \log_{2}(B/L)\rfloor \ge 24`$ choose $k' = \lceil 10L/j\rceil$. Markov’s inequality and a union bound over all scales and batches give bias at most $2^{-\lfloor 4j/9\rfloor}$, except with probability $2^{-\Omega (L)}$. For $`u \approx 3\log_{2} n`$ the row count $B$ is $`n^{3H_{2}(1/3)+o(1)}`$. Since $`(4/9)(3H_{2}(1/3)-2) \gt 1/3`$ the claimed exponent follows.

Derandomize the sum of the scaled even moments by conditional expectations. Group index tuples by the set of rows of odd multiplicity. There are at most $2^{O(L)}$ such subsets per batch at these parameters. Their coefficients depend only on their size and follow a two-neighbor recurrence. The same affine-prefix root counts as in Section 13, followed by conditional linear parities, evaluate the sum exactly. The archive gives the simultaneous bounds and finite replay.

The sharp rank formula also reduces concrete support thresholds. At $n = 24$ the original threshold was 480,256 points. A deterministically selected original-family key achieves one third of each color from **56,388** points, or one sixteenth from **5,811** points with a key chosen for that share. The finite verifier checks the threshold calculations and all 1,048,576 possible keys on a smaller field example.

<a id="supplement-04-section-15"></a>

#### 15. Projections of quadratic leaves with small representations

Use Li’s explicit one-bit sumset extractor of error $\varepsilon$ at min-entropy $k = O(\log n)$. Put $M=2^{k}$ and $\gamma =1/2-\varepsilon$. In a layered graph label each edge by an $`n`$-bit vector. Let $V$ be the distinct sums along all source-to-sink paths and $E$ the number of edges after trimming. Different paths may have the same sum. If $b$ is the size of the smaller color class on $V$, then $\vert V\vert \le E(M-1) \max (M-1,\lfloor b/\gamma \rfloor)$. [Li, Theorem 1.7](https://arxiv.org/pdf/2303.06802).

At a vertex, every prefix sum plus every suffix sum belongs to $V$. If both sets have size at least $M$, each color has count at least $\gamma$ times the larger size, by independence and the maximum atom of a sum. Follow each path to the first edge on which the suffix count falls below $\max (M,\lfloor b/\gamma \rfloor +1)$. The source of this edge has fewer than $M$ prefixes. Each such edge accounts for at most the corresponding product of counts. Summing over edges proves the inequality. In particular $`\vert V\vert \gt E(M-1)^{2}`$ suffices for dispersal.

##### 15.1 The probability law after projection

Give edges Markov transition probabilities. Let $p$ be the largest atom of the final sum and $D$ the sum, over layers, of their maximum outdegrees. If $p \le 1/(64EDM^{2})$, each output color has probability at least $3\gamma /4$. To prove this, stop when the maximum suffix atom first reaches $t=\sqrt{Ep/D}$. Conditional on that edge, prefix and suffix are independent. An event with prefix peak $`\gt 1/M`$ has probability $\le Mp/t$, since its two peak values can be concatenated. A child suffix peak $`\gt 1/M`$ from a parent below $t$ requires transition probability $\lt Mt$. The two failures together have mass $\le EMp/t + DMt = 2M\sqrt{EDp}$. Use the sumset extractor on every other stopping event.

Order $q$ local tests on at most $d$ linear forms each. At a cut store their values on the intersection of the linear spans used before and after it, of maximum dimension $w$. Append neutral tests to span any missing coordinates. Compatible assignments glue on the sum of two subspaces. Give each transition its contribution in a successively extended basis, then apply the desired affine projection to the edge labels. There are at most $q2^{w+d}$ edges. With $d\le 3$ for rank-two tests, logarithmic $w$ gives polynomial support thresholds at the full weighted budget. Uniform paths project with maximum atom equal to maximum fiber size divided by the leaf size.

The restriction has content. A plane-free support of size at least three needs exactly its cardinality in edges in any such graph. The Veronese quadratic graph reaches that obstruction with $2^{u}$ points on $u+\binom{u}{2}$ bits. The archive includes the matching proof, an explicit projected Hamming-ball family and examples with highly unequal fibers. Arbitrary reachable leaves remain open.

<a id="supplement-04-section-16"></a>

#### 16. A rank test on an individual full table

For a bit table $T$ on $n$ essential variables and a subset $S$ of the variables, flatten the table into a matrix with row index $x$ restricted to $S$ and column index $x$ restricted to its complement. Let $r(S)$ be its binary rank. Set $h(\varnothing) = r(\varnothing)$. For nonempty $S$ take its larger of $r(S)$ and the smallest $`h(S\setminus\{i\})`$ over $i$ in $S$. Then $h$ of the full set is the least, over all variable orders, of the maximum rank encountered at a prefix. All matrices and the $`2^{n}`$-state recurrence can be evaluated deterministically in polynomial time in the full table length.

In a layered unambiguous read-once program with a fixed variable order, the accepting pairs at any cut form a disjoint union of rectangles, one per state. Prefix and suffix paths through a common state concatenate. Therefore each flattening matrix is the sum of at most one rank-one indicator per live state there. This also holds over the binary field. The program’s width in states is at least $h$ of the full set. For a wire-graph ordering of cutwidth $w$, the boundary has at most $2^{w}$ assignments at each layer, so $`\log_{2} h \le w`$.

The external cutwidth theorem gives $`w \le (M+\zeta)(g-n+1)+O_{\zeta}(\log^{2}(g+2))`$ for a trimmed $`g`$-gate circuit, any fixed $`\zeta \gt 0`$, with $M \le 0.2765836097$. Hence $h$ provides an ordinary asymptotic gate lower bound for each family on which it is large. At a balanced split a random binary square matrix of dimension $m=2^{n/2}$ has probability $\le 4\cdot 2^{-u^{2}}$ of $`\mathrm{rank}\,\le m-u`$. Union-bound over $`u`$-dimensional kernel subspaces using the binary Gaussian binomial formula, then over at most $2^{n}$ splits. For odd $n$ take a square submatrix of the wider flattening. With high probability $`\log_{2} h \ge \lfloor n/2\rfloor -o(1)`$. For these tables the rank test certifies the asymptotic coefficient $1+1/(2M)$, at least 2.8077, on ordinary gate count. The constants in the lower-order term come from the wire-graph theorem. [McGuire, Schlesinger and Williams, SIM and K2C(a)](https://github.com/rrwilliams0/circuit-lb-4.6155n/blob/main/proof.md).

##### 16.1 What the finite checks establish

The rank calculation agrees with direct optimization over all orders on all 256 three-input tables. Two reproducible examples have optimal maximum ranks 14 on eight inputs and 30 on ten. The asymptotic coefficient uses the authors’ external cutwidth certificate. The archive supplies the table-rank computation, multiplexer census and recurrence, modular arithmetic checks, quadratic sampling checks and proofs of the verification results.

The eight-data De Morgan minimum is either 20 or 21. Sections 17–18 give the size-19 exclusion. Converting an arbitrary SAT instance to one exact ordinary MCSP instance still requires a uniform writer with a common YES and NO cutoff. Other remaining questions include the unrestricted polynomial-time key at the full quadratic budget, the reachable-leaf argument for every relevant minimum circuit, and a short static certificate of quadratic ordinary circuit hardness.

<a id="supplement-04-section-17"></a>

#### 17. The structure forced at nineteen gates

Extend the five-input census of Section 3 by one gate layer. At eight gates it has 1,200,765 wirings and 486,356,960 final evaluations. It finds witnesses in 34 of the 39 target orbits through size eight. The recurrence on all labelled states now gives respective lower bounds of **13, 15 and 17** whenever five, six and seven data inputs remain free. At the full table, the single-reader bound at the 256 possible absorbing profiles is 19 on eight profiles, 20 on 126 and 21 on 122. The eight exceptional selector tables are the two constants and the six signed selector literals.

Assume a trimmed 19-gate circuit. Each datum has a single direct reader or three deletions would contradict the seven-free bound. Express every gate as AND with signed wires. Write $`y_{i}`$ for the datum XOR its absorbing bit, and write its reader as $`G_{i} = y_{i}`$ AND $`W_{i}`$. At the baseline all $`y_{i} = 0`$, and the output is the selector table of absorbing bits. Turning on $`y_{i}`$ changes exactly address $i$.

##### 17.1 Following the unique successors

Start a group at each signal NOT $`G_{i}`$. When two active groups meet, merge them by AND. Their resulting flag $B$ equals the conjunction of their member signals NOT $`G_{i}`$. A group on $r$ members uses $r$ readers and $r-1$ merges. Fixing its members absorbingly forces every one of these $2r-1$ gates to constants. For $r \le 3$ at most $2r$ gates may disappear, by the free-data bounds above.

Thus a group with at most three members has precisely one successor, since the output still depends on the other data. This successor must read $B$ positively. A negative occurrence would force the successor constant, removing one further gate on its route to the nonconstant output. Its successor cannot be another data reader because each member has the avoiding path proved in Section 2.

Process the gates in topological order. If a gate receives exactly one active group $B$, close the group there. The closing gate computes $V$ AND $B$ for its other signed input $V$. If a merge reaches four or more members, stop it there and keep its output as a formal input $X=\neg B$. Its fan-out may be arbitrary. Groups cannot split while active and their closing gates are distinct.

A closed group costs $2r$ gates. A stopped group costs $2r-1$. With $k$ stopped groups, the eight data account for $16-k$ gates and the remaining selector circuit has at most $3+k$ gates. The only cases are $k = 0, 1$ or 2. In the last case both stopped groups have four members.

<a id="supplement-04-section-18"></a>

#### 18. Checking the three possible selector circuits

With zero or one stopped group, set every formal input to zero and bypass each closing gate along $V$. Retain all other gates, including gates used only for guards. The resulting circuit $H$ has at most three or four gates on the three selectors and constant zero. Exhaust all signed AND lists of the required length, permitting redundant padding and taking any wire as output.

In this circuit a switched datum clamps one wire $v$ to a bit $t$ on a nonempty set $S$ of its receiving sockets, under a signed guard $W$. The output position counts as a socket. Signs account for either clamp bit. In the induced original order the baseline guard source occurs before the first affected receiving gate. A member of a stopped group clamps zero to one on a set shared with the other members. If $I$ is the output change from inverting $v$ on $S$, then **$`I`$ AND ($v$ XOR $t$) AND $`W`$** must equal the unit table at the datum’s address. The search tries all wire, socket, bit and guard choices meeting this condition.

Choose one surviving option at each address. For every pair, switch both data. Their output difference must be exactly the two corresponding addresses. When two physical clamps reach a common socket, they lie on one branch of bypassed copies of the same wire. Their affected socket sets are nested, with either order possible at equality. Disjoint cuts can be treated independently. A guard may itself read the other clamp if it was originally fed by the same source. The search tries each permitted order and guard connection, rejects cycles, and allows choices to vary across pairs. This includes every physical circuit. It leaves **zero** candidates among 154,440 ordered three-gate lists and 16,216,200 four-gate lists.

##### 18.1 Two stopped groups

There are five other gates on three selectors and two formal inputs $X,Y$. If $X$ is formed first, all four of its guards are independent of both flags. The later four guards are independent of $Y$. Write $`d_{x}`$ for the output difference obtained by toggling $X$ alone from baseline. A guard for address $i$ in the earlier group must satisfy $`d_{x}`$ AND $`W = e_{i}`$ at baseline. The later group obeys the corresponding rule with $`d_{y}`$. Try all choices of flags, temporal orders, signed guards, roots, baseline polarities and partitions of the eight addresses into two sets of four.

A duplicate signed wire on the five independent formal inputs can be eliminated in the original circuit order. The enumeration then canonicalizes the remaining names and gate order as in Section 3, retaining wires used only for guards. It considers 16,950 unsigned topologies and 281,017 signed realizations. Across 11,596,276 root and baseline trials, **zero partitions** survive even the single-data tests. The archive includes the full contraction proof and both search programs. Each search family accepts a known 21-gate circuit as a positive control.

All three cases exclude 19 gates. The exact choice between 20 and 21 remains open. In the archive, run `verify.py` for the seven-gate census and `multiplexer/extended/verify_twenty.py` for the eight-gate census and the complete exclusion.

<a id="supplement-04-section-19"></a>

#### 19. Fixing one of the eight data inputs

Fix any one data input to either Boolean value and leave all three selectors free. The resulting function needs **at least 18 gates**. It uses at most 19, since fixing a leaf in the 21-gate tree reduces one three-gate multiplexer to a single AND or OR. Input relabelling and simultaneous data and output complementation reduce all sixteen cofactors to the case $`x_{7}=0`$.

Assume a $`17`$-gate circuit for that cofactor. The five-input census and deletion recurrence give 15 gates whenever six data remain and 13 when five remain. Every free datum has one reader. Among the 128 absorbing profiles, four yield a deletion lower bound of 17, sixty-four yield 18, and sixty yield 19. The four exceptional baseline tables are 0, 15, 51 and 85 when the truth-table bit at address $i$ has weight $2^{i}$. Each is constant or a signed selector.

Apply the contraction of Section 17, now stopping a group as soon as it has at least three members. Groups of one or two members have a unique successor reading the neutral polarity. Each closed group costs $2r$ gates and each stopped group costs $2r-1$. There are at most two stopped groups. With zero or one, the remaining circuit has three or four gates. The socket and pair tests in Section 18 now require seven chosen addresses and exactly the specified one- or two-address differences on all eight rows. Members of a stopped group share one constant-zero carrier and its receiving sockets. No candidate survives.

##### 19.1 The two possible pairs of stopped groups

Two stopped groups can contain three and four data, or three each. In the first case the five remaining gates have two formal flag inputs. A partition of seven addresses into the two group sizes must be realizable by signed guards and the corresponding one-flag output differences. The search tries all omitted addresses, group orders and baseline settings. No such partition survives.

In the second case keep the seventh datum’s one-member group as a third formal flag and keep its closing AND among the remaining six gates. The singleton flag has exactly one reader. Its baseline value on the signed wire entering that AND must be one. Order the three groups by the times their formal signals become available. A guard for one group may use only the selectors, constants and remaining gate outputs independent of that flag and every later flag. Enumerate the possible six-gate circuits on three selectors and three formal inputs, with the one-reader and baseline condition on the singleton.

There are 410,142 unsigned topologies, 16,008,455 irredundant signed realizations and 358,432,121 admissible flag, root and baseline trials. None splits seven distinct addresses into admissible sets of sizes 3, 3 and 1. A known 19-gate seven-data circuit passes the same response test. The archive gives the full case analysis and $`C`$# sources.

Fixing any one datum at an absorbing value saves at least two gates, so the cofactor result also proves $C(8) \ge 20$ directly. In a $`20`$-gate circuit, each datum would have one direct reader. That reader would have one successor consuming its neutral polarity. A third deletion would leave at most 17 gates for a cofactor requiring 18.

<a id="supplement-05"></a>

### 10.5  Linear specifications and evidence for ordinary circuit hardness

[Standalone Markdown edition](../../../research/reports/Linear-specifications-and-circuit-evidence.md)



#### Contents

- [1. Linear specifications and the circuit budget](#supplement-05-section-1)
- [2. How many parities are needed?](#supplement-05-section-2)
- [3. Fold the address space without losing rank](#supplement-05-section-3)
- [4. Store one field element per interval](#supplement-05-section-4)
- [5. Count the gates and fingerprint the table](#supplement-05-section-5)
- [6. An easy distribution for every fixed measurement list](#supplement-05-section-6)
- [7. Why the parity answers look uniform](#supplement-05-section-7)
- [8. Compress a bin with a short independent seed](#supplement-05-section-8)
- [9. Cover every adaptive transcript](#supplement-05-section-9)
- [10. Recover a cover through an unknown decoder](#supplement-05-section-10)
- [11. Which encoders permit deterministic recovery?](#supplement-05-section-11)
- [12. Read-once supports from ternary coefficients](supplements-05.md#supplement-05-section-12)
- [13. A sharp obstruction for polynomial images](supplements-05.md#supplement-05-section-13)
- [14. Why every high-entropy source has small capture](supplements-05.md#supplement-05-section-14)
- [15. A more efficient restriction for dependent ANDs](supplements-05.md#supplement-05-section-15)
- [16. How the gate budget changes the answer](supplements-05.md#supplement-05-section-16)
- [17. An interactive proof with two table parities](supplements-05.md#supplement-05-section-17)
- [18. Why the two checks suffice](supplements-05.md#supplement-05-section-18)
- [19. One table parity cannot give the same guarantee](supplements-05.md#supplement-05-section-19)
- [20. How long must a single static proof be?](supplements-05.md#supplement-05-section-20)
- [21. A deterministic compiler for dense systems](supplements-05.md#supplement-05-section-21)

<a id="supplement-05-section-1"></a>

#### 1. Linear specifications and the circuit budget

Suppose we know the parity of the entries in each of $d$ chosen subsets of a truth table. How small a circuit can still agree with all $d$ observations? The answer has the same leading term for every independent system of measurements.

For fixed $`\delta \gt 0`$ and $n^{1+\delta} \le d \le 2^{n}$, every rank-$`d`$ parity specification has a completion of ordinary gate size at most **$`(1+o(1))d/\log_{2} d`$**. For every such measurement matrix, some right-hand side requires that many gates to leading order.

A deterministic compiler runs in polynomial time in the full table length throughout this range. For a fixed measurement matrix the completions it produces form a binary linear space. Only a small lookup changes with the answers. Section 21 gives the deterministic construction for dense systems.

##### 1.1 What this settles

**Ordinary MCSP evidence.** At gate budget $s=n^{2}$, the fewest table-specific parities that can rule out every easy circuit is $`(1+o(1))s \log_{2}s`$ for every hard table. A randomized decision algorithm with fixed two-sided error needs just as many, even when it chooses measurements adaptively. Sections 2–9 prove both statements.

**Proofs of hardness.** At the same budget, two global parities are necessary and sufficient for an interactive proof with perfect completeness and soundness error $1/3$. Sections 17–20 also determine the optimal static proof length at two queries and error $1/4$ when verification time is unrestricted.

**Wide incidence sketches.** A randomized algorithm extracts an approximate cover from any polynomial-range encoder admitting a small fitting circuit, even with an arbitrary hidden decoder. There are exact deterministic recovery results for several hidden function classes. Sections 10–12 give their hypotheses.

**Quadratic zero sets.** The supremal support-entropy rate for avoiding all polynomial sources of any fixed positive degree at growing sublinear min-entropy is $`\log_{2}(3/2)`$. Sections 13–15 give the obstruction, its matching upper bound and a separate result for dependent AND gates.

Binary gates have unrestricted fan-out. Section 16 gives the larger-budget extension and a finite exact result for smaller budgets. The source archive includes the detailed arguments and checks. A deterministic polynomial-time reduction from SAT to one ordinary MCSP instance remains open.

<a id="supplement-05-section-2"></a>

#### 2. How many parities are needed?

Let $N=2^{n}$ and let $`E_{s}`$ be the set of $`n`$-input truth tables having at most $s=n^{2}$ full-basis binary gates. For one table $T$ outside $`E_{s}`$, a parity certificate is a list of observed linear measurements such that no table in $`E_{s}`$ gives those same answers. Its cost is their binary rank. Measurements may depend on $T$.

| Access model | Number of independent bits |
| --- | --- |
| A certificate for a particular hard table | $`(1+o(1))s \log_{2} s`$ for every hard table |
| One nonadaptive randomized linear sketch, worst-case error $1/3$ | $`(1+o(1))s \log_{2} s`$, optimal |
| Adaptive randomized parities, worst-case two-sided error $1/3$ | $`(1+o(1))s \log_{2} s`$, optimal |
| A certificate that the zero table is easy | $`N - (1+o(1))s \log_{2} s`$ |
| One fixed deterministic linear sketch exact on all tables | Exactly $N-1$ for all large $n$, from the preceding companion |

For the hard-table lower bound, every set of fewer than $`(1-\varepsilon)s \log_{2} s`$ observations has an easy completion, for each fixed $`\varepsilon \gt 0`$ and large $n$. For the upper bound a uniformly random linear map with $`\lceil \log_{2} \vert E_{s}\vert \rceil +1`$ output bits separates a fixed hard $T$ from every easy table with positive probability. Section 5 bounds $`\vert E_{s}\vert`$ and gives a succinct field construction.

For the zero table, the accepting fiber is a subspace contained in $`E_{s}`$, so its dimension is at most $`\log_{2} \vert E_{s}\vert`$. The linear right inverse of the synthesis theorem supplies a subspace of dimension $`\lfloor (1-\varepsilon)s \log_{2}s\rfloor`$ consisting entirely of easy tables. Testing the orthogonal complement certifies zero at the displayed codimension.

These bounds concern the information needed. Verifying that no small circuit has the reported fingerprint can require a search through circuit descriptions. The resulting polynomial-length fingerprint has no known polynomial-time static verification procedure for all hard inputs.

<a id="supplement-05-section-3"></a>

#### 3. Fold the address space without losing rank

For Sections 3–9 take $d$ polynomial in $n$ and at least $n^{1+\delta}$. Section 16 gives the estimates for larger $d$.

Write the measurements as a binary $`d`$-by-$`N`$ matrix $A$ with columns indexed by $`n`$-bit addresses in numerical order. The required output is a Boolean table $T$ with $AT=b$. Take the first $d$ columns that successively increase rank. Denote their indices by $`p_{1} \lt \cdots \lt p_{d}`$. A binary linear hash $h$ to $`r \le 2\lceil \log_{2}d\rceil +2`$ bits can separate these positions. For example, multiply the address by a nonzero $`n`$-bit field element and take $r$ output bits. Each pair collides with probability less than $2^{-r}$.

Use a field $K$ with $`2^{m} \gt 2`$nd and $m=O(\log n)$. For a seed $t\in K^{n}$ put $`u(x)=\prod_{i:x_{i}=1} t_{i}`$. Form a $`K`$-valued matrix $C$ by adding A’s columns in each hash bucket, weighting column $x$ by $u(x)$. The folded matrix has only $\mathrm{poly} (d)$ columns. We can choose the weights to retain $`\mathrm{rank}\,d`$ even when ordinary addition within the buckets would give zero.

The minor on $`h(p_{1}),\ldots,h(p_{d})`$ is a nonzero polynomial in $t$. Under $`t_{i}=Z^{2^{i}}`$ with zero-based indices its unique lowest power of $Z$ comes from the greedy basis.

Indeed, a nonzero determinant term in Cauchy–Binet uses a basis of A with one column per selected bucket. The exponent is the sum of its address indices. Its $`j`$-th index is at least $`p_{j}`$ for every $j$, so only the greedy basis attains the minimum sum. Its binary determinant equals one. Before the substitution the multivariate degree is at most nd. Some $t\in K^{n}$ therefore works by the polynomial root bound.

There is a deterministic choice in $\mathrm{poly} (N)$ time. Specialize one $`t_{i}`$ at a time to an element of $K$, keeping the remaining variables at the displayed powers of $Z$. The degree in $`t_{i}`$ is at most $d$, so some choice preserves a nonzero polynomial in $Z$. Each univariate test has degree at most $d(N-1)$ and can be made by exact arithmetic or by testing an extension field of polynomial size in $N$. The field multiplication hash can likewise be found by testing at most $N$ scalars.

The argument uses the minimum-weight basis to prevent cancellation in characteristic two. Related general rank-condensation constructions are described by [Forbes and Guruswami](https://arxiv.org/abs/1411.7455).

<a id="supplement-05-section-4"></a>

#### 4. Store one field element per interval

Expand each of $`C`$’s short-address columns into $m$ binary columns using a fixed basis of $K$. The binary rank is $d$. A nonzero binary row relation would also be a row relation on $C$ over $K$. Traverse the short addresses in order, closing an interval when its columns increase the previous binary span by at least $k$ dimensions. Each interval gains at most $k+m-1$ dimensions. Permit a shorter final interval. The number $J$ of intervals satisfies $J\le d/k+1$.

Extend a binary basis by the new columns in each interval. One invertible binary row change $P$ sends the successive basis columns to unit vectors. The rows assigned to an interval vanish on all earlier intervals. Within their own interval their $`K`$-valued coefficient rows are independent over the binary field.

Use an extension $L$ of $K$ with binary degree $`\ell =\Theta ((\log_{2}d)^{4})`$. Set $`k=\ell -m-\lceil \log_{2}((d+1)(r+1))\rceil -3`$, so $\ell /k$ tends to one. On a short address $y$ use $`v(y)=\prod_{i:y_{i}=1} z_{i}`$ for one common $z\in L^{r}$. For row $i$ and interval $g$ let $`Q_{i}^{g}`$ be the sum over that interval of (PC$`)_{iy} v(y`$). On any diagonal block, every nonzero binary combination of its $`Q_{i}^{g}`$ is a nonzero polynomial of degree at most $r$. Independence supplies a nonzero coefficient, and each $y$ has its own squarefree monomial.

At most $J\cdot 2^{k+m}$ such polynomials must stay nonzero. Their total failure probability at random $z$ is at most $J\cdot 2^{k+m}r/2^{\ell}\lt 1$. An exhaustive search over at most $2^{O((\log n)^{5})}$ seeds is polynomial in $N$ for fixed asymptotic parameters.

For a fixed nonzero binary functional $\lambda$ on $L$, output

```math
T(x)=\lambda (u(x)v(h(x))H_{g(h(x))}).
```

The only syndrome-dependent data are the $J$ field elements $`H_{g}`$.

In each diagonal block the values $`Q_{i}^{g}`$ are binary independent in $L$. Multiplication followed by $\lambda$ is a nondegenerate pairing, since multiplication by a nonzero field element is bijective. The bits of $`H_{g}`$ therefore control all required bits in that block. Solve the blocks from last to first. Equivalently, use binary Gaussian elimination on the whole packed system with free variables set to zero. This defines a linear right inverse.

<a id="supplement-05-section-5"></a>

#### 5. Count the gates and fingerprint the table

The fixed hash costs $O(nr)$ gates. Compute $u$ by $n$ conditional multiplications by fixed $`K`$-elements, using $O(nm^{2})$ binary gates. Computing $v$ and doing the final $`L`$-arithmetic takes a polynomial in $\log n$. Compare the short address with the $J-1$ interval endpoints and sum the comparison bits, costing $O(J(r+\log J))$. These costs are $o(d/\log d)$ in the stated range.

The memory contains $M=J\ell \le (1+o(1))d$ bits. To read its $\ell$ outputs, split the low $`2 \log_{2}\log_{2} M + O(1)`$ address bits from the high prefix. Partition the low minterms into groups of $`t=\lfloor \log_{2}M-5\log_{2}\log_{2}M\rfloor`$. In each group build every subset OR. For each output and active high prefix select one subset per group, OR the selections, AND with the high prefix, and OR the results. Pad the last prefix with zeros. The catalogs cost $o(M/\log M)$. The main term is $`(1+o(1))M/\log_{2} M`$, including the high- and low-prefix indicators. The archive gives the rounding.

For the lower bound, expand a $`g`$-gate circuit depth first from the output. Expand each gate on first visit and use its assigned name thereafter. The resulting binary tree has $g+1$ leaves. Each leaf names a variable, constant or gate in $`\log_{2}(n+g+2)`$ bits, rounded up. The shape, signs and gate operations cost $O(g+1)$ more bits. At $`g=(1-\varepsilon)d/\log_{2}d`$ this counts fewer than $2^{d}$ functions, while a rank-$`d`$ specification has exactly $2^{d}$ syndromes. This proves the worst-case leading constant for each matrix.

##### 5.1 A succinct hard-table certificate

Interpret a table $F$ as the coefficient vector of $`P_{F}(Z)=\sum_{x\lt N} F(x)Z^{x}`$. Take a binary field with more than $`N\vert E_{s}\vert /\gamma`$ elements. For fixed hard $T$ each easy $F$ can collide at only $N-1$ or fewer evaluation points, by the nonzero polynomial $`P_{F}-P_{T}`$. A uniform point separates $T$ from every easy $F$ with probability at least $1-\gamma$. Its coordinates and the fingerprint each have $`(1+o(1))s \log_{2}s`$ bits for fixed $\gamma$. A prescribed point can be checked against $T$ in a single sequential pass.

Enumerating the easy outputs to test range membership costs $2^{O(s \log s)}\mathrm{poly} (N)$ time. Earlier bounds for partial tables with specified individual entries provide related context. [Andreev et al., §2](https://eccc.weizmann.ac.il/report/1996/055/revision/1/download/).

<a id="supplement-05-section-6"></a>

#### 6. An easy distribution for every fixed measurement list

For a two-sided lower bound we need one distribution on easy tables that works for all measurement lists. For any fixed small $`\xi \gt 0`$ and $d$ of order $s \log s$, choose the first hash and the first field weights at random as in Section 3, now with $`2^{r} \gt d^{2}/\xi`$ and $`\vert K\vert \gt `$ nd$`/\xi`$. For any fixed rank-$`d`$ matrix the first folded matrix has full rank except with probability at most $2\xi$. The distribution is independent of that matrix.

Take a power of two $b$ giving $k=d/b$ between $(\log d)^{4}$ and $2(\log d)^{4}$. Hash the short addresses a second time to $b$ bins, using $`t`$-wise independent bin labels, where $`t=\lceil 10 \log_{2}(d/\xi)/\eta \rceil`$ and $`\eta =(\log_{2}d)^{-1/4}`$. A random degree-$`(t-1)`$ polynomial on the $`r`$-bit field followed by truncation supplies these labels. The second hash costs $\mathrm{polylog} (n)$ gates.

For the analysis select $d$ independent binary columns of the first folded matrix. Each short address contributes a weight $`w_{y} \le m`$ to this selection. With probability at least $1-\xi$ every bin gets at most $`K_{0}=\lceil (1+\eta)k\rceil`$ pivot bits. For one bin normalize the selected weights by $m$. Its total $S$ has mean $\mu =k/m$. The expected sum of ordered products on $t$ distinct cells is at most $\mu^{t}$ by $`t`$-wise independence. When $`S\gt t`$ this sum is at least $S(S-1)\cdots (S-t+1)$, since each item weighs at most one. At $S\ge (1+\eta)\mu$ the tail is at most $`[\mu /((1+\eta)\mu -t)]^{t}`$. Here $t\le \eta \mu /2$ for large $n$. Union over $b$ bins.

In each bin $g$ store two independent uniform field elements $`a_{g}, b_{g}`$. The table returns $`\lambda (u(x)b_{g}a_{g}^{y})`$ with $y=h(x)$. Only the short address $y$ is used as an exponent.

Choose the last field’s degree $\ell$ to be the smallest multiple of $m$ at least $`K_{0}/2+r+\tfrac{1}{2} \log_{2}b+\log_{2}(1/\xi)+3`$. The pooled memory is $2b\ell =(1+o(1))d$ bits. Field powering has only $r$ input exponent bits and polylogarithmic field degree. Thus every table in the distribution has ordinary size at most $`(1+o(1))d/\log_{2}d`$. The choices of pivots above enter only the proof of its distributional guarantee.

<a id="supplement-05-section-7"></a>

#### 7. Why the parity answers look uniform

Condition on a good first-stage matrix and bin layout. Each nonzero binary combination of the $d$ measurements supplies a nonzero word on the selected $d$ pivots. If the word occupies $j$ bins, then in each occupied bin the corresponding field polynomial in $`a_{g}`$ has a nonzero coefficient and degree less than $2^{r}$. Averaging over the independent $`b_{g}`$ makes the expected sign zero unless that polynomial vanishes at $`a_{g}`$. The absolute bias of the parity is therefore at most $2^{j(r-\ell)}$.

There are at most $`\binom{b}{j}\cdot 2^{K_{0}j}`$ combinations using $j$ bins. The sum of squared biases is bounded by $`(1+2^{K_{0}+2r-2\ell})^{b}-1 \lt \xi^{2}`$. Parseval and Cauchy–Schwarz give total variation distance at most $\xi /2$ from the uniform syndrome. Including the exceptional choices gives distance at most $4\xi$. Smaller-rank lists follow by extending and projecting.

Set $`d=\lfloor c s \log_{2}s\rfloor`$ with any fixed $c\lt 1$. Every sampled table is easy, while a uniformly random table is hard with probability $1-o(1)$. For each fixed coin setting of a nonadaptive algorithm the two answer distributions are within $4\xi$, and averaging preserves the bound. Choosing $\xi$ small compared with the required acceptance gap rules out any such algorithm. Section 5 gives the matching upper bound.

##### 7.1 A way to fill a residual syndrome space

Set $\ell$ instead to at least $`K_{0}+r+\log_{2}(b/\xi)+3`$, rounded to a multiple of $m$. Now the sum of absolute biases is below $\xi$. Conditional on the initial good parameters, the bias for one character equals the probability over the $`a_{g}`$ that the character annihilates every memory value $`b_{g}`$. By a union bound, except with probability $\xi$, no nonzero character annihilates that memory. The linear memory map then spans all $d$ syndrome bits. Adding the exceptional initial probabilities gives success at least $1-4\xi$ for each fixed system. Smaller-rank systems follow by extension.

The larger field yields size $`(2+o(1))d/\log_{2}d`$ for this stronger property. Sections 8–9 apply it only to a vanishing fraction of the original $d$ dimensions. This lets a decision procedure choose its parity queries adaptively while retaining the sharp leading constant in the lower bound.

The finite replay compares the exact syndrome distribution with the product of finite-field root counts on 280 Fourier coefficients. It separately verifies the load estimate’s moment identity on every quadratic hash on eight inputs.

<a id="supplement-05-section-8"></a>

#### 8. Compress a bin with a short independent seed

Keep the successful first fold and balanced bins of Section 6. Choose a basis of $d$ binary columns for the analysis. At most $`q_{g}\le K_{0}`$ of them lie in bin $g$. The column indexed by a short address $y$ and a field coordinate $j$ records the $`j`$-th binary coefficient of that folded column. Together $z=(y,j)$ has $u=O(\log d)$ bits. Pad with zero columns at invalid coordinates and outside the bin.

For $`\varepsilon =1/\log_{2}d`$ and

```math
\ell =K_{0}+\lceil \log_{2}(4/\varepsilon)\rceil +1,
```

each bin chooses a binary matrix $S$ with $\ell$ columns from a short seed. For every fixed rank-$`q`$ system $B$ on its local coordinates, with $`q\le K_{0}`$, the compressed matrix BS still has $`\mathrm{rank}\,q`$ with probability at least $1-3\varepsilon$.

First hash $z$ to $p=O(\log \log d)$ bits using a random field multiplier, with $`2^{p}\gt K_{0}^{2}/\varepsilon`$. A bin’s $q$ greedy pivots collide with probability at most $\varepsilon$. Apply the weighted folding argument of Section 3 to the binary system $B$, using a field of degree $`m'=\lceil \log_{2}(2uK_{0}/\varepsilon)\rceil`$. The chance of losing rank at this step is at most $\varepsilon$. Expand each folded column in its binary basis. The resulting matrix has $`P=2^{p}m'=\mathrm{polylog}\,d`$ binary columns.

Share one fixed list of $L$ binary matrices of shape $P$ by $\ell$ across every bin. For any rank-$`q`$ matrix on these $P$ columns, a uniform random final matrix loses rank with probability at most $2^{q-\ell}\le \varepsilon /4$. Over $L$ independent choices the chance that more than $\varepsilon L$ fail is $\exp (-\Omega (\varepsilon L))$. There are at most $`(K_{0}+1)2^{K_{0}P}`$ systems. A list with $`L=O((K_{0}P+\log K_{0}+1)/\varepsilon)`$ thus works for every system. Its entire description has polylogarithmic length. A bin stores only an independent random index, its hash multiplier and its $u$ small-field weights, together costing $O(\log d \log \log d)$ bits.

For a given $z$, form $S(z)$ by summing the matrix rows indexed by its hash value and the nonzero coordinate bits of its local field weight. This implements exactly the binary fold followed by multiplication by the chosen list matrix. Give each bin a uniform $`\ell`$-bit word $`\beta_{g}`$. At address $x$ the preliminary table returns the sum, over $j$, of the $`j`$-th bit of the original weight $u(x)$ times $`\langle S_{g}(y,j),\beta_{g}\rangle`$. Its syndrome therefore has coefficient matrix $`[C_{g}S_{g}]_{g}`$, where $`C_{g}`$ contains the original binary columns in that bin.

One pooled lookup returns the seeds and $`\beta`$-word for the addressed bin. It contains $(1+o(1))d$ bits. The entire shared matrix list and the remaining per-input calculations cost polylogarithmically many gates. Thus every preliminary table costs at most $`(1+o(1))d/\log_{2}d`$ gates.

<a id="supplement-05-section-9"></a>

#### 9. Cover every adaptive transcript

Maintain the selected basis of $d$ columns and visit the bins in order. At a bin $g$, temporarily set aside its $`q_{g}`$ original pivots. Quotient the syndrome space by the span of the other $`d-q_{g}`$ maintained columns. The original columns of $g \mathrm{span}$ that quotient. The quotient depends only on earlier bins’ random choices, so the independent local seed has the Section 8 guarantee.

If the compression spans the quotient, replace the $`q_{g}`$ pivots by that many compressed columns completing the maintained basis. Otherwise keep the original pivots in the basis and mark them. Conditional on the past, the expected number marked in this bin is at most $`3\varepsilon q_{g}`$. At the end all unmarked columns belong to the compressed matrix and are independent. The expected total marked is at most $3\varepsilon d$. With probability at least $1-3\sqrt{\varepsilon}$ the compressed rank is at least $d-d'$, for $d'=\lceil \sqrt{\varepsilon} d\rceil$.

Choose a second table independently using the larger-field construction of Section 7 at $`\mathrm{rank}\,d'`$. Conditional on the preliminary seeds, the quotient by their memory image is a fixed system of at most $d'$ rows. The second family spans it except with probability $4\xi$. Its gate cost is $`O(d'/\log_{2}d')=o(d/\log_{2}d)`$. XOR the two table outputs.

For each fixed rank-$`d`$ measurement matrix $A$, the combined memory spans every syndrome with probability at least $1-7\xi -3\sqrt{\varepsilon}$. Every realized table costs at most $`(1+o(1))d/\log_{2}d`$. On full rank, uniform memory gives every syndrome probability exactly $2^{-d}$.

Every feasible leaf of a deterministic adaptive parity-query tree is an affine flat. A leaf of $`\mathrm{rank}\,q\le d`$ inherits the same multiplicative lower bound for its probability relative to uniform, by extending the measurements to $`\mathrm{rank}\,d`$ and summing over refinements. Leaves are disjoint. Summing over all leaves that report “hard” and averaging the algorithm’s coins preserves this domination.

Take $`d=\lfloor c s \log_{2}s\rfloor`$ for any fixed $c\lt 1$, with $s=n^{2}$. Every generated table is easy, and a uniform table is hard with probability $1-o(1)$. An algorithm with worst-case two-sided error $e\lt 1/2$ must therefore satisfy $e\ge (1-7\xi -o(1))(1-e-o(1))$, impossible for a sufficiently small fixed $\xi$. The one-field-point upper bound in Section 5 proves equality to leading order.

The source archive gives the complete local matrix and bin-replacement argument, plus finite tests of the rank, the constructed table and the quotient distribution.

<a id="supplement-05-section-10"></a>

#### 10. Recover a cover through an unknown decoder

Let $H$ be a graph on $N$ vertices with maximum degree $\Delta$. A public evaluator $E$ maps any $`N`$-bit input to one of $M=\mathrm{poly} (N)$ addresses. A hidden decoder gives $F=D\circ E$ with $F(0)=0$ and $`F(e_{u}+e_{v})=1`$ on every edge. Suppose $F$ has $s$ binary gates. The essential support $S$ has at most $s+1$ vertices and covers every edge. Write $P$ for vertices with $`F(e_{v})=1`$ and $J$ for the ignored vertices. Every neighbor of a vertex in $J$ belongs to $P$.

For fixed $\Delta$ and $`\varepsilon \gt 0`$, a randomized polynomial-time algorithm using only $H$ and $E$ returns a verified cover of size at most $s+1+\varepsilon N$ with probability at least $2/3$. Deterministic enumeration of its samples takes quasipolynomial time.

On a small vertex set $B$ enumerate all candidate subsets A for which some address labelling gives zero on supports disjoint from A and one on supports meeting A exactly once. Opposite prescribed values must have different public addresses. This criterion is computable in $2^{O(\vert B\vert)}\mathrm{poly} (N)$ time. On $B$ contained in $P\cup J$, the actual $`P`$-trace is a candidate. The VC dimension is at most $`d=\lfloor \log_{2}M\rfloor`$. Indeed, if every subset of a vertex set is realized, each singleton’s decoder recovers that coordinate on the entire subcube. The public map must be injective there.

Connect candidates differing at one vertex. Every induced subgraph has average degree at most $2d$ by the one-inclusion edge bound. Orient edges by removing minimum-degree vertices, using deterministic tie breaks. For one withheld label, predict toward the head if two candidates match the given labels. For a fixed true trace at most $2d$ positions can produce a leave-one-out error. [Haussler, Littlestone and Warmuth](https://doi.org/10.1006/inco.1994.1097).

Sample $m=O((\Delta +1)(d+1)/\varepsilon)$ distinct vertices. Try all ternary labellings as positive, ignored or unconstrained. Under the correct guess the retained training points are a uniform subset of $P\cup J$ given their count. The expected number of errors on $P\cup J$ is at most $2d(N+1)/(m+1)$ by the hypergeometric identity in the archive. Add both endpoints of every edge missed by the predicted positives. An added ignored vertex has a missed neighbor in $P$. The size is at most $\vert S\vert$ plus the false positives in $J$ plus $\Delta$ times the false negatives in $P$. Markov’s bound and choosing the smallest verified cover finish the proof.

<a id="supplement-05-section-11"></a>

#### 11. Which encoders permit deterministic recovery?

For the monograph’s twice-subdivided cubic graphs, $N=4n$ for an $`n`$-vertex core. The preceding algorithm converts allowance cN into a genuine core independent set within $(4c+\varepsilon)n$ of optimum. Try all budgets and project the best repaired cover. The published cubic gap therefore imposes the one-bit lower coefficient $`\delta_{3}/8`$, about 0.129%, on all polynomial-range sketches if NP differs from RP. Deterministic quasipolynomial enumeration gives the same consequence if NP is outside QP. The coefficient is independent of the polynomial range exponent. [Cubic independent-set gap, Theorem 3.6](https://pure.port.ac.uk/ws/portalfiles/portal/1741272/siam_final.pdf).

##### 11.1 Additive encoders

Suppose the address is a subset sum in a known finite abelian group $G$ of polynomial size, with an arbitrary decoder. Let $\mu$ be the law of the sum of a random subset of ignored columns. Its support and its translate by a positive-singleton column are disjoint. Sample a character $\chi$ with probability proportional to $\vert \mu ̂(\chi)\vert^{2}$. Orthogonality then gives zero expected real part on each positive column. Such a column is detected by $`\mathrm{Re}\,\chi \le 1/2`$ with probability at least $1/3$.

For the ignored columns, the squared Fourier magnitude is the product of $`(1+\mathrm{Re}\,\chi)/2`$. The entropy bound on the normalized squared magnitudes, together with the trivial character of weight one, shows that at most $4 \ln \vert G\vert$ ignored columns are detected in expectation. With $t$ independent characters take the union of detections. Some choice yields a repaired cover of size at most $\vert S\vert +4t \ln \vert G\vert +\Delta (2/3)^{t}\vert P\vert$. Enumerate every character $`t`$-tuple for constant $t$. The resulting deterministic allowance can approach the one-bit allowance arbitrarily closely. Conversely the cover can be encoded by the OR of a constant number of parity color classes on these bounded-degree graphs.

##### 11.2 Monotone fitting functions

There is exact deterministic recovery when every input containing an edge is positive, as happens for monotone $F$. Store one independent set per observed address. Beginning with the empty set, try all independent one-vertex extensions and replace a representative only on a strict size improvement or at a new address. After at most $M(N+1)$ improvements no extension increases a stored size. For a representative having a zero address, adjoining an ignored vertex preserves its zero label and thus its independence. The largest zero-address representative must therefore have at least $\vert J\vert$ vertices. The algorithm returns the complement of the largest stored independent set without knowing any decoder bits.

The archive also gives exact recovery for union-preserving public encoders and for hidden functions of bounded Fourier dimension, using collision differences to recover their period quotient.
