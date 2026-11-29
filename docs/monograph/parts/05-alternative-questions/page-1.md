<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Graph encodings, equality of minima and SAT self-reduction, page 3](../04-graph-encodings/page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 3 · [Page 2 →](page-2.md)

<!-- navigation:end -->

<a id="questions"></a>

# Part 5. Alternative questions about hardness and exact synthesis

Here the observable is a set of labeled rows, a margin, a sparse change or a sharing pattern. The results include quantitative upper and lower bounds, exact examples and algorithms with an explicit runtime in the length of the printed truth table.

- [Four questions about what circuit minimization can tell us](#questions-alternativequestions)
- [Exponentially many rows can be necessary at a quadratic gate cutoff](#questions-graphfingerprints)
- [A worst-case law for the number of rows at a quadratic gate budget](#questions-marginlaw)
- [How many rows can be necessary to prove a circuit lower bound?](#questions-exactrowevidence)
- [Exact circuit size after changing one parity value](#questions-parityevidence)
- [How much can an almost invisible change cost?](#questions-sparseedits)
- [What certifies a circuit lower bound?](#questions-hardnessevidence)
- [When can one generate large essential NO tables for the original reduction?](page-2.md#questions-originalreductiongenerators)
- [Hard lengths and uncertain advice in the one-query record reduction](page-2.md#questions-lengthwindows)
- [Total MCSP a bounded number of gates above the essential-input bound](page-2.md#questions-boundedexcess)
- [Exact synthesis with a bounded number of live signals](page-2.md#questions-liveregisters)
- [Linear-size quadratic tables with large interfaces](page-3.md#questions-quadraticinterfaces)
- [Reconstructing a small sharing pattern from observed slices](page-3.md#questions-smallexcess)
- [Sharing in a scalar circuit whose support has no cube edges](page-3.md#questions-codesupportrigidity)
- [Charging shared wires by the minimum distance of a code](page-3.md#questions-socketdistance)
- [From quadratic truth tables to a graph deletion bound](page-3.md#questions-quadratic-circuit-lower-bounds)

<a id="questions-alternativequestions"></a>

### 5.1  Four questions about what circuit minimization can tell us

**Recommendation.** Study how many entries of a particular total truth table force a circuit lower bound. At a quadratic gate cutoff, the worst case already needs exponentially many rows, even for an exactly balanced table whose optimum exceeds the cutoff by a fixed factor. Typical tables need only order $q^2\log q$ rows. The next tractable target is the dependence on the allowed gate margin, including the optimal constants in the exponent. Uniformly writing the hard example would be a more ambitious outcome. Ordinary MCSP here uses one Boolean output, the full two-input basis, free constants and output polarity, and input length $N=2^q$.

| Rank | Exact question | Consequence |
|---|---|---|
| 1. Local evidence | At $s=q^2$, does every $T$ with $`C(T)\gt s`$ have a set of at most $q^{O(1)}$ labelled rows that no size-$`s`$ circuit fits? | **No.** Count a hard graph predicate $`G(y,z)=[z=p(y)]`$. For each linear fingerprint $H$, checking $Hz=Hp(y)$ is cheap, always accepts graph points, and accepts each off-graph point with probability $2^{-\Omega(q)}$. Some cheap circuit therefore agrees on any smaller sample. Adding a fresh bit by XOR gives a balanced example. The result concerns row observations even with auxiliary certificates. It leaves polynomial-time verification with global access, and Levin's question, open. [Full proof](#questions-graphfingerprints) |
| 2. Recover an optimum | Can a deterministic polynomial-time algorithm with an ordinary MCSP decision oracle print a minimum ordinary circuit for every table? | A positive answer makes the size oracle constructive. A negative answer **rules out deterministic Karp NP-hardness**. Such hardness would allow the oracle to decide the NP question of extending any prefix of an encoded optimal circuit, recovering the gates bit by bit. An exact search reduction is known for De Morgan formulas. [Ilango, FOCS 2021](https://ieee-focs.org/FOCS-2021-Papers/pdfs/FOCS2021-5stbVHiOp5jRHWlSl41FkR/205500a437/205500a437.pdf) |
| 3. Certify random-looking tables | Is there a deterministic polynomial-in-$`N`$ predicate that rejects every $`q^2`$-gate table and accepts at least $1/3$ of uniformly random tables for all sufficiently large $q$? | A positive answer gives a sound, dense method for proving these lower bounds. It distinguishes uniform tables from any ensemble supported on $`q^2`$-gate functions, at the $2^{O(q)}$ time scale. A negative answer puts ordinary MCSP outside P, since exact MCSP would supply such a predicate. Accuracy only on uniform tables is vacuous here: always reporting “large” succeeds on $1-o(1)$ of them. Natural proofs and their connection to learning distinguish constructivity, density, and learning model. [Razborov and Rudich](https://www.cs.toronto.edu/tss/files/papers/1-s2.0-S002200009791494X-main.pdf) · [Carmosino et al., Theorem 5.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol050-ccc2016/LIPIcs.CCC.2016.10/LIPIcs.CCC.2016.10.pdf) |
| 4. Verify every lower bound | Is ordinary MCSP in coNP, so that every NO answer has a polynomial-length proof under one deterministic polynomial-time verifier? | If yes, deterministic NP-hardness would imply NP=coNP. If no, MCSP itself separates NP from coNP. This makes the universal question the hardest starting point. Lower bounds for specified proof systems already provide an intermediate line of inquiry. [Austrin and Risse on sum-of-squares proofs](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2023.31) |


<a id="questions-alternativequestions--what-the-row-evidence-already-proves"></a>

#### What the row evidence already proves

Let $`b_s(T)`$ be the fewest rows needed to rule out every circuit of size at most $s$. These sets are called *anti-checkers*. Published results include constructions under circuit-complexity assumptions for a **gap** between the true size and the cutoff. The first question above asks for existence at the **exact** cutoff for each individual hard table. [Oliveira, Pich and Santhanam, §4](https://theoryofcomputing.org/articles/v017a011/v017a011.pdf)

Suppose $q=o(s)$, $s\to\infty$, and $`s\log_2 s=o(N)`$. Fix $`\varepsilon\gt 0`$.

* **Every input.** Every labelling of any set of at most $`(1-\varepsilon)s\log_2 s`$ rows has a size-$`s`$ completion, for sufficiently large $q$. Chashkin's partial-Boolean-function synthesis theorem, specialized to unit-cost binary gates, bounds every $`D`$-row instance by $`(1+o(1))D/\log_2 D+O(q)`$. Apply it at $`D=\lfloor(1-\varepsilon)s\log_2 s\rfloor`$ and extend smaller samples to that size first. The theorem's sharper bound uses the number of labels of each polarity. [Chashkin, 2024](https://library.keldysh.ru/mvk.asp?id=2024-152&lg=e)
* **Most inputs on each fixed row set.** For any fixed set of $`D=\lceil(1+\varepsilon)s\log_2 s\rceil`$ rows, fair independent labels already rule out every size-$`s`$ circuit except with probability $2^{-\Omega(\varepsilon s\log s)}$. A depth-first description of a trimmed $`g`$-gate circuit has an ordered tree with $g$ gate labels and $g+1$ primary or back-reference leaves. Its logarithmic count through $s$ is at most $`(s+1)\log_2(q+s+2)+O(s)=(1+o(1))s\log_2 s`$. Each description fits just one pattern on those $D$ rows. A union bound proves the claim.
* **Every far input.** If each size-$`s`$ circuit disagrees with $T$ on at least a $\delta$ fraction, sampling $k$ uniform rows independently misses some circuit with probability at most $M(1-\delta)^k$, where $M$ counts the cheap circuits. Thus $`b_s(T)=O(s\log s/\delta)`$ in this regime. A table only one row away from a small circuit need not satisfy a useful distance promise.

These give the typical scale $`(1+o(1))s\log_2 s`$ and the same lower bound for every hard table. Computationally certifying that a proposed list defeats all cheap circuits is a separate problem.


<a id="questions-alternativequestions--a-growing-additive-margin-can-still-require-many-rows"></a>

#### A growing additive margin can still require many rows

The distinction between typical and worst inputs has an explicit counterexample at linear cutoffs. Let $`E_q`$ accept $0^q$ and $1^q$. Its exact unrestricted size is $2q-3$ for $q\ge2$. [Schnorr, 1976](https://doi.org/10.1016/0304-3975(76)90073-6)

Write $q=kb$ with $k,b\ge2$. Partition the coordinates uniformly into $k$ blocks each of size $b$. The AND of the block equality tests costs $k(2b-3)+(k-1)=2q-2k-1$ gates. It accepts the two positive rows and every word constant on each block. A fixed negative row of weight $bt$, $1\le t\lt k$, is constant on these blocks with probability

```math
\frac{\binom{k}{t}}{\binom{kb}{bt}}
 \ \le\ \binom{k}{t}^{1-b}\ \le\ k^{1-b}.
```

For the first inequality, group the $kb$ positions into $b$ sets of $k$. Choosing $t$ elements of each produces distinct $`bt`$-subsets. Negative rows of other weights have probability zero. On a list with fewer than $k^{b-1}$ negative rows, the union bound leaves a partition whose circuit fits them all. Hence $`b_{2q-2k-1}(E_q)\ge k^{b-1}`$. This is superpolynomial in $q$ whenever $b=q/k\to\infty$, even with the growing additive margin $2(k-1)$. To see this, divide $(b-1)\log k$ by $\log q=\log k+\log b$. The quotient grows without bound whether $\log k\ge\log b$ or $\log k\lt \log b$.

This gives an explicit witness at linear cutoffs and many growing additive margins. At $s=q^2$ the equality table is a YES input. The graph fingerprint construction supplies superlinear-size targets by counting. A uniform polynomial-in-$`N`$ writer for the latter would yield an E-language with superlinear ordinary circuit complexity.


<a id="questions-alternativequestions--exact-starting-cases"></a>

#### Exact starting cases

At zero gates, every hard table has $`b_0(T)=3`$. Two labelled points always fit a constant or a signed coordinate. If every coordinatewise mixture of two points of either color had that same color, both nonempty color classes would be subcubes. Two complementary proper subcubes must be opposite coordinate half-cubes, giving a signed coordinate. Failure provides three witness rows.

At one gate, every hard table has $`b_1(T)=4`$. Three distinct addresses can be separated by two coordinates, which lets one binary gate fit any labels. Every function depending on at least three inputs has a three-dimensional face depending on all three. If its real multilinear degree is at least three, fix the other bits where a third mixed derivative is nonzero. At degree at most two the interaction graph on essential variables is connected: a Boolean-valued function cannot be the sum of two nonconstant real functions on disjoint blocks, since the sum would take at least three values. Two adjacent quadratic terms therefore survive on a suitable three-variable face. On three bits the complete census finds a four-row witness for each of the 218 functions depending on all three. Since a one-gate function omits a coordinate, the witness includes a sensitive edge in each direction.

At two gates the **worst** minimum is seven for every $q\ge3$. On three variables, 80 NO tables need six rows and 24 need seven. A table depending on at least four inputs has the four-row witness just described. Adding two endpoints of a sensitive edge in a fourth direction forces four essential inputs, beyond any two-gate circuit. Adding dummy variables preserves the minimum witness size by projecting witnesses down and embedding witnesses in a fixed face. The accompanying checker enumerates the circuits and all candidate samples. At budget two the tables with bit patterns hexadecimal 18 and 16 are both one entry away from a cheap circuit, but need six and seven rows respectively.

<a id="questions-graphfingerprints"></a>

### 5.2  Exponentially many rows can be necessary at a quadratic gate cutoff

**Theorem.** For all sufficiently large $q$ and $1\le A\le q$, there is a total scalar truth table $`G_q`$ on $q$ inputs with ordinary full-binary-basis circuit size $`C(G_q)\gt Aq^2`$ such that any labelled subset ruling out all $`q^2`$-gate circuits contains at least $`2^{\lfloor c_0q/A\rfloor}`$ negative rows, for an absolute $`c_0\gt 0`$. The whole table has $2^q$ rows. For any fixed $A$, this is exponential in $q$. An exactly balanced version has the same lower bound on total witness size. The hard tables are obtained by counting.

**Hard graph.** All logarithms are base two. Let $r=\lceil\log(32Aq\log q)\rceil$, $m=q-r$, and $L=2^r$. Split an input into an address $`y\in\{0,1\}^r`$ and a word $`z\in\mathbb F_2^m`$. For any table $`p:\{0,1\}^r\to\mathbb F_2^m`$, put

```math
G_p(y,z)=[z=p(y)].
```

There are $2^{mL}$ distinct graph predicates. The logarithmic count of circuits with at most $g=\lfloor Aq^2\rfloor$ binary gates is at most

```math
g\bigl(4+2\log(q+g)\bigr)+O(\log(q+g)+\log(g+1)).
```

This counts gate types, pairs of earlier wires, the output and the possible sizes. It is at most $(6+o(1))Aq^2\log q$, uniformly since $A\le q$. Since $r\le 2\log q+\log\log q+O(1)$, $m\ge q/2$ for large $q$, and $mL\ge16Aq^2\log q$. Fix a $p$ whose graph exceeds the gate cutoff $Aq^2$.

**Cheap fingerprints.** Every $`r`$-input Boolean function has a circuit using at most $`c\,2^r/r`$ gates for an absolute constant $c$. One elementary construction sets $t=\lfloor\log r\rfloor-1$, so $r/4\lt 2^t\le r/2$. Precompute all Boolean functions of the last $t$ bits, each with a multiplexer tree of $O(2^t)$ gates. All together these take $O(r2^{r/2})$ gates. A second multiplexer tree on the other $r-t$ bits chooses among the precomputed functions using $O(2^{r-t})=O(2^r/r)$ gates. Both contributions fit the bound for large $r$.

For every binary matrix $H$ with $\ell$ rows and $m$ columns consider the ordinary total function

```math
T_H(y,z)=[Hz=Hp(y)].
```

Each coordinate of $Hz$ costs at most $m-1$ XORs. Each coordinate of $Hp(y)$ is a scalar function of only the $r$ address bits and hence costs at most $cL/r$ gates. Comparing the corresponding bits and ANDing the answers gives size at most $\ell(m+cL/r+1)$. Here $L/r\le64Aq$. Choose $`\ell=\lfloor c_0q/A\rfloor`$ for a sufficiently small absolute $`c_0\gt 0`$. Then every $`T_H`$ fits within $q^2-1$ gates. For $\ell=0$, use the constant-one table.

Every positive row of $`G_p`$ is accepted by every $`T_H`$. At a negative row the nonzero error word $z+p(y)$ has a fair dot product with a uniformly random row of $H$. Choosing the rows of $H$ independently gives false acceptance probability $2^{-\ell}$. For any proposed sample with fewer than $2^\ell$ negative rows, the expected number of its false acceptances is less than one. Some $H$ has none, and its circuit fits every labelled row in the sample. This proves the lower bound, even when the certifier chooses rows adaptively and has unrestricted auxiliary data. For the latter statement fix an accepting computation of a deterministic verifier that only accesses the table through queried entries and is sound for every proof on every table. A cheap completion recreates its entire transcript.

For this fingerprint family the minimum number of distinct error words needed to hit all the kernels is exactly $2^{\ell+1}-1$ when $m\ge\ell+1$. Taking all nonzero words of any $`(\ell+1)`$-dimensional subspace suffices by the dimension formula. Conversely let $S$ have fewer nonzero words. In dimension $\ell+1$ there is a nonzero word outside $S$, whose span avoids $S$. In greater dimension choose $`v\notin S\cup\{0\}`$ and quotient by its span. The image of $S$ excludes zero and is no larger than $S$. Induction on the ambient dimension supplies a disjoint subspace of codimension $\ell$ in the quotient. Its preimage is a kernel of the desired codimension disjoint from $S$. This exact geometric value only counts the named linear fingerprints; ruling out all cheap circuits can require further rows.

**Balanced tables.** Reserve one of the $q$ inputs for a bit $b$, so $m=q-r-1$. The same count yields a hard graph in the remaining inputs, as $m\ge q/2$ still holds. Define $`F(b,y,z)=b\oplus G_p(y,z)`$. Its truth table is exactly balanced, and fixing $b=0$ proves $`C(F)\gt Aq^2`$. Each cheap competitor is $`b\oplus T_H(y,z)`$, which has at most $q^2$ gates. A sample with fewer than $2^\ell$ total rows has fewer than that number of distinct underlying negative graph rows, and some competitor fits it. Although balanced, $F$ differs from the literal $b$ on only a $2^{-m}$ fraction of rows.

**Other polynomial cutoffs.** Fix $a\ge2$, $A\ge1$, and use $s=\lfloor q^a\rfloor$. Set $L=2^r$ to the next power of two at least $16(a+1)Aq^{a-1}\log q$, with $m=q-r$ or $q-r-1$. The graph count beats all size-$`\lfloor As\rfloor`$ circuits, whose logarithmic count is $(2aA+o(1))q^a\log q$. Each scalar lookup costs $`O_{a,A}(q^{a-1})`$, which also covers the $O(q)$ parity gates. Choosing $`\ell=c_{a,A}q`$ rounded down gives $`2^{\Omega_{a,A}(q)}`$ required rows at this cutoff.

**Prior results and the remaining question.** Chashkin's 2001 restriction theorem already gives a polynomial-sized domain retaining an $\Omega(\log q/q)$ fraction of the complexity of a function of at least quadratic and at most polynomial circuit size. A matching theorem there concerns functions of suitable sparse weights. The lower bound above also has a derivation using Chashkin's 2024 arbitrary-weight partial synthesis bound: a graph with $L=O(Aq\log q)$ ones induces at most $L$ ones on any $D$ rows. When $D\le2^{cq/A}$ and $q/A\to\infty$, the logarithm of its binomial label count is at most $L\log(D+1)=O(cq^2\log q)$. Dividing by the logarithm of this quantity and adding the published $O(q)$ term gives size at most $q^2$ for small enough $c$. The fingerprint proof directly supplies a single distribution of small circuits whose error is tiny at each row. [Chashkin, 2001, Theorems 4 and 6](https://www.sciencedirect.com/science/article/pii/S0166218X00003619) · [Chashkin, 2024](https://library.keldysh.ru/mvk.asp?id=2024-152&lg=e)

These examples settle the information question even under fixed multiplicative separation in gate count. For a table at constant Hamming distance from every cheap circuit, sampling gives a certificate with $O(q^2\log q)$ rows. Constructing the hard graph *deterministically* in time polynomial in $2^q$ would give an explicit language in E with a superlinear unrestricted gate lower bound. The existential examples alone have no implication for NP-hardness or coNP membership.

<a id="questions-marginlaw"></a>

### 5.3  A worst-case law for the number of rows at a quadratic gate budget

Use $q$ input bits, $s=q^2$, and unrestricted binary Boolean gates with a signed output. For $1\le A\le q$ let $D(q,A)$ be the maximum, over total tables with $`C(T)\gt A s`$, of the minimum number of labeled rows that exclude every circuit of size at most $s$. A sample excludes the circuits when each candidate errs on at least one of its rows. All logarithms in the conclusion are base two.

**Theorem.** Uniformly in $1\le A\le q$, as $q$ grows,

```math
\log_2 D(q,A)=\Theta\big(\log_2 q+q/A\big).
```

The constants are absolute. In particular, a fixed size ratio can require exponentially many rows. A gap factor of order $q/\log q$ suffices for polynomially many rows on every table. Any factor $o(q/\log q)$ leaves instances requiring superpolynomially many. This is an existence theorem for row sets. Finding them and checking their validity are computational questions beyond the counting statement.

This quantitative formulation has substantial precedents. Chashkin's Theorem 4 on restriction domains already gives the polynomial-support upper direction at this scale. His 2024 theorem on partial synthesis supplies another derivation of the lower scale: an unbalanced graph predicate $`[z=p(y)]`$ has weight $w=O(Aq\log q)$. On a domain of $d\le 2^{c q/A}$ rows the log of the number of possible sets of positive rows of a fixed observed weight $v\le w$ is at most $`w\log_2(d+1)`$. When $q/A$ grows and $c$ is small, the resulting synthesis bound is at most $q^2$. One may extend smaller domains to the theorem’s minimum domain size or fit them directly. The argument below instead constructs a distribution of ordinary circuits fitting short row sets and includes an exactly balanced target. We make no claim of priority for the asymptotic crossover. [Chashkin, 2001](https://doi.org/10.1016/S0166-218X%2800%2900361-9) · [Chashkin, 2024](https://library.keldysh.ru/mvk.asp?id=2024-152&lg=e)


<a id="questions-marginlaw--lower-bound-by-compressed-equality-tests"></a>

#### Lower bound by compressed equality tests

The lower-bound tables can be balanced. Write their inputs as $(y,z,b)$ with $r,m,1$ bits, respectively. Choose $r$ minimal such that $`2^r\ge K A q\log_2 q`$, for a sufficiently large absolute $K$. Then $m=q-r-1\ge q/2$ eventually and $r=\Theta(\log q)$ uniformly in the given range of $A$. For each map $`p:\{0,1\}^r\to\{0,1\}^m`$ form the table

```math
F_p(y,z,b)=b\oplus [z=p(y)].
```

The $2^{m2^r}$ maps give distinct tables of this form. Each table is balanced by its $b$ coordinate. Ordinary descriptions for all gate lists of size at most $Aq^2$ number at most $`2^{cAq^2\log_2 q}`$ for an absolute $c$; this follows by storing two wire indices and one of sixteen truth tables per gate. Taking $`K\gt 4c`$ makes the overwhelming majority of these targets have $`C(F_p)\gt Aq^2`$. Fix any one of them. The proof requires no uniform algorithm for selecting a hard map. Uniform random maps succeed with failure probability at most $2^{-\Omega(Aq^2\log q)}$.

For a binary $`\ell`$-by-$`m`$ matrix $H$ consider the ordinary circuit computing

```math
b\oplus[Hz=Hp(y)].
```

One row uses at most $m$ gates to implement parity on an arbitrary subset of $z$. The corresponding bit of $Hp(y)$ is an arbitrary single Boolean function on $r$ bits, so it costs at most $L2^r/r$ gates for an absolute $L$ at large $r$. An elementary way to obtain this synthesis bound is to split $r$ bits into $u$ low and $r-u$ high bits, with $2^u$ between $r/4$ and $r/2$. Build every function of the $u$ bits by taking all disjunctions of their $2^u$ minterms, at joint cost $O(2^{2^u}+2^u)$. Also build all high-part minterms at joint cost $O(2^{r-u})$. For each high assignment gate its minterm with the needed low function, then OR their outputs. The cost is $O(2^{r/2}+2^r/r)=O(2^r/r)$. All auxiliary bit complements are absorbed by binary gates or signed wires.

Thus a fingerprint row including its comparison costs $O(Aq)$, with an absolute constant. At $`\ell=\lfloor c_0 q/A\rfloor`$ and small enough absolute $`c_0\gt 0`$, the entire circuit costs at most $s$, including conjunction of the comparisons and XOR with $b$. When $\ell=0$ a constant test on the fingerprint suffices for the coarse lower bound.

For uniform independent rows of $H$, a pair $z=p(y)$ always compares equal. A fixed unequal pair collides with probability exactly $2^{-\ell}$, since $H$ is evaluated on a nonzero difference vector. A proposed set of fewer than $2^\ell$ labeled rows is fitted throughout by some fingerprint circuit, by a union bound. This applies to each proposed row set, which may even be chosen with full knowledge of $p$. It gives $`D(q,A)\ge 2^{\lfloor c_0 q/A\rfloor}`$. Independently, any labeled list of at most $q$ rows can be fitted by an OR of point indicators for its positive rows, with at most $q^2$ gates. Thus $`D(q,A)\gt q`$. Together these imply the stated logarithmic lower bound, including $A$ close to $q$.


<a id="questions-marginlaw--upper-bound-by-majority"></a>

#### Upper bound by majority

Let $M$ be the number of circuits at size at most $s$, so $\ln M=O(q^2\log q)$. Suppose every set of $t$ target rows can be fitted by one such circuit. For every probability distribution on rows there must be a size-$`s`$ circuit of error at most $`p_0=(\ln M+1)/t`$. Otherwise $t$ independent draws from that distribution would exclude all circuits with positive probability by a union bound. The argument also covers repeated draws by passing to their distinct rows. If $t$ exceeds the table length, simply take the whole table for the desired upper bound.

Finite minimax gives a distribution on size-$`s`$ circuits with error at most $`p_0`$ at every single row. Choose an odd $d=2k+1$ and independently draw $d$ circuits, then take their majority. For $`0\le p_0\le1`$ the chance of an error on a fixed row is at most $`2^d p_0^{k+1}`$. Taking

```math
t=\left\lceil 2(\ln M+1)\,2^{(q+d)/(k+1)}\right\rceil
```

makes the expected number of errors on the whole table less than one. Some majority computes $T$ exactly. An insertion sorting network with AND/OR comparators computes the majority bit using at most $d^2$ additional gates. For $A\ge16$ choose an odd $d$ in $`[A/8,A/2]`$, so $d=\Theta(A)$ and $ds+d^2\le As$ for $A\le q$ at all sufficiently large $q$. This contradicts $`C(T)\gt As`$. Therefore a witness of at most $`O(q^2\log q)\,2^{O(q/A)}`$ rows exists. For $1\le A\lt 16$, the full table gives the same form of upper bound after increasing the absolute exponent. Taking logarithms proves the theorem. [Lipton and Young, *Simple Strategies for Large Zero-Sum Games*](https://arxiv.org/abs/cs/0205035)

The exponentially hard examples at fixed $A$ agree with the cheap projection $b$ except on a $2^{-m}$ fraction of inputs. In contrast, if a table differs from every size-$`s`$ circuit on at least an $\eta$ fraction, $O((\log M+1)/\eta)$ uniform random rows suffice with constant success probability. A gap in minimum gate counts and a gap in prediction error have quantitatively different effects.


<a id="questions-marginlaw--what-would-make-the-result-constructive"></a>

#### What would make the result constructive?

The probabilistic construction can sample and print a table in polynomial time in its length, with high success probability. Producing one provably hard table deterministically in that time at every sufficiently large $q$ would give a language in $\mathrm E=\mathrm{DTIME}(2^{O(q)})$ requiring more than $Aq^2$ gates at those lengths: run the generator and read the addressed bit. This implication also holds for a hard table outside the fingerprint construction. The existence and margin law above make no such explicit circuit lower-bound claim.

There is a deterministic construction in the larger time $2^{O(Aq^2\log q)}$ for an integer, computable $A$ in the stated range (including every fixed integer $A$). Enumerate the maps $p$ and the gate lists at the upper threshold. For each candidate map reject it if some list agrees with $`F_p`$ on all $2^q$ rows. There are at most $2^{O(Aq^2\log q)}$ maps and at most that many lists, so even the product, including evaluating all rows, stays within the same exponential order. The counting proof guarantees termination. This supplies a uniform baseline for the explicitness question.

<a id="questions-exactrowevidence"></a>

### 5.4  How many rows can be necessary to prove a circuit lower bound?

Let $C(T)$ be the minimum number of ordinary two-input Boolean gates for a complete single-output truth table, with free constants and signed wires. When $`C(T)\gt s`$, write $`b_s(T)`$ for the minimum size of a set of labeled rows on which every circuit of at most $s$ gates fails somewhere. Such a row set is often called an anti-checker. It represents logical evidence even if testing that no circuit fits it is expensive.

**Theorem.** The worst possible $`b_s(T)`$ over all arities and all $T$ with $`C(T)\gt s`$ is $2^{\Theta(s)}$ as $s$ grows. Indeed, a function with two positive rows and exact cost $2q-3$ requires at least $2^{q-1}+1$ rows at either of the cutoffs $2q-5,2q-4$, for $q\ge4$. The upper cutoff is just one gate below the optimum. This conclusion concerns proofs consisting of rows alone.


<a id="questions-exactrowevidence--two-positive-rows"></a>

#### Two positive rows

Let $`E_q`$ be 1 on $0^q$ and $1^q$ and 0 elsewhere. Schnorr proved $`C(E_q)=2q-3`$. The upper bound tests equality to the first bit at the other $q-1$ coordinates and takes the AND of the tests. The exact lower bound is a theorem for arbitrary binary gates. [Schnorr, *The combinational complexity of equivalence*](https://www.sciencedirect.com/science/article/pii/0304397576900736)

For each nonempty proper bipartition $S\mid\bar S$ of the coordinates, consider the circuit that accepts exactly when all bits in $S$ agree and all bits in $\bar S$ agree. For block sizes $u,v\ge2$ the cost is at most $(2u-3)+(2v-3)+1=2q-5$. For a singleton block, ignore it and compute equality on the remaining $q-1$ bits, again at cost $2q-5$.

This circuit accepts both positive rows of $`E_q`$. Its only errors are the characteristic vectors of $S$ and of its complement. Every complementary pair of nonconstant rows comes from just one unordered bipartition. There are $2^{q-1}-1$ such pairs. A successful row set must hit every pair. It must also contain both positive rows, since the single-minterm circuit for either one costs $q-1\le2q-5$ and misses only the other. These are disjoint requirements, giving $`b_s(E_q)\ge2^{q-1}+1`$ at both cutoffs. At $q=4$ the lower bound 9 is exact at the cutoff 3 by the finite census below.

For example, $`E_{20}`$ needs 37 gates. Any selection of rows ruling out every 36-gate circuit must have at least 524,289 of the 1,048,576 rows. A reader given the definition of the family can instead invoke Schnorr's structural result after establishing which table is in hand.


<a id="questions-exactrowevidence--upper-bound-at-every-arity"></a>

#### Upper bound at every arity

Define $`B(s)=\sup_{q,T:C(T)\gt s}b_s(T)`$. Every circuit with $s$ binary gates and one output depends on at most $s+1$ coordinates, by counting edges in its connected output cone. If $T$ has at least $s+2$ essential coordinates, choose for each one a pair of inputs differing only there with different labels. The union of the pairs uses at most $2(s+2)$ labeled rows and forces all $s+2$ dependencies in any completion.

If $T$ has at most $s+1$ essential coordinates, fix each other coordinate to zero and take the whole resulting face, of size at most $2^{s+1}$. A cheap fit on the face, with those input wires fixed, would compute the whole effective function. Thus $B(s)\le\max(2s+4,2^{s+1})$. Each sufficiently large integer $s$ is of the form $2q-4$ or $2q-5$, so the preceding example gives $B(s)\ge2^{s/2+1}+1$ for all sufficiently large $s$ (with slack in its constant). This proves the stated exponential order.

There is also an exact finite reduction for determining $B(s)$ at any fixed $s$. If $T$ has at least $s+2$ essential variables, Salomaa's cofactor theorem gives a face with exactly $s+2$ essential variables. That restriction is already hard at $s$, and any evidence inside it also works in the original table. With fewer essential variables simply retain the effective table. Conversely adjoining dummy variables preserves the minimum row count: lift a row set onto a fixed face for one inequality, and project any claimed row set back onto the essential coordinates for the other. Thus $B(s)$ equals the maximum over all hard tables on exactly $s+2$ inputs. [Salomaa, Theorem 1](https://www.acadsci.fi/mathematica/1964/no339pp01-11.pdf)


<a id="questions-exactrowevidence--exact-first-values"></a>

#### Exact first values

The first four worst-case counts $B(0),B(1),B(2),B(3)$ are $3,4,7,9$. The proofs for the first three are in the companion AlternativeQuestions note. For the last case, the complete four-variable census at a three-gate cutoff gives 3,000 easy functions. Among the 62,536 others, 61,848 have minimum evidence size 7, 672 have size 8 and 16 have size 9. A table attaining 9 has positive rows 0111 and 1000; these are antipodes.

To see why four variables suffice for the upper bound 9, first fix dummy coordinates if the target has at most four essential inputs. Otherwise Salomaa gives a three-dimensional face essential in all three directions. The complete three-variable census at a one-gate cutoff supplies four labeled rows in that face which no one-gate circuit fits. Those rows force dependence on all three directions: if the rows can be projected along any one of them without contradictory labels, a single binary gate on the other two fits. Add a pair of opposite-labeled rows for each of two further essential coordinates. The resulting at most eight rows force dependence on five coordinates, beyond every three-gate circuit. This proves the claim for arbitrary arity.

The four-variable checker enumerates all truth tables of circuits through three gates. It tests all row subsets in order of cardinality, retaining the first subset on which each hard table's labeling differs from every easy table. It uses all 222 function classes under permutations and input/output complements, with their exact multiplicities. Invariance under these transformations preserves row counts. The two-variable-threshold result at four input bits independently matches the three-variable extension argument. Neither finite enumeration is needed for the asymptotic lower bound.


<a id="questions-exactrowevidence--trading-extra-gates-for-fewer-rows"></a>

#### Trading extra gates for fewer rows

If $M$ is the number of circuits at the small cutoff $s$, and no $t$ labeled rows exclude them, then for every distribution on inputs some size-$`s`$ circuit has error at most $p=(\ln M+1)/t$ against $T$. Otherwise a union bound on $t$ independent samples gives positive probability that the sample excludes all $M$ circuits. The finite minimax theorem now gives a distribution on size-$`s`$ circuits with error at most $p$ at *each* input.

Fix odd $r=2k+1$. Independently draw $r$ circuits from this law and output their majority. At any fixed row the chance of a wrong answer is at most $2^r p^{k+1}$ for $0\le p\le1$. If $2^q 2^r p^{k+1}\lt 1$, some choice computes the whole $T$ exactly. Its size is at most $`rs+m_r`$, where $`m_r`$ is the fixed ordinary gate cost of majority on $r$ bits. Consequently, whenever $`C(T)\gt rs+m_r`$, there exists row evidence against size $s$ using

    O_r((ln M+1) 2^(q/(k+1)))

rows, or the whole table if that is shorter. At $r=O(q)$ the usual majority amplification from constant error gives polynomially many rows when $s$ is polynomial in $q$, with a multiplicative loss of order $q$ in the size bound. The fixed-$`r`$ bound leaves a gap between exponential exact evidence and the polynomial evidence available under a uniform disagreement promise or a large size ratio. The minimax approach to small-support strategies and circuit hardness goes back to [Lipton and Young](https://arxiv.org/abs/cs/0205035).

<a id="questions-parityevidence"></a>

### 5.5  Exact circuit size after changing one parity value

Let $N=2^q$. With every binary Boolean gate available at unit cost, parity on $q\ge 3$ inputs has minimum circuit size $q-1$. Changing its value at **any one** of the $N$ addresses makes the minimum size exactly $2q-2$. Both functions depend essentially on all $q$ inputs. A randomized algorithm given truth-table bit probes that distinguishes these two sizes with error at most $1/3$ on every input needs at least $N/2$ probes in the worst case. This bound is exact on this promise.


<a id="questions-parityevidence--gate-model-and-exact-size"></a>

#### Gate model and exact size

Use one-output acyclic circuits with free fan-out, constants, projections and wire complementation. Each counted gate computes an arbitrary Boolean function of two inputs. Denote the minimum gate count by $C$. A minimal circuit can be taken to contain only gates essential in both predecessors, with distinct predecessor wires up to sign, and with a path from every gate to the output. Unary maps after a restriction are wires, complemented wires or constants. Input and output signs can also be absorbed into the adjacent binary truth tables. The counts for the fully essential functions below therefore also apply to ordinary full-binary-basis circuits without complemented wires. The formulas for zero-gate functions use the stated free-wire convention.

Let $`P_q(x)=x_1\oplus\cdots\oplus x_q`$, $`Z_q(x)=[x=0^q]`$, and $`G_q=P_q\oplus Z_q`$. A connected one-output cone with $s$ binary gates and $r$ essential inputs has at most $2s$ incoming gate edges and needs at least $s+r-1$ edges to connect those vertices. Thus $s\ge r-1$. An XOR chain attains $`C(P_q)=q-1`$.

**Upper bound.** Write an input as $(u,z)$, with $u$ of length $q-1$. Then

```math
G_q(u,z)=P_{q-1}(u)\oplus(z\lor Z_{q-1}(u)).
```

For $u\ne 0$ the expression is parity. For $u=0$ it is 1 for either value of $z$. The parity chain and zero test cost $q-2$ gates each, and the final two gates give $`C(G_q)\le 2q-2`$.

**Two-gate restriction.** Fix any pair of primaries $i,j$, let $r$ be the other $q-2$ variables, and put $`R=P_{q-2}(r)`$. Setting the pair to $00,01,10,11$ gives, in order,

```math
R\oplus [r=0],\qquad \neg R,\qquad \neg R,\qquad R.
```

These are three distinct functions for $q\ge3$. The first differs from $R$ at zero and agrees with $R$ at any nonzero continuation. In a normalized circuit choose a first gate. Its two distinct primary inputs cannot both feed only that gate, since all four settings of the pair could then produce at most two residual functions at the output. Hence a primary $`x_i`$ feeds at least two distinct gates. Under either assignment of $`x_i`$, both gates become unary or constant and can be eliminated in topological order. In particular, the zero assignment leaves $`G_{q-1}`$, so

```math
C(G_q)\ge C(G_{q-1})+2.
```

**Three inputs.** Suppose a circuit for $`G_3`$ has at most three gates. Select the repeated primary $`x_i`$ just proved to exist. Its two cofactors, on the other two variables, are NAND at $`x_i=0`$ and XNOR at $`x_i=1`$. Both depend on both remaining variables, so after either restriction there must be a binary gate. It must be the same original gate in both cases, the only one that could be nonincident to $`x_i`$. All eliminated gates pass literals or constants. For a cofactor to remain essential in two variables, this surviving gate must receive the two different variables, possibly permuted and complemented, and its output can also be complemented. These changes preserve the smaller of the numbers of zeros and ones in a two-variable truth table. For NAND that number is 1, while for XNOR it is 2. This contradiction gives $`C(G_3)=4`$. Together with the upper bound and recurrence it proves $`C(G_q)=2q-2`$ for every $q\ge3$. At $q=2$, $`G_2`$ itself is NAND and costs one gate.

For any address $a$, write $`G_{q,a}=P_q\oplus[x=a]`$. Translation gives $`G_{q,a}(x)=G_q(x\oplus a)\oplus P_q(a)`$, so the same minimum applies. For each coordinate there are $2^{q-1}$ parallel edges of the Boolean cube, and the change at $a$ affects only one of them. Parity changes along every remaining edge. Hence every input remains essential.


<a id="questions-parityevidence--how-large-a-one-address-change-can-be"></a>

#### How large a one-address change can be

For any $q\ge2$, the point function $`[x=a]`$ costs $q-1$ gates. Appending a point test and an XOR to either endpoint proves $`|C(f\oplus[x=a])-C(f)|\le q`$.

There is a sharper **upward** bound when $f$ has a sensitive edge at $a$. Take $i$ with $`f(a)\ne f(a\oplus e_i)`$. The paired-address test $`D=[x_{-i}=a_{-i}]`$ costs $q-2$ gates. If $f(a)=0$, use $f\lor D$. If $f(a)=1$, use $f\land\neg D$. At the other selected address, $`a\oplus e_i`$, the output already has the desired value. The resulting circuit has size at most $C(f)+q-1$, and parity attains this increase at every $a$. More generally, if the smaller endpoint has all $q$ essential inputs, the ratio for a one-address edit is at most $1+q/(q-1)$, while parity achieves a ratio of 2.


<a id="questions-parityevidence--a-base-parity-with-unused-coordinates"></a>

#### A base parity with unused coordinates

Let $`P_m`$ be parity on the first $m$ inputs of a $`q`$-input table. For $q\ge3$ and $1\le m\le q$, the exact sizes are

```math
C(P_m)=m-1,\qquad C(P_m\oplus[x=a])=q+m-2.
```

The sensitive-edge construction gives the upper bound using any of the $m$ active inputs. To prove the lower bound for $m\ge3$, set the $q-m$ originally unused variables, one at a time, to their coordinates of $a$. Before each setting, the variable being removed is essential in the edited function, since toggling it at the marked point changes the edited value. Its matching cofactor depends on at least two variables. Thus some gate receives the removed input and at least one gate disappears. The last $m$ variables compute an edited full parity, which needs $2m-2$ gates. The sum is $q+m-2$.

For $m=1$, all $q$ inputs are essential after the edit. For an originally unused input use the marked point, and for the originally active input choose an edge disjoint from the marked point. The connected-cone bound suffices. For $m=2$, first take $q=3$ and translate the marked address to zero. For the two active inputs, the residuals include the zero test on the third input, constant 1, and constant 0. For a pair consisting of one active and one unused input, the residuals include $`r\oplus [r=0]=1`$, $r$, and $\neg r$, where $r$ is the remaining active bit. Thus the same bottom-gate argument eliminates two gates on setting an appropriate input to zero. Its zero cofactor depends on both remaining variables whether the assigned input is active or unused. At least one further gate is necessary, establishing the lower bound of three. Matching restrictions on each additional unused input then establish the asserted value for all $q\ge3$.

In particular, for any fixed factor $`h\gt 1`$, choose $m=\lfloor c q\rfloor$ with $0\lt c\lt 1$ and $`1+1/c\gt h`$. For sufficiently large $q$, the two optimum sizes have ratio greater than $h$, and the smaller cutoff $m-1$ still grows linearly in $q$. In this construction the base function has exactly $q-m$ unused inputs.


<a id="questions-parityevidence--exact-probe-complexity-on-the-promise"></a>

#### Exact probe complexity on the promise

Consider the promise consisting of one fixed base table $`P_q`$ and all $N$ single-address edits, with error at most $1/3$ separately on every input. Computation between probes is unrestricted. Fix a randomized algorithm's tape and run it on the base. Write $S$ for the set of distinct addresses it reads, and let $p\le1/3$ be the probability it declares the base edited. If its base answer is correct, on a uniform edited address $a$ it can declare an edit only when $a\in S$. Until this first probe of $a$ the transcripts coincide, including for adaptive algorithms. If the cap on probes is $T$, then

```math
\tfrac23\le\Pr_{a,\mathrm{tape}}[\text{declare edited on the edit at }a]
\le p+\frac{\mathbb E[\mathbf 1_{\text{correct on base}} |S|]}N
\le p+(1-p)T/N.
```

For $p\le1/3$ this implies $T\ge N/2$. The middle inequality also gives expected probes on the base of at least $N/3$, without a cap. Both bounds are attained by declaring an edit immediately with probability $1/3$, and otherwise checking a uniformly chosen subset of $N/2$ distinct addresses against parity and declaring an edit exactly when a discrepancy is found. Exact deterministic decision needs all $N$ bits on the base. More generally the same argument gives $T/N\ge(1-2\epsilon)/(1-\epsilon)$ at worst-case error $0\le\epsilon\lt 1/2$.

The identical proof applies to the partially active parities above. For a gap decision $C\le k$ versus $`C\gt hk`$, the fully essential family works for every $1\le h\lt 2$. For a two-sided numerical guarantee $C/h\le\widehat C\le hC$, disjoint estimate ranges require the true ratio to exceed $h^2$. The full parity family gives $h\lt \sqrt{2}$, and choosing $c$ small enough gives any fixed $`h\gt 1`$ with unused base coordinates. These claims concern individual input-bit probes. A polynomial-time algorithm on the explicit input may read the entire table. The estimates here do not decide whether ordinary MCSP admits a polynomial-time many-one reduction from SAT.


<a id="questions-parityevidence--prior-results-and-verification"></a>

#### Prior results and verification

The two-gate restriction is the classical gate-elimination argument of Schnorr. Stockmeyer gave related lower bounds from structural properties of the truth tables of symmetric functions. Knuth's *The Art of Computer Programming*, section 7.1.2, exercises 79 and 80, states the all-equal example and a symmetric-function restriction bound. In particular the all-equal function has size $2q-3$ for $q\ge2$, while a single minterm has size $q-1$. Deleting one of the two accepted points of the all-equal function therefore already gives two fully essential functions at distance one whose sizes differ by $q-2$. [Schnorr on gate elimination](https://doi.org/10.1007/BF02246615) · [Schnorr on all-equal](https://doi.org/10.1016/0304-3975%2876%2990073-6) · [Stockmeyer's paper](https://research.ibm.com/publications/on-the-combinational-complexity-of-certain-symmetric-boolean-functions) · [Knuth's text, exercises 79 and 80](https://theswissbay.ch/pdf/Gentoomen%20Library/Programming/Misc/The%20Art%20of%20Computer%20Programming/Boolean%20Evaluation.pdf)

Krinkin's 2026 preprint proves an $O(q)$ one-edit upper bound for any fixed finite complete basis and explicitly asks about matching linear changes. Its reported exhaustive example uses the AIG basis, where even a single XOR gate has a different cost. A constant versus a point function already gives a linear gap in the present model. The parity calculation supplies an exact example with a common fully essential base and an edit at each possible address. [Krinkin, sections 3, 4, and 6](https://arxiv.org/html/2603.09379v1#S6)

The accompanying `check_parity_evidence.py` independently enumerates three-input circuits by their available truth-table wires up to complementation. It found 1, 15, 180 and 2,168 distinct wire sets after zero through three gates and considered each possible fourth gate. It verified all 24 exact edited costs for $m=1,2,3$ and all eight addresses, and checked the parity translation and paired-address identities through $q=8$.

<a id="questions-sparseedits"></a>

### 5.6  How much can an almost invisible change cost?

Write $C(f)$ for the minimum number of two-input Boolean gates needed to compute $f$ with constants, arbitrary binary gates and a signed output. Let $`P_q`$ be $`q`$-bit parity and $N=2^q$. The neighboring note `ParityEvidence.md` proves the exact answer after one edit. The next result gives matching orders for a growing number of edits. These are unconditional statements about the gate measure. Counting does not produce an efficiently constructible hard error set.


<a id="questions-sparseedits--a-sharp-order-of-growth-for-sparse-edits"></a>

#### A sharp order of growth for sparse edits

Fix a real constant $0\lt \epsilon\lt 1$. For any integer $t$ in

    q^ε ≤ t ≤ 2^((1−ε)q),

consider changing parity on exactly $t$ distinct input rows. For every such error set the resulting function has an ordinary circuit of size $`O_\epsilon(tq/\log_2(t+1))`$. With a uniformly random $`t`$-element error set its circuit complexity is at least $`c_\epsilon tq/\log_2(t+1)`$, except with probability $`2^{-\Omega_\epsilon(tq)}`$. Thus the largest and the typical size have the same order throughout this range.

**Upper bound.** Set $`w=\lfloor\log_2 t\rfloor`$ and divide the input into $r=\lceil q/w\rceil$ blocks. For each block compute every assignment indicator for that block. All $2^w$ indicators jointly cost $O(2^w)$ ordinary gates by successively extending shorter indicator prefixes with either input literal. For each of the $t$ edited rows, AND its $r$ block indicators. OR the resulting $t$ indicators and XOR with parity. There are $O(r2^w+tr+t+q)$ gates, which gives the bound. Inputs below the fixed asymptotic range can be handled separately.

**Lower bound.** Circuits of size at most $s$ on $q$ bits describe at most $`2^{A(s+1)\log_2(q+s+2)}`$ functions for a fixed constant $A$. Encode each gate's type and two earlier wire indices and the signed output. The ${N\choose t}$ different edit sets yield different functions. Furthermore

    log₂ binom(N,t) ≥ t log₂(N/t) ≥ εtq.

Take $`s=\lfloor c_\epsilon tq/\log_2(t+1)\rfloor`$ for sufficiently small $`c_\epsilon\gt 0`$. Because $t\ge q^\epsilon$ and $s\le tq$, the logarithm in the gate count is $`O_\epsilon(\log(t+1))`$. Its exponent is at most $\epsilon tq/2$ at all sufficiently large $q$. Dividing the gate count by the number of edit sets proves the probability bound.

The same lower-bound argument works around any fixed base table. The upper bound then adds the circuit size of that base table. It uses the classical description count for Boolean circuits and sharing of minterms. Sparse-function synthesis has an established literature. [Lower bounds for the complexity of restrictions of Boolean functions](https://doi.org/10.1016/S0166-218X%2800%2900361-9) · [Shannon, The Synthesis of Two-Terminal Switching Circuits](https://doi.org/10.1002/j.1538-7305.1949.tb03624.x)


<a id="questions-sparseedits--the-cost-of-observing-the-difference"></a>

#### The cost of observing the difference

For $t=q$, a uniformly corrupted table typically needs order $q^2/\log q$ gates even though parity predicts it with error exactly $q/2^q$. Let $`\eta_q`$ denote the probability that a uniform edit set fails the displayed lower bound. Suppose a classical algorithm with bit-query access errs with probability at most $1/3$ on parity and on every table satisfying the lower bound in this promise. The algorithm can use unlimited computation between queries. On parity it accepts with probability at least $2/3$. On a uniformly corrupted table it accepts with probability at most $`1/3+\eta_q`$. Couple the two runs using the same coins. Until a query hits the random edit set, the transcripts are identical. A fixed run on parity probing $a$ entries has hit probability at most $at/N$ by a union bound. Thus the expected number of queries on parity is at least

    (1/3 − η_q) N/t.

With $t=q$, the lower bound is $Ω(2^q/q)$ queries. For this specific promise, sampling uniformly until a mismatch with the known parity rule is seen uses $O(N/t)$ probes for constant error. This query bound and the counting conclusion apply to a specified promise family; neither yields a time lower bound for a machine allowed to read its full input.


<a id="questions-sparseedits--a-different-question-with-empirical-content"></a>

#### A different question with empirical content

Write $`C_\delta(T)=\min\{C(g):\Pr_x[g(x)\ne T(x)]\le\delta\}`$, using uniform input. For the tables above, $`C_{t/N}(T)\le q-1`$, even when their exact size is much larger. This suggests studying the whole curve $`δ\mapsto C_\delta(T)`$ and how to certify it.

There is an elementary distinction between query cost and computation. If a table either has an exact size-$`s`$ circuit or differs from every size-$`s`$ circuit on at least a $δ$ fraction of its rows, collect $m\ge(\ln M+\ln(1/\eta))/\delta$ uniform independent labeled rows, where $M$ bounds the number of size-at-most-$`s`$ circuits. Accept if any candidate circuit fits every sample. YES always passes. On a distant NO table each fixed circuit survives with probability at most $(1-\delta)^m$, so at most $η$ of NO samples pass. The sample size is $O((s\log(q+s+2)+\log(1/\eta))/\delta)$, while exhaustive consistency checking may take exponential computation. Obtaining an efficient verifier or decision algorithm for this sample is a separate, testable objective.

<a id="questions-hardnessevidence"></a>

### 5.7  What certifies a circuit lower bound?

Fix a finite, functionally complete, fan-in-two Boolean basis and count gates in an ordinary single-output circuit. A complete table $T$ on $q$ bits has length $N=2^q$. Write $C(T)$ for its minimum circuit size. A short witness has length polynomial in the encoded instance length. A verifier is a fixed deterministic algorithm running in polynomial time on its input and the proposed witness.


<a id="questions-hardnessevidence--certifying-the-negative-answers-of-a-sat-reduction"></a>

##### Certifying the negative answers of a SAT reduction

**Proposition.** Suppose $R$ is a correct deterministic polynomial-time many-one reduction from SAT to MCSP. Let $V(T,s,\pi)$ be a verifier whose acceptance implies $`C(T)\gt s`$. Fix a polynomial-time map $P(\varphi,u)$ preserving satisfiability for all $u$. Suppose every unsatisfiable $\varphi$ has some $u,\pi$ of length polynomial in $|\varphi|$ for which $V$ accepts $R(P(\varphi,u))$ with proof $\pi$. Then $\mathrm{NP}=\mathrm{coNP}$.

**Proof.** An NP verifier for UNSAT guesses $u,\pi$, computes the new presentation and its image, and runs $V$. For satisfiable $\varphi$ every presentation produces a table with circuit size at most its cutoff. Soundness forces rejection for every guess. The hypothesis gives an accepting guess for each unsatisfiable $\varphi$. Soundness on the reduction's image already suffices.

Conversely, if NP = coNP, a universal verifier with short proofs exists because MCSP belongs to NP. It provides the stated property with the identity presentation for every correct reduction. Even without a reduction, a sound verifier with short proofs for **every** hard table exists exactly when MCSP belongs to coNP. A deterministic polynomial-time algorithm that also *finds* an accepting pair on each unsatisfiable input would decide SAT in P. Coverage of a fraction of hard tables alone provides none of these conclusions. A mathematical proof that a reduction sends every unsatisfiable formula to a hard table need never supply individual witnesses for those formulas.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Graph encodings, equality of minima and SAT self-reduction, page 3](../04-graph-encodings/page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 3 · [Page 2 →](page-2.md)

<!-- navigation:end -->
