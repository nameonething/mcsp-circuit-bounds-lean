<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 4 · [Page 4 →](page-4.md)

# Part 2. A conditional reduction to one ordinary MCSP instance

<!-- navigation:end -->

<a id="records-rangesampler--two-samplers"></a>

#### Two samplers

**Direct sampling with two bits of stretch.** Output the original table indexed by a uniformly random $`(d+2)`$-bit string. On YES, at least three quarters of all such strings are outside the range, so their formulas are unsatisfiable and the tables have size at most $S$. On NO, the displayed bound gives error below $1/s$. This is a two-sided randomized reduction.

**Perfect completeness with a one-bit demi-bit.** Enumerate all $2^d$ seeds and mark their distinct image points. List the remaining outputs $W$ in lexicographic order. Take $j=1$, $U=2^{d+1}$, and $M=|W|\ge U/2$. Draw a uniform integer $`i\in\{0,\ldots,U-1\}`$ and output the native query for the zero-based $`(i\bmod M)`$-th element of $W$. Every output index corresponds to an unsatisfiable formula. Each $y\in W$ receives at most two preimages from the random coins, so the NO error is strictly below $2/s$. The bound $2/s=n^{-\omega(1)}$ holds with the fixed choice of $A$. Enumerating the range costs $2^{O(d)}\mathrm{poly}(d)$ time and the sampler uses exactly $d+1$ random bits. This is a deterministic time bound for every coin sequence. Writing the one full truth table still costs $2^{(\log n)^{O(1)}}$, including its proof coordinate.

If there is a uniform deterministic quasipolynomial-time procedure producing the actual hard SAT-oracle circuit with the required time-bounded key hardness, and the appropriate demi-bit circuit is likewise constructible in that time, no advice is needed. A uniform polynomial-time demi-bit would suffice for the latter. The stated nonuniform hypotheses alone supply their circuit families. Even in the uniform version, the writer uses randomness and writes a quasipolynomial-length explicit table.


<a id="records-rangesampler--strength-of-the-assumption-and-the-selector"></a>

#### Strength of the assumption and the selector

The demi-bit hypothesis itself implies a worst-case coNP lower bound of the type used in HI. Consider the padded coNP language of triples declaring that $y$ is outside the range of the circuit $C$, using a self-delimiting header and freely extensible padding. Let $d^q$ bound the encoded demi-bit circuit and header length for all sufficiently large $d$. At any sufficiently large input length $l$, choose $d=\lfloor l^{1/(2q)}\rfloor$, hardwire $`C=g_d`$ and pad to exactly $l$. An exact nondeterministic circuit for this language, restricted to $y$, would accept every nonimage and no image. Its uniform acceptance density is at least one half. For any fixed $0\lt \eta\lt \epsilon/(2q)$, size $2^{l^\eta}$ would violate demi-hardness. Thus the padded coNP language requires more than $2^{l^\eta}$ nondeterministic gates at every sufficiently large length. The sampling gain comes from the demi-bit's average-case guarantee on the explicit family of range formulas.

There is also a direct limit on implementing the sampler as a cheap deterministic circuit inside the output table. If a circuit $J$ always maps its strings to nonimages of $`g_d`$, a nondeterministic circuit recognizes its image by guessing an input to $J$, evaluating $J$, and comparing its output with $y$. Its size is $O(|J|+d+j)$ in standard gate counting, including comparisons and any relevant guessed inputs. If this verification size is at most $`s\lt H_{\mathrm{dh}}(g_d)`$, the image of $J$ occupies less than $1/s$ of output space. The rank-based sampler covers the entire complement by spending quasipolynomial time in the writer. The bound concerns only selectors whose entire image consists of nonimages. [Tzameret and Zhang, Definition 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.95/LIPIcs.ITCS.2024.95.pdf)

<a id="records-uniformkeys"></a>

### 2.11  Uniformly sampling circuit-restriction keys

Assume the following three statements.

1. Some language $F\in\mathrm P^{\mathrm{NP}}$ has $`\mathrm{CC}(F_m)\ge\delta 2^m/m`$ on every sufficiently large input length $m$, for a constant $`\delta\gt 0`$.
2. A uniform polynomial-time one-bit demi-bit has demi-hardness at least $2^{d^\epsilon}$ on every sufficiently large seed length $d$, for some $`\epsilon\gt 0`$.
3. Subexponentially secure SAT noninteractive witness-indistinguishable proofs exist in the sense of Hirahara and Ilango (HI).

For each constant $h\ge1$, SAT then admits a **uniform randomized quasipolynomial-time many-one reduction** to ordinary explicit, total, single-output gap MCSP with factor $h$. It uses $(\log N)^{O(1)}$ random bits on a SAT input of length $N$. Every output on a YES input has size at most its cutoff. With probability at least $2/3$, the output on a NO input requires more than $h$ times its cutoff. No advice or oracle for the reduction is required. The first assumption strengthens HI's near-maximal circuit lower bound from $\mathrm P^{\mathrm{NP}}/\mathrm{poly}$ to the uniform class $\mathrm P^{\mathrm{NP}}$. The second assumption requires uniform computation of the demi-bit. This is a conditional result with randomness and quasipolynomial output length. [Hirahara and Ilango, FOCS 2025, §§III–V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf) · [Tzameret and Zhang, ITCS 2024, Definitions 19–20](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.95/LIPIcs.ITCS.2024.95.pdf)


<a id="records-uniformkeys--a-constant-fraction-of-prefixes-have-hard-restrictions"></a>

#### A constant fraction of prefixes have hard restrictions

**Lemma.** Fix $D\ge1$ and $`\delta\gt 0`$. There exist an integer $K\ge2$ and constants $`\delta_1,p_0\gt 0`$ such that, for every sufficiently large $k$, a Boolean function $`F_m`$ of circuit complexity at least $\delta 2^m/m$ on $m=Kk$ bits satisfies

```math
\Pr_{z\in\{0,1\}^{m-k}}\left[K^{2^{Dk}}(F_m(z,\cdot))\ge\delta_1 2^k\right]\gt p_0.
```

Here time-bounded Kolmogorov complexity refers to a program that receives the within-block address and computes its bit. HI's Lemma V.6 uses a hard prefix restriction. The fraction bound will permit a uniform random choice. [Hirahara and Ilango, Definition III.2 and Lemma V.6](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

**Proof.** Take an integer $`K\gt 4(D+1)`$ and put $a=m-k$. Let $B$ be the number of prefixes satisfying the stated complexity inequality and let $p=B/2^a$. For all other prefixes choose exact programs shorter than $`\delta_1 2^k`$. Store these in a common field with a length prefix and padding, of width $`\delta_1 2^k+O(k)`$, rounded to an integer. Use a fixed dummy field on the exceptional prefixes. For every bit of the field there is an ordinary circuit on $z$ of size $O(2^a/a)$, by the universal Shannon–Lupanov upper bound used in HI. All these bit circuits together cost at most $`C_1\delta_1 2^m/m+o(2^m/m)`$ gates with an absolute $`C_1`$, since $a\ge m/2$. Simulate the fixed universal machine on the field and the remaining $k$ input bits for $2^{Dk}$ steps. A direct deterministic time-to-circuit tableau of quadratic size in the time and input lengths, up to polynomial factors in $k$, costs $o(2^m/m)$ for this $K$.

On exceptional prefixes store a flag and their ranks among the $B$ exceptions. Even a separate binary lookup tree for each of at most $a+1$ output bits costs $O(m2^a)=o(2^m/m)$. When $`B\gt 0`$, concatenate the $B$ exceptional truth tables and pad the index space to the next power of two. The address uses $`k+\lceil\log_2 B\rceil`$ bits, and the table has at most $2 B2^k$ entries. Its circuit size is at most

```math
C_2\frac{B2^k}{k+\lceil\log_2 B\rceil}\le C_2 K p\,\frac{2^m}{m}
```

for an absolute constant $`C_2`$. For $B=0$ omit this lookup. A final selector uses the simulated result on ordinary prefixes and the looked-up bit on exceptions. Choose $`\delta_1,p_0`$ so that $`C_1\delta_1+C_2 K p_0\lt \delta/2`$. If $`p\le p_0`$, the assembled circuit has size strictly below $\delta 2^m/m$ for large $k$, a contradiction.


<a id="records-uniformkeys--parameter-order"></a>

#### Parameter order

Let $n$ be the vertex count of the fixed-uniformity gap-hypergraph instance. One may use the disjoint-copy padding of the range-sampling argument so that $n$ is a power of two, polynomial in $N$, and the NO cover fraction is at least $1-\gamma'/\tau$, where $\gamma'=\gamma+1$. Let $\lambda=n^{c\tau}$ for an integer $c$ to be chosen and $`k=\log_2(n\lambda)`$. First choose a universal exponent $`a_0`$ so that $`t=(n\lambda)^{a_0}`$ simulates the standard binary gate-list evaluator on any list of $O(n\lambda)$ gates with a polylogarithmic address for all sufficiently large $n$. Recording and scanning the previous gate values costs polynomial time of fixed degree, independently of each fixed $\tau$ and of the later number of trials. HI's Lemma V.5 requires hard keys at time $\mathrm{poly}(t\log(n\lambda'))$. The polynomial in that lemma is fixed, and $`\log(n\lambda')=O_\tau(\log(n\lambda))`$. Hence a single exponent $D$ bounds this time by $(n\lambda)^D$ for every fixed $\tau$ and sufficiently large $n$. Choose this $D$ before applying the fraction lemma.

Use the resulting $`K,\delta_1,p_0`$. Fix a power of two $`J\ge 2\ln(3)/p_0`$. Choose $\tau$ for the enlarged gap target and then $c$ sufficiently large. In more detail, for the HI YES construction let $`C_S`$ be a universal constant, including the fixed vertex-cover constant, large enough that $`S=\lceil C_S n\lambda/(\tau k)\rceil`$ is an upper cutoff in V.2 after choosing $c$. Indeed $\log\lambda\ge k/2$, $Q\le 2^k/k^5$, and V.2's $\mathrm{poly}(n^\tau)$ and $\tau^3Q$ terms are lower order for each fixed $\tau$ and sufficiently large $c,n$. Choose $\tau$ sufficiently large that

- $`4\sqrt{2\gamma'/\tau}\lt \delta_1/4`$, and
- every gate list of length at most $2hJS$ on a polylogarithmic native address can be encoded in fewer than $`b=\lfloor\delta_1 n\lambda/3\rfloor`$ bits for large $n$.

The second inequality follows from a bound $`C_3(u+1)\log(u+\mathrm{polylog}\,n+2)`$ for $u$ gates. At $u=2hJS$ its ratio to $n\lambda$ is $`O(C_3 h J C_S/\tau)`$, so increasing $\tau$ suffices. Now choose $c$ so that the remaining additive $\mathrm{poly}(n^\tau)$ in V.5 is less than $`\delta_1n\lambda/4`$ for large $n$, and the YES cutoff applies. For a hard key from the lemma, every $`t`$-time program that is 90 percent successful on each edge for a satisfiable auxiliary formula has description length greater than $b$. [Hirahara and Ilango, Lemmas V.2 and V.5 and Theorem V.7](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)


<a id="records-uniformkeys--the-reduction-and-its-probabilities"></a>

#### The reduction and its probabilities

For each $`j\in[J]`$, independently sample $`z_j\in\{0,1\}^{m-k}`$ and set $`f_j(x)=F_m(z_j,x)`$. Uniformly unroll the fixed $\mathrm P^{\mathrm{NP}}$ computation into a polynomial-size SAT-oracle circuit on $m$ bits and fix its first inputs to $`z_j`$. This gives a uniform circuit-generation procedure on **every** choice of prefix. HI Proposition IV.2 gives a valid somewhat $\mathrm{NP}\cap\mathrm{coNP}$ generator for each such circuit, independent of the key's eventual hardness. To realize its bounds, use buckets of $2^{O(\log k)}$ inputs, choosing the constant in the exponent large enough compared with the SAT-oracle circuit's polynomial size degree. Then $Q\le 2^k/k^5$, local witness-checking size $q=\mathrm{poly}(k)$, and construction time $2^{\mathrm{poly}(k)}$. In particular even a prefix with a short key program still gives the full V.2 YES guarantee. [Hirahara and Ilango, Propositions IV.2–3 and Lemma V.2](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

For each trial draw an independent unsatisfiable formula $`\psi_j`$ by the following procedure. Choose $`d=\lceil(\log_2(n+2))^A\rceil`$ with $`A\epsilon\gt 1`$. Generate the uniform demi-bit circuit $`g_d`$ and enumerate its range. Draw a uniform $`(d+1)`$-bit integer and reduce it modulo the cardinality of the nonimage set to select one of its elements $y$ in lexicographic order. Each nonimage receives at most two random preimages. Write $`\psi_j`$ for a padded fixed-length formula expressing $`\exists w\,[g_d(w)=y]`$. Choose its common polylogarithmic length $L$ sufficiently large that $`\varepsilon_{\rm WI}(L)\lt (n\lambda t)^{-2}`$. Use the original HI table $`T_j=F_{\psi_j,E}`$ with key $`f_j`$. Size bounds for oracle circuits, local witnesses, formula encoding and NIWI proofs can be padded to the same fixed bounds across trials. Alternatively an ignored suffix can extend a native table to a common arity. This preserves circuit size by restriction and by ignoring the suffix.

On a NO graph, conditional on any good prefix $`z_j`$, construct the fixed-coin nondeterministic tester from the proof of HI V.3. It rejects every satisfiable $\psi$ by V.5 and accepts every $\psi$ whose native function has circuit size at most $2hJS$ by the gate-list choice above and Proposition V.4. Uniform concentration over all witnesses, formulas and edges takes $O(b+L+\log(|E|+2))$ samples per edge. Composing the tester with the range formula map gives a nondeterministic circuit of size $n^{O(1)}$ that rejects every demi-bit image. For $s=\lfloor2^{d^\epsilon}/2\rfloor$, demi-hardness implies uniform acceptance fraction below $1/s$. The balanced sampler therefore has probability below $2/s$ of producing $`\mathrm{CC}(T_j)\le2hJS`$. This bound is uniform over all good prefixes at this length. [Hirahara and Ilango, Proposition V.4 and Lemmas V.3 and V.5](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf) · [Tzameret and Zhang, Definition 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.95/LIPIcs.ITCS.2024.95.pdf)

Write one explicit table $`G(j,x)=T_j(x)`$ with cutoff $S'=2JS$. On YES, each table has size at most $S$. Compute all $J$ native circuits and select the requested bit through a tree of $J-1$ two-way selectors, costing at most $3(J-1)$ extra full binary gates. Consequently $\mathrm{CC}(G)\le JS+3(J-1)\le S'$ for sufficiently large $n$. On NO, each independent trial yields $`\mathrm{CC}(T_j)\gt 2hJS=hS'`$ with probability at least $`p_0(1-2/s)\ge p_0/2`$. A hard trial is a restriction of $G$, so the probability of failing to exceed $hS'$ is at most $`(1-p_0/2)^J\le e^{-Jp_0/2}\le1/3`$. No test of which prefix is hard is needed. The truth table is quasipolynomial in $N$, each range enumeration and oracle-circuit simulation fits this time, and $J$ is constant. Finitely many smaller source lengths may be decided exhaustively and mapped to fixed YES or NO tables with the prescribed gap.

<a id="records-advicetradeoff"></a>

### 2.12  Formula length and the number of advice words

Use the fixed padded graph size, the detector size bound B, and the formula length L from `OneQuery.md`. Let H(L) be a lower bound for the number of nondeterministic gates needed to decide UNSAT at length L. Reserve the polynomial-in-L parsing overhead in the fixed encoding convention. Let k be a positive integer with k(B+1) plus that overhead strictly less than H(L). All of these parameters concern the ordinary single-query construction with an advised hard key.

For a nonempty finite family X of NO inputs, every k-tuple has a common unsatisfiable formula on which all k detectors reject. Put a uniform measure on X and take k independent samples. If p is the largest rejection fraction of any unsatisfiable formula, a union bound gives 1 ≤ 2^L p^k. Some formula therefore misses at most the following fraction of X.

    1 − 2^(−L/k) ≤ (ln 2)L/k.

The inequality applies again to any residual family. If k > L and |X| ≤ 2^N, after r steps the residual cardinality is at most 2^N [(ln 2)L/k]^r. In particular it vanishes once

    r = floor(N / log₂(k / ((ln 2)L))) + 1.

This is a one-hit list. The stronger frequency guarantee proved by finite minimax for the longer list in `OneQuery.md` is a separate conclusion. Padding a nonempty one-hit list to a power of two by repetition gives the single indexed table with the same YES and NO proofs. With an empty family any fixed contradictory formula suffices.

For instance, let H(L) ≥ 2^(L^η) for some 0 < η ≤ 1 in the padded UNSAT encoding. Choose L a sufficiently large fixed power of log(n+2) so the fixed polynomial B satisfies log₂(B+1) + log₂(L+2) = o(L^η). We may take k=floor(2^(L^η/2)). The whole list uses O(L + N L^(1−η)) bits. The short hard-key advice adds polylog(N) bits. All QP-time and gate-gap bounds still hold because the list is shorter than the basic O(N)-formula list. If an exponential-in-L lower bound 2^(cL) holds for a fixed c>0, take k=floor(2^(cL/2)) instead. The resulting advice is O(N+polylog N) bits. The linear dependence is an upper bound for the advised route and gives no computation procedure for the list.

The proof uses the one-sided detector supplied by the proof of Lemma V.3 of Hirahara and Ilango. [Hirahara and Ilango, FOCS 2025](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)


<a id="records-advicetradeoff--why-the-counting-proof-cannot-certify-a-predetermined-list-by-itself"></a>

#### Why the counting proof cannot certify a predetermined list by itself

Fix in advance a list Z of unsatisfiable formulas at this length and suppose its membership predicate has a nondeterministic circuit A of size a. An explicit list of r words of length L has such a predicate of size O(rL). Given any sound detector D_E with the required cheap-slice acceptance property, replace it by D'_E = D_E OR A. This new detector rejects every satisfiable input and accepts every cheap slice. It has at most B+a+1 gates. Its rejection set misses all of Z, for every E. Even the joint-witness proof remains valid whenever k(B+a+2) and the parser fit below H(L). Thus those two detector axioms plus the size bound suffice for existence of an appropriate list depending on the detectors. They cannot by themselves prove that a specified cheap list contains a rejection. A proof about the actual tables on such a list could still exploit the form of the HI tester or strengthen its converse.

<a id="records-fewauxiliarystatements"></a>

### 2.13  A second conditional route using a low-density coNP language

This gives an alternative to the extractors and demi-bits in `UniformShortRecords.tex`. It retains the certified hard key and the short, perfectly sound, perfectly complete witness-indistinguishable proofs used there. It replaces the other two hypotheses with a single, differently quantified time-and-advice lower bound. The new assumption is unproved. Low density here means at most 2^(ρd) strings of length d, which can exceed every polynomial in d.


<a id="records-fewauxiliarystatements--the-three-hypotheses"></a>

#### The three hypotheses

1. Use hypothesis 1 of the accompanying paper. At every required fixed clock, a language with linearly sized NP certificates for either bit has truth tables of constant-rate ordinary fixed-clock Kolmogorov complexity, at all sufficiently large arities. The rate is independent of the chosen clock; the language may depend on it.
2. Use the short-proof hypothesis 4 of that paper for the compact disjunction defined below, with its stated constant statistical test advantage bound against exponentially large circuits. No proof-system assumption about coNP is being made.
3. Fix θ=1/4. For arbitrarily small fixed ρ>0 there is a fixed 0<β<ρ and a language B whose complement has a uniform polynomial-time NP verifier with O(d)-bit witnesses at input length d. At all sufficiently large d, |B∩{0,1}^d| ≤ 2^(ρd). No fixed nondeterministic recognizer running within 2^(θd) steps on every path, with at most 2^(βd) bits of arbitrary advice for that length, decides B exactly at infinitely many d. Equivalently, every such recognizer fails somewhere at each sufficiently large length, for every advice choice. For this alternative the verifier for the complement, β, and the linear witness constant may depend on ρ.

**Conditional theorem.** Under these three hypotheses, each fixed factor h≥1 admits a uniform deterministic polynomial-time many-one reduction from SAT to one explicit total single-output MCSP instance with YES cutoff s and NO lower bound greater than hs.


<a id="records-fewauxiliarystatements--the-record-test"></a>

#### The record test

Use the hypergraph reduction, amplified raw key, and circuit cutoff S of `UniformShortRecords.tex`. Write n for the power-of-two vertex count, τ for its fixed uniformity, λ=n^b, N=nλ and k=log₂ N. For d=a log₂ n bits replace the auxiliary assertion “y is in the demi-bit's range” by “y is in the complement of B.” This gives a compact NP relation: the auxiliary branch has O(d) witness bits, the consistency branch has O_τ(k) witness bits, and the edge membership gate stays outside the proof statement. Take the security parameter to be a large constant times d+k as needed for the fixed program tests. The honest-sampling and hybrid argument in the paper, which is an adaptation of Hirahara–Ilango V.2 and V.5, needs only whether the auxiliary assertion is true and whether a fixed witness of polynomial-in-k size can be supplied in the hybrid. In particular it gives the following properties.

- If the graph is YES and y∈B, acceptance certifies consistency. One circuit using a fixed small cover decrypts an entire F_(y,E) within S gates, with y supplied on wires. The cost excluding lookup of y is uniform over the list.
- If the graph is NO and y∉B, for every circuit with at most 2hS gates there is an edge e on which the circuit's probability of recovering the fair message from an honestly proved record is less than 0.9. The coins are fresh samples of the local seed indices, message, and proof randomness. The proof uses perfect soundness and the witness change only in their appropriate branches, exactly as in the paper.
- On every y any circuit exactly computing F_(y,E) returns the intended message on every honest sample of every edge by perfect completeness. For a fixed input y,e and fixed candidate circuit, testing one honest sample only calls the prover on a *consistency witness*. The latter can be found by exhaustive search for the certified raw bits. This search uses the already fixed first hypothesis and is independent of the verifier or witness length constant for the complement of B.

The first hypothesis also supplies a uniform hardness-versus-randomness generator against ordinary Boolean circuits. At a clock high enough to simulate a small gate list, the stated program lower bound implies circuit complexity Ω(2^m/m) for its fixed key language at every sufficiently large m, while that language is in E by exhaustive witness search. By Impagliazzo–Wigderson, for a fixed test size t there is a uniformly evaluable generator using O(log t) seed bits and polynomial evaluation time that fools all circuits of size t to (say) error below 1/20. A constant-factor rescaling of parameters gives this constant error. We use it to find a failing honest sample of a *fixed* candidate, so it only has to fool deterministic circuits. It never needs to fool nondeterministic verifiers. [Impagliazzo and Wigderson, STOC 1997](https://doi.org/10.1145/258533.258590)

More explicitly, hardwire n,E,y,e and the candidate gate list into the test. The canonical honest witnesses can be looked up or found at cost polynomial in N with fixed exponent determined by the first key language. Evaluating one ordinary gate list costs a fixed polynomial in N. The proof system and auxiliary verifier for the eventual B use only poly_B(log N) time and random bits per sample, uniformly for all large n at fixed parameters. This is at most N eventually for any such fixed polynomial. A test of size N^c₀, with enough input randomness N^c₀, therefore suffices with c₀ fixed independently of ρ,B,a,b. Here b is taken at least the routing requirement from the paper, in particular large enough to absorb |E|≤n^τ. Multiplicative constants and exponents on log N can depend on B,a,b. Enumerating all IW seeds and all edges and simulating checks takes at most N^c for a fixed c, chosen before B. The generator implementation can use the first language fixed at the start of the proof. This clock is for the hypothetical recognizer, not the reduction's table writer.


<a id="records-fewauxiliarystatements--fitting-the-entire-list-below-the-yes-cutoff"></a>

#### Fitting the entire list below the YES cutoff

Choose an available ρ with ρ<θ/(2c), then the B and β in hypothesis 3. Choose an integer a sufficiently large so that aβ>τ+2 and there is an integer b meeting the earlier routing bounds and

    ρa < b+1 < θa/c.

The strict gaps make all polynomial factors in log n harmless. For each source graph enumerate all d-bit strings and all possible witnesses for membership in the complement of B. The allowed O(d)-bit witness length has a fixed constant for the chosen B. Thus this takes 2^O_B(d)=poly(n) time. Retain exactly the words in B. A full multiplexer storing these words and padding by repetition has cost O(d·(1+2^(ρd)))=o(N/k), so it fits below a second S gates for sufficiently large n. The writer enumerates all rows of the proof-coordinate tables and outputs one table U(j,x,π)=F_(y_j,E)(x,π) with cutoff s=2S. As in the main paper, if there is no retained word output a fixed YES instance. Every YES graph has the shared cover circuit and satisfies the cutoff.

Suppose there are infinitely many NO graphs of unbounded n on which all retained slices have circuits of size at most 2hS; include an empty list as a vacuous example. At each corresponding length d give one fixed recognizer that graph and n as advice. This uses O(n^τ log n)=o(2^(βd)) bits. On input y guess an ordinary circuit of size at most 2hS. For every edge run every IW seed for its honest test, and accept only if all tests succeed.

- If y∈B, the hypothesized exact circuit passes every test.
- If y∉B, every guessed circuit has an edge with true error greater than 0.1. The IW test there has positive error, since its distinguishing error is less than 0.05. Some seed rejects.

This is an exact nondeterministic decision procedure for B on that length, running within N^c<2^(θd) on every path for all large parameters. The machine rejects malformed advice and guesses and can be explicitly clocked. Infinitely many distinct d would violate hypothesis 3. Thus every sufficiently large NO graph has a retained hard slice. Fixing j in the single output table gives its strict lower bound. As usual finitely many small source graph sizes can be decided directly. The existence of their finite bound is sufficient for existence of a uniform polynomial-time reduction.


<a id="records-fewauxiliarystatements--why-sparsity-and-a-sub-full-enumeration-clock-matter"></a>

#### Why sparsity and a sub-full-enumeration clock matter

For any NP language A, the complement of A at length d has a nondeterministic decider in 2^d poly_A(d) time with only d+1 advice bits. Give the number of length-d members of A. Guess that many distinct members in sorted order and an NP witness for each. The list must be the full set of positive strings. Accept if the input is absent. Applying this observation separately to prefix buckets gives, for any p≤d, advice O((d+1)2^p) and time 2^(d−p)poly_A(d). A proposal demanding arbitrary fixed exponential clocks against the complement of a linear-witness NP language would therefore be false, even with very little advice. [Hartmanis, census complexity](https://ecommons.cornell.edu/entities/publication/d13d2e52-9694-48dc-be45-93fee59c0b35)

The clock 2^(θd) here is smaller than 2^d and β+θ<1, outside that prefix-census argument. Simply advising all members costs O(d·2^(ρd)), which is above the protected advice scale when the density cap is approached. The reduction uses that entire list nonuniformly in its YES circuit, while the hypothetical short-advice recognizer is supplied only the graph. These inequalities identify the role of the assumption. They establish no lower bound for a concrete coNP language.

<a id="records-sparseauxiliaryoracle"></a>

### 2.14  Sparse coNP languages, census advice, and an oracle separation

Fix $0\lt \theta\lt 1$. There is an oracle $O$ with the following property. For every sufficiently small real $`\rho\gt 0`$, there are $0\lt \beta\lt \rho$ and a language $B\in\mathrm{coNP}^O$ such that

1. $`|B\cap\{0,1\}^d|\le 2^{\rho d}`$, and nonmembership has uniform linear-length oracle certificates.
2. For each nondeterministic oracle machine $M$, at every sufficiently large length $d$, no advice of at most $2^{\beta d}$ bits makes $M^O$ recognize $B$ exactly on that length within time $2^{\theta d}$ on every path.

In particular, taking $\theta=1/4$ realizes the sparse auxiliary-language hypothesis relative to one oracle. A bit-graph recognizer would recognize membership by fixing its proposed bit to 1, so the same lower bound applies to exact bit-graph recognition. The proof tolerates constant multiplicative slack in the time and advice bounds, including the extra bit in that encoding.

The theorem addresses only this auxiliary-language hypothesis relative to an oracle. It establishes no lower bound for an unrelativized sparse coNP language, no joint oracle construction for the other hypotheses of the proposed MCSP reduction, and no conclusion about unconditional NP-hardness of MCSP.


<a id="records-sparseauxiliaryoracle--a-carrier-on-which-census-advice-suffices"></a>

#### A carrier on which census advice suffices

Suppose $B\in\mathrm{coNP}$ and hence every nonmember has a polynomial-length certificate checked in $p(d)=\mathrm{poly}(d)$ time. Suppose a deterministic procedure with length advice $`a_d`$ prints a list of $`L_d`$ many $`d`$-bit strings in time $`t_d`$, and the list contains every member of $B$ at that length. Duplicates are harmless.

Give an exact nondeterministic recognizer the same advice, plus the number of list **positions** holding nonmembers of $B$. Run the enumerator. At each position, guess whether to mark it and check a valid nonmembership certificate whenever it is marked. Verify that the number of marked positions equals the advised count. Accept the query only when it occurs at an unmarked position. On any passing computation only negatives could have been marked, and the count forces every negative position to have been marked. Conversely, all those certificates exist. This proves exact recognition, including rejection of queries outside the carrier.

The time is $`O(t_d+L_d(p(d)+d))`$ on a usual multitape model, up to polynomial factors in $d$ for parsing. The additional advice is $`O(\log(L_d+2))`$ bits plus delimiters. In particular, if $`t_d\le 2^{(\theta-\varepsilon)d}`$ for some $`\varepsilon\gt 0`$, and the combined advice fits $2^{\beta d}$, the carrier rules out the proposed sparse lower bound. This applies to padding into an efficiently enumerable code of $2^{\rho d}$ candidates when $\rho\lt \theta$. The argument relativizes to the same oracle for both the certificates and the enumerator.

At the opposite extreme, listing the whole universe gives every coNP language a $`2^d\mathrm{poly}(d)`$-time nondeterministic recognizer with $O(d)$ census advice. With advice budget $2^{\beta d}$, one can divide the universe by prefixes of length $`\lfloor\beta d-2\log_2(d+1)\rfloor`$ and store one count per bucket. Scanning only the query's bucket gives time $2^{(1-\beta)d}\mathrm{poly}(d)$. These bounds permit $\theta+\rho\lt 1$ and $0\lt \beta\lt \rho$.


<a id="records-sparseauxiliaryoracle--one-independent-length-slice"></a>

#### One independent length slice

First fix $0\lt \beta\lt \rho\lt 1-\theta$. Write

```math
U=2^d,\qquad K=\lfloor 2^{\rho d}\rfloor,\qquad
T=\lceil 2^{\theta d}\rceil,\qquad A=\lfloor 2^{\beta d}\rfloor .
```

Identify the $U$ universe elements with the $`d`$-bit words. Draw $`B_d`$ uniformly from their $`K`$-subsets. Independently draw a uniform $`Ld`$-bit witness $`W_x`$ for every universe element $x$, using a fixed integer $`L\gt \rho+\theta`$, for example $L=2$. Install the oracle record $`(x,W_x)`$ exactly when $`x\notin B_d`$. The witnesses for $`x\in B_d`$ are **latent**. They are independent random variables used in the analysis, with no records in the oracle. Distinct addresses have disjoint record namespaces, even when their witness strings coincide.

A fixed NP machine for the complement guesses $Ld$ bits and asks one oracle query. In the full oracle below the record contains an additional fixed language tag, the length, and unambiguous delimiters. This still uses $O(d)$ witness bits and time for each fixed tag.

Fix the oracle at all other slices. Their answers are independent of the random choices in this slice, and remain fixed when different choices of $`B_d`$ are compared. A machine may query any slice. Put a clock of $T$ on each computation path and reject any path that runs out of time. This covers every computation claimed to satisfy the time bound. The following estimates are uniform in the fixed answers to all other queries.


<a id="records-sparseauxiliaryoracle--selecting-advice-before-exposing-hidden-witnesses"></a>

##### Selecting advice before exposing hidden witnesses

Call $`B_d`$ successfully recognized if some advice of length at most $A$ works for the clocked machine at **all** $U$ inputs. If successful, select the first such advice in length-lexicographic order. For each $`x\in B_d`$, select a canonical accepting path of the advised machine on $x$, for example the first sequence of nondeterministic choices of length at most $T$ producing acceptance. These choices need not be computed efficiently.

Condition on $`B_d`$, on all witnesses at its nonmembers, and on the other slices. The entire actual oracle, success, the selected advice, and the selected paths are now determined. The latent witnesses at members remain independent and uniform. Say that a successful slice is *clean* if no selected path queried the specific record $`(x,W_x)`$ of any member $`x\in B_d`$. Across the $K$ paths there are at most $KT$ queries. Every query addressing such an $x$ specifies a fixed candidate for its latent witness. Hence

```math
\Pr[\text{success and not clean}]\le KT\,2^{-Ld}.
```

The advice bound has **no multiplicative factor** in this estimate. Canonical advice was chosen from the actual oracle before exposing the latent strings. Even when advice is permitted to depend arbitrarily on the oracle, any other successful advice can be replaced by this choice.


<a id="records-sparseauxiliaryoracle--counting-the-clean-successes"></a>

##### Counting the clean successes

Now fix **all** strings $`(W_x)_x`$, including the latent ones, and keep the other slices fixed. Only the $`K`$-subset varies. Group its clean successes by their canonical advice. Consider the distinct subsets $`B_i`$ in one group. For each $`B_i`$ let $`Q_i`$ consist of the nonmember addresses whose installed witness record was queried, with answer 1, anywhere on its $K$ selected paths. Then

```math
Q_i\cap B_i=\varnothing,\qquad |Q_i|\le KT,\qquad
Q_i\cap B_j\ne\varnothing\quad(i\ne j).
```

For the last assertion, suppose $`Q_i\cap B_j=\varnothing`$. Every previous positive query on those paths remains positive in the oracle for $`B_j`$. A negative query to an address outside $`B_i`$ missed its unique witness and stays negative. A negative query to an address in $`B_i`$ also missed its unique latent witness by cleanliness, so it stays negative whether that address belongs to $`B_j`$ or not. Malformed queries and queries to other slices keep their answers. With the same advice and nondeterministic choices, all $K$ paths are therefore still accepting, even with adaptive oracle queries. The machine for $`B_j`$ would accept all of $`B_i`$. The sets have equal cardinality and are distinct, contradicting exact recognition of $`B_j`$.

These set pairs give at most $\binom{K+KT}{K}$ subsets in one advice group. In a uniform ordering of the universe, the event that every element of $`B_i`$ precedes every element of $`Q_i`$ has probability $`1/\binom{K+|Q_i|}{K}`$. Two such events cannot both happen. One element in $`B_i\cap Q_j`$ would have to come both before and after an element in $`B_j\cap Q_i`$. Summing the probabilities proves the bound, including the case of a singleton family with $`Q_i=\varnothing`$. This is the set-pairs inequality of Bollobás. [Bollobás, *On generalized graphs*](https://doi.org/10.1007/BF01904851).

There are fewer than $2^{A+1}$ advice strings of allowed length. The witnesses were chosen independently of $`B_d`$, which remains a uniform $`K`$-subset when they are fixed. We have thus proved

```math
\Pr[\text{some allowed advice is exact at length }d]
\le KT\,2^{-Ld}
  +2^{A+1}\frac{\binom{K+KT}{K}}{\binom{U}{K}}.
```

The first term is $O(2^{-(L-\theta-\rho)d})$. For the ratio use $`\binom{K+KT}{K}\le[e(1+T)]^K`$ and $\binom{U}{K}\ge(U/K)^K$. The base-two logarithm of the second term is at most

```math
A+1-K\bigl((1-\rho-\theta)d-O(1)\bigr).
```

Since $A=o(Kd)$, this is at most $-\tfrac12(1-\rho-\theta)dK$ for all sufficiently large $d$. Both failure probabilities are summable in $d$. Multiplying $T$ or $A$ by any fixed constant preserves both estimates.


<a id="records-sparseauxiliaryoracle--a-single-oracle-and-almost-everywhere-hardness"></a>

#### A single oracle and almost-everywhere hardness

Choose any fixed positive rational sequence $`\rho_i\downarrow0`$ with $`\rho_i\lt 1-\theta`$, and put $`\beta_i=\rho_i/2`$. Use independent slices for every pair $(i,d)$, with $`K_{i,d}=\lfloor 2^{\rho_i d}\rfloor`$. For example, encode a record by the concatenation $`1^i0\,1^d0\,x\,w`$, with $|x|=d$ and $|w|=Ld$. Use one common integer $L=2$ and no records at malformed addresses. Define $`B_i`$ by its holes at tag $i$.

For any fixed $i$ and fixed machine, condition on the answers at all other slices when bounding the success probability at $(i,d)$. The bound does not depend on those answers, so averaging gives the same unconditional estimate. The first Borel–Cantelli lemma now gives probability zero of success at infinitely many lengths. Independence of the machine's success events across lengths is unnecessary. Intersect the probability-one conclusions over all countably many tags, machines, and fixed integer slack factors. There is one oracle satisfying all of them. The same counting argument allows a machine description to vary by length if the description and advice together have a bounded binary encoding: group the clean successes by that complete encoding.

Finally, for any specified $`\rho\gt 0`$ choose $i$ with $`\rho_i\lt \rho`$. Then $`B_i`$ has at most $2^{\rho d}$ words of length $d$ and is hard at advice exponent $`\beta_i\lt \rho`$. Its uniform oracle verifier for the complement simply hardwires the tag $i$. This quantifies over arbitrarily small sparsity exponents without taking an uncountable intersection of probability-one events.

<a id="records-keyadviceandanchor"></a>

### 2.15  Uniform key advice and exact recovery from record consistency

Two facts locate the key-verification cost in the conditional record reduction. A graph-polynomial writer can find an unknown verifier advice table on $\log\log n+O(1)$ bits. On the other hand, enumerating that many bits of **proof** for each record already recovers the entire hard key, even on a hypergraph with a one-vertex cover.


<a id="records-keyadviceandanchor--finding-correct-advice-for-a-key-certifier"></a>

#### Finding correct advice for a key certifier

The round-4 certified-key hypothesis can be weakened as follows. Preserve its quantified lower bound $`K^{2^{Dk}}(f_k)\ge\delta 2^k`$, with the language allowed to depend on the fixed clock $D$, and require $f\in\mathrm E$. Suppose a fixed polynomial-time verifier $V(a,x,b,w)$ and constants $A,B$ have the following property. At each sufficiently large $k$, some advice $a$ of at most $Ak$ bits satisfies, simultaneously for all $`k`$-bit $x$ and both bits $b$,

```math
f(x)=b\quad\Longleftrightarrow\quad
\exists w,\ |w|\le Bk,\quad V(a,x,b,w)=1.
```

The advice may initially be arbitrary and nonuniform. The original hypothesis implies this condition with empty advice, since exhaustive search through its witnesses evaluates $f$ in $\mathrm E$.

**Uniformization.** Compute the truth table of $`f_k`$ using its fixed $\mathrm E$ algorithm. Enumerate every candidate advice and check the displayed equivalence for all inputs, bits, and witnesses. Choose the first advice that passes. If the bit evaluator runs in $2^{Ck}$ time, a direct running-time bound is $2^{(C+1)k}+2^{(A+B+1)k}\mathrm{poly}(k)$, up to constant factors from variable-length encodings. This is polynomial in the graph size because $k=\log(n\lambda)=O(\log n)$. The advice could, in particular, be the entire truth table of an unknown function on $`\lfloor\log_2 k\rfloor+O(1)`$ inputs.

Include the correct $`a_k`$ as an ordinary field of the compact OR statement and hardwire that value in the shared YES circuit. For arbitrary field values the NP relation is defined by the given verifier. For the stored field the raw-bit branch has exactly its intended semantics. The compression argument may store the same $O(k)$ bits and never search for them in its protected clock. The nondeterministic verifier in the extractor argument may perform the search, since its clock is chosen afterwards. In the sparse-auxiliary version the key algorithm and constants are fixed before the sparsity parameters. The resulting fixed polynomial running time remains admissible, or the sparse-language recognizer can include $`a_k`$ with the graph advice. Thus both conditional SAT reductions, including the public-setup variant, have the same uniform writer and the same scalar MCSP target under this weaker certified-key hypothesis.


<a id="records-keyadviceandanchor--exact-recovery-on-a-yes-hypergraph"></a>

#### Exact recovery on a YES hypergraph

Let $n\ge\tau\ge2$, $\lambda\ge1$, and $N=n\lambda=2^k$. Write an arbitrary raw key as $f(v,u)$ and take the actual amplified pad from the source's proof of its XOR lemma,

```math
H_v(u_1,\dots,u_t)=f(v,u_1)\oplus\cdots\oplus f(v,u_t).
```

Use a fixed set $A$ of $\tau-1$ vertices and edges $`A\cup\{v\}`$ for every $v\notin A$. Every vertex belongs to a known edge, and any one anchor in $A$ covers all edges. Fix an auxiliary word $y$ for which the auxiliary disjunct is false. Suppose a deterministic verifier $V$ of description length $a$ has this exact property on these edges: a proof of at most $q$ bits exists if and only if all endpoint decryptions agree. The verifier may otherwise have arbitrary behavior. [Hirahara and Ilango, proof of Lemma III.5 and §V-A](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

Store the $n$ baseline bits $`d_v=f(v,0)`$. Given an address $(v,u)$ and a proposed value $b$, choose the canonical incident edge just described. Give every $w\ne v$ the all-zero seed and set $`c_w=(t\bmod 2)d_w`$, so every such endpoint decrypts to zero. At $v$ take seed $(u,0,\ldots,0)$ and ciphertext $`c_v=b\oplus((t-1)\bmod 2)d_v`$. The decryption at $v$ is exactly $b\oplus f(v,u)$. Thus the resulting statement has an accepting proof **if and only if $`f(v,u)=b`$**. This uses a single header and works for either parity of $t$.

For fixed $\tau,t$, a compact $y$ of $O(k)$ bits, $q=O(k)$, and verification time $\mathrm{poly}(k)$, this gives two bounds in the ordinary multitape description model:

- A nondeterministic bit-graph recognizer uses $n+a+O(k)$ description and advice bits. Reading the needed row anchors and checking one guessed proof costs $n\mathrm{poly}(k)+\mathrm{poly}(k)$ steps. The verifier is fixed in the uniform applications.
- Deterministically try all proofs with $b=1$. With $n+a+O(k)$ description bits, the running time is $T(k)=(n+2^q)\mathrm{poly}(k)$, allowing the usual logarithmic simulation overhead. For a different universal-machine convention, apply that machine's fixed simulation overhead to the displayed time.

In particular $`K^{T(k)}(f_k)\le n+a+O(k)`$ with $a$ fixed or polynomial in $k$, where the delimiter for the description costs $O(\log(a+2))$ bits. For a fixed verifier and $n=o(N)$, a protected clock $2^{Dk}$ with $`D\gt 1`$ and lower bound $\delta N$ forces $q\ge Dk-O(\log k)$ under the stated time convention. Proofs of $O(\log k)$ bits already give a contradiction for any such fixed clock. The round-4 assumptions permit the constant in their linear proof bound to depend on the chosen hard language and clock.

The kernel-checked theorem `RecordAnchor.keyBit_iff_existsProof` proves the displayed bit-graph equivalence on this star. It takes exactness of the verifier and the baseline values as hypotheses. The seed has length $t\ge1$, and the Lean proof includes even and odd XOR parity. The advice and time estimates above are paper deductions from that equivalence. [Lean source](../../sources/rounds-4-7.md#src-round5-records-anchorrecovery-lean)

There is also a direct obstruction to using the same table for both round-4 hardness roles. Suppose $`W_k`$ has the nondeterministic bit-graph lower bound $N^\beta$ at a clock $N^D$ with $D\ge1$. Use $n=N^{1/(b+1)}$ along the arities $`k=(b+1)\log_2 n`$ and choose fixed $b$ so $1/(b+1)\lt \beta$. A fixed compact, perfectly complete and sound OR verifier for the XOR-amplified rows of $`W_k`$ would give the preceding nondeterministic recognizer with $n+O(k)=o(N^\beta)$ description bits and running time below $N^D$. This contradicts the stipulated almost-everywhere hardness on an infinite subsequence. The verifier obstruction concerns exact consistency for a false auxiliary word. The public-setup argument with average completeness has a different guarantee.

<a id="records-shortsetuparguments"></a>

### 2.16  Removing perfect soundness and completeness from short records

The two conditional SAT-to-MCSP reductions in the round-4 record notes also work with a witness-indistinguishable **argument** in a short public random string. A deterministic table writer can identify every setup that admits a false proof. A small circuit for a YES input can store the resulting setup-validity table. The other hardness hypotheses and the linear proof-length requirement retain their role. The construction below transfers the specific conditional reductions. It gives no unconditional NP-hardness result. [Hirahara and Ilango, Definition III.1 and §V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)


<a id="records-shortsetuparguments--parameters-and-proof-primitive"></a>

#### Parameters and proof primitive

Use the round-4 notation $N=n\lambda=2^k$ with fixed hyperedge arity $\tau$. A record header $x$, an auxiliary word $y$, and their compact NP statement $z$ have $O(k)$ bits. The two branches certify that $y$ is an auxiliary YES word, or that the header decryptions agree. The key and auxiliary hypotheses let the writer decide the truth of every such statement in $2^{O(k)}$ deterministic time. There are $2^{O(k)}$ statements at this graph size.

Suppose the prover and deterministic verifier use a fresh uniform **public** string $R$ of length $r\le(1-\eta)k$ for a fixed $`\eta\gt 0`$. Both algorithms are uniform and take polynomial time in the compact lengths. The fixed-length proof has $q=O(k)$ bits. The public parameters determine the format and lengths uniformly at each arity, independently of the graph and the honest sample. The verifier sees the same public string as the prover. The following three properties suffice at all sufficiently large arities.

1. For each fixed true statement and each valid witness, honest proving succeeds with probability at least $0.995$, over the public string and fresh prover coins.
2. After receiving the public string, every nonuniform circuit of size $`c2^r(r+|z|_{\max}+q+1)`$ for a sufficiently large absolute constant $c$ produces a false statement and an accepted proof with probability at most $0.005$. Statements have the compact format at this arity. The adversary may choose the statement after seeing the public string.
3. For each fixed true statement and pair of valid witnesses, the distributions of $(R,\pi)$ on honest random public strings differ in acceptance probability by at most $0.01$ for every test at the size used in the round-4 witness switch. The public string is independent of the honest header. An exponential security guarantee at a sufficiently large linear multiple of $k$ supplies that test bound.

These are quantitative conditions on the compact relation. Common-reference-string arguments with adaptive soundness form a classical model. Applying a particular construction here requires checking its setup length, proof length, security, and how its public string is sampled. [Groth, Ostrovsky, and Sahai, EUROCRYPT 2006](https://iacr.org/archive/eurocrypt2006/40040342/40040342.pdf)


<a id="records-shortsetuparguments--certifying-a-setup-and-evaluating-a-row"></a>

#### Certifying a setup and evaluating a row

Call a string $R$ bad if **some** false statement has an accepting proof under $R$. For each bad string, choose one false statement and one such proof. A nonuniform circuit tests equality to each stored string and emits its stored pair when it matches. Its size is at most $`c2^r(r+|z|_{\max}+q+1)`$. Its success probability is exactly the fraction of bad strings if a fixed failure output is used on other strings, or is at least that fraction with an arbitrary default. Adaptive soundness implies $`\Pr[R\text{ bad}]\le0.005`$.

The writer exhaustively enumerates setups, statements, and proofs and decides the truth of each statement. When using the short key advice from the companion note, it first finds the actual correct $`a_k`$ and enumerates the statement slice with that field fixed. The adaptive forger can hardwire this field too. This computes the exact bad-set bitmap in $2^{O(k)}=\mathrm{poly}(n)$ time. No security test is run. In a row indexed by $(R,x,\pi)$, return zero for a bad setup, a malformed header, a nonedge, or verifier rejection. Otherwise return the first endpoint's decrypted bit, as in the original construction. For a retained auxiliary NO word, any accepted proof under a good setup guarantees genuine consistency. The original small-cover circuit therefore works, with one extra bitmap lookup of $O(2^r)=o(N/(\tau k))$ full-basis gates. The bitmap is shared across all auxiliary words and all edges.


<a id="records-shortsetuparguments--soundness-of-the-reduction"></a>

#### Soundness of the reduction

On a NO graph and an auxiliary YES word, a program succeeding on honest records with probability at least $0.9$ on every edge still gives the original hybrid contradiction. Fix the honest header, its message, its canonical consistency witness, and a fixed auxiliary witness before drawing the public string. A nonuniform test may hardwire these values and the program and compare the program's output on the fresh public string and proof to the fixed message. Witness indistinguishability applies separately for each such choice. Averaging over those choices gives success at least $0.89$ after the switch. At the end of the hybrid the fair message is independent of the inputs, so success is $0.5$. Across $\tau$ pad changes, the resulting prediction advantage on some endpoint is at least $`0.39/\tau\gt 1/(5\tau)`$ by the source's Lemma III.3. Evaluating the fixed prover from its witnesses and fixed coins retains the round-4 clock and advice bounds. Each honest sample uses a fresh public string, including in the tester before its final coin fixing.

If a program computes the entire modified scalar table exactly, it succeeds on each edge's honest samples with probability at least $1-0.005-0.005=0.99$. The two losses are a bad setup and an honestly generated proof that fails to verify. This bound holds for each fixed auxiliary word, regardless of its status.

In the demi-bit version, take the original independent samples per edge and test for observed success at least $0.95$. For each image word and each short program there is an edge with success below $0.9$. For each word having an exact short program, choose one such program, whose success is at least $0.99$ on every edge. Chernoff bounds control both errors simultaneously. With $`O(u_0+d+\log(|E|+2))`$ samples per edge and a sufficiently large absolute constant, a union bound covers all the words, short programs, and edges. Thus a single fixing gives both one-sided properties of the nondeterministic density tester. Its honest proving algorithm needs no bad-set bitmap. The verifier used separately to check full-table agreement in the hitting argument may compute the bitmap in polynomial graph time.

In the sparse-auxiliary version, approximate each fixed candidate circuit's honest success on each edge by averaging over the Impagliazzo–Wigderson seeds with distinguishing error below $0.01$. Use the same acceptance threshold $0.95$. An exact circuit is accepted on every edge, and each forbidden candidate has an edge where it fails. The hypothetical sparse-language recognizer only constructs honest arguments and compares the candidate's output with the sampled bit. It does not compute the bitmap. This keeps its original exponent independent of the later sparse-language parameters. [Impagliazzo and Wigderson, STOC 1997](https://doi.org/10.1145/258533.258590)

Both constructions write one ordinary total scalar truth table and retain the constant-factor gap. The proof coordinate now contains both the public string and the argument, still $O(k)$ bits.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 4 · [Page 4 →](page-4.md)

<!-- navigation:end -->
