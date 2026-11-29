<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Background: the earlier monograph and the formal circuit model, page 5](../01-foundations/page-5.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 4 · [Page 2 →](page-2.md)

<!-- navigation:end -->

<a id="records"></a>

# Part 2. A conditional reduction to one ordinary MCSP instance

The first proof gives the complete construction from four quantified assumptions. The next proofs change the hypotheses or the auxiliary information available to the writer. The conditional theorem supplies a total polynomial-length table and a single ordinary size test.

- [A conditional deterministic polynomial-time reduction to one ordinary MCSP instance](#records-conditional-reduction)
- [One-sided certificates suffice for the ordinary one-query record reduction](#records-one-sided-keys)
- [A two-sided randomized evaluator suffices for the record key](#records-randomizedcertifiedkeys)
- [A single accepting computation for the hitting-word contradiction](#records-uniquehittingwitness)
- [What a full auxiliary address reveals on the record tables](page-2.md#records-imagecompletions)
- [Recovering a vertex cover from a seed-dependent accessible record slice](page-2.md#records-seeddependentslices)
- [One short seed for every source input of a length](page-2.md#records-globalseed)
- [A size–error limit for nondeterministic demi-bits](page-2.md#records-demi-bit-limit)
- [One explicit MCSP query with polynomial advice](page-2.md#records-onequery)
- [Sampling one Hirahara–Ilango query from a demi-bit](page-2.md#records-rangesampler)
- [Uniformly sampling circuit-restriction keys](page-3.md#records-uniformkeys)
- [Formula length and the number of advice words](page-3.md#records-advicetradeoff)
- [A second conditional route using a low-density coNP language](page-3.md#records-fewauxiliarystatements)
- [Sparse coNP languages, census advice, and an oracle separation](page-3.md#records-sparseauxiliaryoracle)
- [Uniform key advice and exact recovery from record consistency](page-3.md#records-keyadviceandanchor)
- [Removing perfect soundness and completeness from short records](page-3.md#records-shortsetuparguments)
- [Graph-specific choices in the ordinary scalar record construction](page-4.md#records-finitelists)
- [Matched degree sequences across the hypergraph cover gap](page-4.md#records-matcheddensity)
- [The actual record tables resist graph-specific template selection](page-4.md#records-templateseparation)
- [Exact rates for local record recovery and cover recovery](page-4.md#records-correlatedrecordcapacity)
- [Rounding public weighted term lists in the encrypted-record argument](page-4.md#records-publiclistrounding)

<a id="records-conditional-reduction"></a>

### 2.1  A conditional deterministic polynomial-time reduction to one ordinary MCSP instance

This is the baseline proof with two-sided key certificates. The one-sided variant replaces its first hypothesis and updates both the gate and description budgets. The other three hypotheses are specified below. [One-sided improvement](#records-one-sided-keys)

The following strengthens four hypotheses to give a deterministic polynomial-time many-one reduction from SAT to explicitly written, ordinary, total, single-output MCSP. Two quantitative assumptions concern independently specified truth tables with bounded-time incompressibility. One supplies locally certifiable keys. The other supplies a short list that hits a hard record table on every NO hypergraph. The two tables serve different purposes and have different oracle hardness requirements. The hypotheses have not been proved. In particular this result does not settle the unconditional question.


<a id="records-conditional-reduction--quantitative-hypotheses"></a>

#### Quantitative hypotheses

Use $\mathrm{K}^{T,O}(Z)$ for the minimum plain description of a deterministic program that, on any supplied address, returns the corresponding bit of $Z$ in at most $T$ steps with oracle $O$. Time includes reading its description and forming queries under a fixed efficient machine convention. An oracle-free superscript omits $O$. Use the ordinary explicitly encoded Boolean satisfiability language $\mathrm{SAT}$ for the optional deterministic-oracle version of the list argument. Its main version uses an oracle-free nondeterministic machine. In the latter model a program and its read-only advice are both charged to description length, its running time bounds every computation path, and it accepts precisely when at least one path accepts. Use base-two logarithms.

1. There is $`\delta_f\gt 0`$ such that for every fixed clock exponent $D$ there is a language $f$ with $`\mathrm{K}^{2^{Dm}}(f_m)\ge\delta_f2^m`$ at all sufficiently large lengths $m$. For this same $f$ there is a fixed uniform polynomial-time predicate for certifying either value $f(x)=b$, with a certificate of length at most $`a_f m`$ on every $`m`$-bit input and with the usual exact completeness and soundness. Here $`f_m`$ is the truth table at length $m$. In particular exhaustive certificate search computes $f$ uniformly in time $2^{O(m)}$. The language and $`a_f`$ may depend on $D$.

2. There is a constant $0\lt \beta\le1$ such that, for every fixed exponent $D$, there is $W\in\mathrm E=\mathrm{DTIME}(2^{O(m)})$ with the following property at every sufficiently large length $m$. Its bit graph $`\{(x,b): |x|=m,\ b=W(x)\}`$ cannot be recognized in nondeterministic time $2^{Dm}$ by a program plus advice of total length less than $2^{\beta m}$. The language and its deterministic evaluation exponent may depend on $D$. The usual nondeterministic decision lower bound for $W$ at those parameters is also sufficient, since a short bit-graph recognizer gives a short recognizer for $W$ by fixing $b=1$. Alternatively one may assume the deterministic SAT-oracle description lower bound $`\mathrm{K}^{2^{Dm},\mathrm{SAT}}(W_m)\ge2^{\beta m}`$ with the same outer quantifiers. We give both recovery arguments. No verifier for bits of $`W_m`$ is required of the writer.

3. There is a uniform polynomial-time one-bit demi-bit $`g_d:\{0,1\}^d\to\{0,1\}^{d+1}`$ with an exponential security bound. For some fixed $`\alpha\gt 0`$, every nondeterministic circuit of size at most $2^{\alpha d}$ that rejects the entire image accepts at most a $2^{-\alpha d}$ fraction of the uniform $`(d+1)`$-bit strings at each sufficiently large $d$. Constant slack in the exponent is immaterial. This is a quantitative strengthening of nondeterministic demi-hardness. See [Tzameret and Zhang, ITCS 2024](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.95/LIPIcs.ITCS.2024.95.pdf).

4. For each fixed uniform polynomial-time binary relation with witness length at most a constant times statement length there is a uniform, plain-model, noninteractive proof system with perfect completeness and perfect soundness. The prover and verifier take polynomial time. At security parameter $p$, the proof length is $O(|x|+p)$ for this relation, and on a fixed true statement $x$ the proof distributions for any two valid witnesses differ in any $`2^{\sigma p}`$-gate test by at most $1/100$, for some $`\sigma\gt 0`$ of the relation and sufficiently large $p$ with $p\ge |x|$. A fixed length including unambiguous delimiters and padding can be used. This assumption is needed only for the one compact OR relation defined below. The proof randomness may have polynomial length. The linear bound is in the compact statement and security parameter, and is a substantive additional hypothesis beyond the published polynomial proof length.

The $`D`$-quantifiers in the first two hypotheses allow a higher deterministic evaluation exponent than the clock protected in each application. The fixed language in either application is not required to be hard against its own full computation time. These are direct bounded-description hypotheses. No implication from the circuit lower bounds in Hirahara–Ilango's published theorem to these hypotheses is asserted.


<a id="records-conditional-reduction--conditional-theorem"></a>

##### Conditional theorem

Under the four hypotheses, for every fixed $h\ge1$ there is a uniform deterministic polynomial-time many-one reduction from SAT to ordinary explicit scalar MCSP, sending YES to size at most $s$ and NO to size greater than $hs$. No statistical inference or oracle queries are performed by this reduction.


<a id="records-conditional-reduction--the-edge-tests"></a>

#### The edge tests

Use the gap problem for $`\tau`$-uniform vertex cover in [Hirahara and Ilango, Theorem III.6 and Section V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf). Its YES cover has at most $\gamma n/\tau$ vertices and every NO cover has at least $n(1-\gamma/\tau)$ vertices for an absolute $\gamma$ and sufficiently large fixed $\tau$. One can arrange that $n$ is a power of two. From a graph on $u$ vertices, choose a power of two $`n\in[u^2,2u^2)`$, take $`\lfloor n/u\rfloor`$ disjoint copies and fill with isolates. The unused fraction is at most $`u/n`$. Enlarge $`\gamma`$ by one for sufficiently large inputs. Finite exceptional graph sizes can be settled directly.

Choose a fixed integer $b$ sufficiently large and let $\lambda=n^b$, $N=n\lambda$, and $k=\log N$. View $`f_k`$ as an $`n`$-by-$`\lambda`$ array. Amplify each vertex's row by the XOR amplifier of HI Lemma III.5 at accuracy $1/(5\tau)$, obtaining $H(v,r)$ for $`r\in[\lambda']`$, where $\lambda'=\lambda^{O(\tau^2)}$. Each such bit is an XOR of a fixed $O(\tau^2)$ raw cells at uniformly computable coordinates. For an edge header $`x=(e,(r_v,c_v)_{v\in e})`$, define consistency to mean that all $`c_v\oplus H(v,r_v)`$ are equal. Put $d=Ck$, rounded to an integer, for a sufficiently large constant $C$.

Use the compact relation on statements $(n,y,x)$ that accepts certificates for either of the following facts.

- $`y=g_d(w)`$ for a $`d`$-bit $w$.
- The header is consistent, as shown by certificates for the actual raw key bits used at its endpoints.

The edge format, lengths and coordinates can be checked in polynomial time in the compact string length. Graph membership is checked separately in the output circuit. The second witness consists of $O(\tau^3)$ raw-bit values and their certificates from hypothesis 1. Both witness types have length $O(k)$ for the fixed constants. No large graph, advice table, or expanded SAT encoding occurs in this statement. Choose $p=C'k$ large enough to apply hypothesis 4 to the tests below. Both the header and the fixed-length proof $\pi$ have $O(k)$ bits.

Define $`F_{y,E}(x,\pi)=0`$ on bad syntax, a nonedge, or rejection of this proof. Otherwise return $`c_w\oplus H(w,r_w)`$ at the first vertex $w$ of the ordered edge. The underlying table is uniform polynomial-time writable. The writer computes $`f_k`$ by exhaustive searches using hypothesis 1 and verifies every indexed proof. It does not search for a proof on behalf of an address.

If $y$ is outside the range and $E$ is YES, acceptance guarantees consistency by perfect soundness. A circuit selects a covered endpoint and decrypts there instead. For a fixed small cover, its edge parser, membership test, endpoint router and raw-key memory are independent of $y$. The shared verifier may read $y$ on wires. Here is explicit accounting for the simultaneous lookups in HI Lemma V.2. Pad the cover-index dimension to the least power of two $`a_U\ge\max(1,\lceil\gamma n/\tau\rceil)`$. The raw memory has $`L=a_U\lambda`$ cells and $`m_U=\log L\ge\log\lambda\ge k/2`$ address bits. The $`q_\tau=O(\tau^2)`$ requested raw coordinates are nonadaptive. At each fixed $\tau$, this constant multiplicity eventually satisfies the hypothesis of HI Theorem III.7 (Uhlig) as $`m_U\longrightarrow\infty`$. That theorem gives at most $`2L/m_U`$ gates for all $`q_\tau`$ reads together. Since $`a_U\le 2(\gamma n/\tau+1)`$, this is at most $(8\gamma+o(1))N/(\tau k)$. The vertex-coordinate map can route an edge directly to its selected covered endpoint and padded memory index: compare with every listed edge and combine its designated output coordinates, using $`O_\tau(n^\tau k^2)`$ gates including the membership test. The verifier and coordinate arithmetic have $\mathrm{poly}(k)$ gates. With $`b+1\gt \tau`$, these charges are $o(N/(\tau k))$. A common computable upper bound is
```math
S=C_s\frac{N}{\tau k}
```
rounded up. One may take the fixed integer $`C_s=16\lceil\gamma+1\rceil`$, after enlarging the source's $\gamma$ for padding as above. The final cutoff will also allow the auxiliary word lookup.


<a id="records-conditional-reduction--testers-for-a-no-graph"></a>

##### Testers for a NO graph

Use a fixed universal clock $`t=N^{a_0}`$ sufficient to evaluate all ordinary circuit descriptions of size $O(N)$ on the displayed addresses. With $\tau$ sufficiently large choose $`u_0=\lfloor\delta_f N/3\rfloor`$ so that every circuit with at most $2hS$ gates has a $`t`$-time program of fewer than $`u_0`$ bits. An ordinary gate list requires $O((s+1)\log(s+k+2))$ bits. For an honest test on edge $e$, sample independent $`r_v`$ and a fair bit $\beta$, set $`c_v=\beta\oplus H(v,r_v)`$, and generate the NIWI using lexicographically chosen certificates for these raw bits. Test whether a proposed program recovers $\beta$.

For every $y$ in the image, on a NO graph no program shorter than $`u_0`$ has success at least $0.9$ on every edge. Here is the specific use of the HI V.5 proof. Fix a preimage witness for $y$. On an honest header both witness types are valid, so changing to this witness changes the success test by at most $1/100$. The test of running a fixed $`t`$-time program, together with its description and the fixed header, has at most $\mathrm{poly}(N)$ gates. A sufficiently large $C'$ suffices. With the preimage witness, the prover continues to work when the pads at the endpoints are successively replaced by independent fair bits. At the last hybrid the target bit is independent of all program inputs, giving success $1/2$. The $\tau$ hybrid changes and HI Lemma III.3 therefore give, on each edge, some endpoint whose amplified row is predictable with advantage greater than $1/(5\tau)$. The predictor uses the proposed program and hardwires the other endpoints' values, the preimage witness, and prover coins. There are only $\mathrm{poly}(k)$ extra bits per predictor at fixed $\tau$. HI Lemma III.5 recovers that endpoint's raw row to accuracy at least $1-1/\tau$, with another $\mathrm{poly}(k)$ description overhead. These endpoints cover every edge, so at most $\gamma n/\tau$ rows fail to have the stated short approximate program. Give those rows literally and repair the other rows by recording their error positions in at most $`\lambda h_2(1/\tau)+O(\log\lambda)`$ bits per row. Polynomial-time decoding of ranks of error sets follows from integer binomial arithmetic. The resulting exact description has length at most
```math
u_0+\big(\gamma/\tau+h_2(1/\tau)\big)N+n\,\mathrm{poly}(k).
```
Choose $\tau$ so that $`\gamma/\tau+h_2(1/\tau)\lt \delta_f/3`$, as well as the gate-list requirement above. For sufficiently large $n$ this contradicts hypothesis 1. To audit the clock, first use a universal polynomial $`t=N^{a_0}`$ for gate-list evaluation. With unit-cost calls to the guessed program $A$, each predictor and each amplified-row reconstruction uses only $\mathrm{poly}(k)$ steps and oracle calls: substitute this predictor into the uniform reconstruction time $\mathrm{poly}(t'\log(\lambda)/\epsilon)$ of HI Lemma III.5, where its relative predictor time $t'$ is $\mathrm{poly}(k)$ and $\epsilon=1/(5\tau)$ is fixed. The hardwired prover coins, auxiliary witness and the evaluation of the fixed prover enter only in that polynomial in $k$. Simulating each call to $A$ for at most $`N^{a_0}`$ steps now uses a fixed universal simulation polynomial. Accessing the row advice and correction data takes a scan of at most $O(N)$ description bits followed by ordinary combinatorial unranking for strings of length at most $N$. For example Pascal's triangle of entries of at most $N+1$ bits has polynomial total length, and constructing, scanning and subtracting its entries uses one fixed polynomial in $N$. None of these scanning or simulation exponents depends on $f$, its certificate-length constant, the NIWI prover, or the future clock for $W$. For each fixed relation and $\tau$, every resulting $\mathrm{poly}(k)$ factor is eventually at most $N$. Take $`D_f`$ larger than the fixed combined simulation and unranking exponents before choosing the language of hypothesis 1. This clock evaluates a predictor using its fixed prover coins and the preimage witness; it never enumerates all $`O(k)`$-bit proofs.

Choose $`m_0=O(u_0+d+\log(|E|+2))`$ independent honest samples per edge. There is a single string of sample coins $z$ such that the following nondeterministic circuit $`D_{E,z}`$ rejects the whole range of $`g_d`$. On $y$, guess a $`t`$-time program with fewer than $`u_0`$ bits and accept if observed success is at least $0.95$ on each edge. Reuse the coins as $y$ varies, generating honest consistency proofs for this particular $y$. For each image point and each program, the preceding result supplies an edge with success below $0.9$. A Chernoff bound and a union bound over at most $`2^{u_0+d+1}|E|`$ choices give a simultaneous coin fixing. For every $y$ whose $`F_{y,E}`$ has a $`t`$-time program of fewer than $`u_0`$ bits, $`D_{E,z}`$ accepts for *every* coin string. Perfect completeness makes the sampled labels exact. These are precisely the two one-sided properties needed from HI V.3.

The circuit size and coin length here are polynomial in $N$ with fixed exponent. The underlying graph, raw-bit witnesses and tested headers can be built into the tester, and honest proving in the short statement takes $\mathrm{poly}(k)$ time. Increasing $C$ in $d=Ck$ makes this polynomial smaller than $2^{\alpha d}$, without increasing its exponent in $N$. The relation and prover may be taken on variable lengths, with $n,x,y$ parsed as data, so increasing the constant in the input length does not change their running-time exponents. We fix $C'$ after $C$. Consequently, with a successful coin fixing, all nonimage words whose scalar table has a circuit of size at most $2hS$ must be accepted by $`D_{E,z}`$. The set
```math
A_E=\mathrm{range}(g_d)\ \cup\ \{y:\mathrm{CC}(F_{y,E})\le 2hS\}
```
has density at most $1/2+2^{-\alpha d}\lt 3/4$ at all sufficiently large lengths.


<a id="records-conditional-reduction--finding-a-hitting-list-without-advice"></a>

#### Finding a hitting list without advice

Choose a fixed rational $0\lt \eta\lt \beta$ (one may use $\beta/2$ if rational), and an integer $a$ with $`a\eta\gt \tau+2`$. Let $R=2^\ell$ be a power of two between $n^a$ and $2n^a$, and let $`V=W_\ell`$ be the $`R`$-bit truth table of hypothesis 2 at a clock chosen below. Put $`k_0=\lceil R^\eta\rceil`$. Theorem 1.5 of [Guruswami, Umans and Vadhan, revised ECCC report, proved as Theorem 4.19](https://eccc.weizmann.ac.il/report/2006/134/revision/1/download/), applies for all source lengths and min-entropies. Take its fixed loss parameter $1/2$ and error $1/8$. Its seed length is $O(\log R+\log 8)=O(\log R)$ and its output has at least $`k_0/2`$ bits. Truncate to the first $d+1$ bits, which exist on sufficiently large inputs because $R^\eta$ grows polynomially in $n$ whereas $d=C\log N$. The seed exponent is independent of the sublinear min-entropy and of the constant multiplying $\log n$ in $d$. Enumerate the polynomial-size list $\mathrm{Ext}(V,i)$ over all seeds $i$. Test whether each listed word is in $`\mathrm{range}(g_d)`$ by computing $`g_d`$ on all $2^d$ inputs. Discard all image words. These operations use ordinary deterministic polynomial time. Use $\lambda=n^b$ with $b$ large enough that storing the entire filtered list of words, its length, and elementary lookup gates costs $o(N/(\tau k))$. This is possible since the number of seeds is $R^{O(1)}$ and each word has $O(\log n)$ bits.


<a id="records-conditional-reduction--hitting-lemma"></a>

##### Hitting lemma

For every sufficiently large NO graph $E$, some listed nonimage has a full proof-coordinate table $`F_{y,E}`$ of circuit size greater than $2hS$.

**Proof.**

Membership in $`A_E`$ has a uniform polynomial-time NP verifier given $n,E$. An image word has its $`d`$-bit preimage as a certificate. For the other branch guess a circuit within the stated cap and evaluate it against every row of $`F_{y,E}`$. There are polynomially many rows because the entire proof coordinate has logarithmic length, and the raw keys can be computed in polynomial graph time by exhaustive searches using hypothesis 1. This verifier can be more expensive than the density tester. The small nonuniform fixed-coin tester is used only to bound the density of $`A_E`$ and is never needed by the compressor.

Let $\mathcal X$ be the set of $`R`$-bit strings $X$ for which every $\mathrm{Ext}(X,i)$ lies in $`A_E`$. If $`|\mathcal X|\ge2^{k_0}`$, take $X$ uniform on $\mathcal X$. The truncated extractor output is supported on $`A_E`$, contradicting its error bound and the latter's density below $3/4$. Thus $`|\mathcal X|\lt 2^{k_0}`$. Given $E,n$, membership in $\mathcal X$ has a polynomial-time nondeterministic verifier. It guesses one $`A_E`$ certificate for each of the polynomially many seeds. This verifier can be used in ordinary SAT queries.

If $V\in\mathcal X$, it has a short addresswise description. Regarding candidate strings as integers in $`[0,2^R)`$, the product of $`|V-X|`$ over $`X\in\mathcal X\setminus\{V\}`$ has bit length at most $`R|\mathcal X|+1`$. It has at most that many distinct prime divisors. By the elementary lower bound $`\pi(u)=\Omega(u/\log u)`$ for the number of primes up to $`u`$, there is a prime outside those divisors of bit length at most $`k_0+O(\log R)`$, including the singleton case. Store that prime and the residue of $`V`$ modulo it. This isolates $`V`$ from all other members of $`\mathcal X`$. Supply $`E,n`$, the prime, and its residue as advice to a fixed oracle-free nondeterministic machine. On an address $`x\in\{0,1\}^{\ell}`$ and proposed bit $`b_*`$, it guesses an $`R`$-bit $`X`$ and a certificate for each of its extracted words to belong to $`A_E`$. It accepts only if all certificates verify, $`X`$ has the required residue, and $`X[x]=b_*`$. When $`b_*=V[x]`$ there is an accepting branch because $V\in\mathcal X$. Every accepting branch recovers the same $X=V$ by isolation, so no wrong bit can be accepted. Certifying witnesses need not be unique. All guesses, comparisons and deterministic checking take a fixed polynomial in $n,N,R,2^d$ on every path. Encoding the graph uses $O(n^\tau\log n)=o(R^\eta)$ bits, since $`a\eta\gt \tau+2`$. Including both integers, their binary lengths and the fixed program gives description length
```math
2k_0+O(\log R)+O(n^\tau\log n)=o(R^\beta).
```
Under the alternative deterministic SAT-oracle assumption, use precisely the same advice and verifier. Recover $V$ by asking whether a candidate prefix has an extension in $\mathcal X$ with the specified residue. These are NP questions and successive correct prefixes recover the requested bit. This deterministic prefix algorithm also fits a fixed polynomial in $n,N,R,2^d$ including the polynomial-time reductions to the single fixed SAT language. Choose $`D_W`$ large enough to bound the applicable procedure by $`R^{D_W}`$. Either form of hypothesis 2 at this clock contradicts the resulting short description. Hence $V\notin\mathcal X$ and some extracted word is outside $`A_E`$. By the definition of $`A_E`$ this word is a nonimage whose scalar table has no circuit at size $2hS$.


<a id="records-conditional-reduction--completion-of-the-reduction"></a>

##### Completion of the reduction

If the filtered list is empty output a fixed small YES table. The lemma rules this out on large NO inputs. Otherwise, index the filtered words using a padded power-of-two list, repeating the first retained entry on padding. Output the full ordinary scalar table
```math
U(j,x,\pi)=F_{y_j,E}(x,\pi)
```
with cutoff $s=2S$. The address length, including $j$, all edge tests and the entire native NIWI proof, is $O(\log n)$. Each row is evaluated by the deterministic writer described above. On YES every selected $`y_j`$ is a nonimage, and one cover circuit plus one list lookup works at all addresses with at most $2S$ gates. On NO the hard slice in the hitting lemma is obtained by fixing the list index, so $`\mathrm{CC}(U)\gt 2hS=hs`$. Finitely many smaller sizes can be decided exhaustively. This proves the conditional theorem.

The constants can be fixed in the following order. Specify the universal gate-list simulation and raw reconstruction clock. Choose the certified hard language at that clock, then $\tau$ for both the reconstruction error and the desired gate gap. Choose $\eta\lt \beta$ from the second hardness exponent, $a$ for graph description length, and the extractor's seed exponent. Next choose $b$ for routing and storing the extracted words. The compact relation checks supplied lengths and the fixed key and demi-bit algorithms. Take the auxiliary length and security multipliers large enough for the tester and the witness change, respectively. Finally choose the second clock for the specified nondeterministic verifier or SAT-oracle compressor, and take its hard language. This language's deterministic evaluation time may exceed that final clock and still be polynomial in the graph size. The argument replaces the quasipolynomial proof coordinate and advised formula list using explicit extra hypotheses. The four hypotheses, especially the two time-separated incompressibility statements and linear-size perfect plain-model proofs, are not known consequences of the three assumptions of the published result.

<a id="records-one-sided-keys"></a>

### 2.2  One-sided certificates suffice for the ordinary one-query record reduction

The deterministic, polynomial-time, single-query SAT reduction in the conditional reduction in this package still works when **only the 1-bits of the hard key have short certificates**. More generally, the key evaluator can use a fixed number of adaptive one-sided queries. The output is a completely written truth table of one Boolean function, with all sixteen ordinary binary gates available to the synthesizer. Each fixed multiplicative gap is preserved.

This is a quantitative specialization of Hirahara and Ilango's bucket counts for simulating a SAT-oracle circuit. Their Proposition IV.2 gives local data of size polynomial in the original circuit and bucket size. Here constant-size buckets and shared lookup circuits bring the new witness down to $O(k)$ bits while charging an arbitrarily small constant fraction of the raw key to the soundness decoder. These are the two bounds needed when the final truth table must have polynomial length. [Hirahara and Ilango, Proposition IV.2, Theorem III.7, and Section V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

The four assumptions, full table definition and hitting-list proof appear in the [baseline reduction](#records-conditional-reduction).


<a id="records-one-sided-keys--exact-hypothesis-and-claim"></a>

#### Exact hypothesis and claim

Write $N=2^k=n\lambda$ for the number of raw key bits. Retain the hitting-word, demi-bit and short witness-indistinguishable proof assumptions H2, H3 and H4 of the baseline reduction. Apply H4 to the compact relation specified below. Replace H1 with the following condition.

There is $`\delta\gt 0`$ such that, for every required fixed clock exponent $D$, there is a language $f$ satisfying $`K^{N^D}(f_k)\ge\delta N`$ at every sufficiently large $k$. Its membership condition has a uniform polynomial-time verifier $V(x,w)$ with $|w|\le Ak$ such that $f(x)=1$ exactly when an accepting witness exists. The verifier and constant $A$ may depend on $D$. Exhaustive witness search computes $f$ in deterministic time $2^{O(k)}$. If only the 0-bits are certifiable, complement the key, allowing the constant description overhead and a slightly smaller hardness rate.

The broader hypothesis allows a fixed uniform deterministic polynomial-time machine $M$ to compute the bit using at most $r$ adaptive yes/no queries for a fixed constant $r$. The queried relation has a uniform polynomial-time witness checker. For queries on an actual computation on a $`k`$-bit input, every true query has an accepting witness of length at most $Ak$, and false queries never do. Equivalently one may work with truncated witness search on every hypothetical path. The query strings may be longer than $k$ as long as their lengths are polynomial in $k$. The one-sided hypothesis is the case $r=1$ with the query answer as the output. The original two-sided H1 implies this new condition. No separation of complexity classes is assumed in describing the weakening.

**Conditional theorem.** With this replacement, for every fixed $h\ge1$ a uniform deterministic polynomial-time writer maps SAT to an ordinary scalar MCSP instance $(T,s)$ with $C(T)\le s$ on YES and $`C(T)\gt hs`$ on NO. The independent hardness assumptions and the linear-length witness-indistinguishable proof assumption remain open. The same key replacement applies to the sparse-auxiliary alternative wherever its certified key is used.


<a id="records-one-sided-keys--a-local-certificate-for-either-answer"></a>

#### A local certificate for either answer

First consider one-sided membership. Partition the $N$ addresses into blocks of $B=2^b$ consecutive addresses for a large **fixed** integer $b$. For a block $P$ store the true number $`c_P`$ of its 1-bits. Given this count, an honest certificate lists $`c_P`$ distinct addresses in the block and supplies a 1-witness for each. The verifier checks the list and returns the indicator that the requested address occurs. Every verified list is a subset of the actual positive addresses and has their full cardinality. It is therefore exact, also when the block is empty or full. The witness costs $O(B(Ak+b))=O(k)$ bits, with its actual fixed coefficient retained.

For bounded adaptivity, pad to exactly $r$ answer positions using forced zeros after termination. Call a transcript feasible when it agrees with the simulated computation, has a valid short witness for every declared 1, and has zero bits in padding positions. Declared zeros need no proof. The actual transcript is feasible. Every other feasible transcript is smaller in lexicographic order: at the first differing query it cannot claim a certified 1 when the true answer is 0. This argument only uses correctness of the oracle at that first query on the actual path. Interpret the transcript as an $`r`$-bit unsigned integer, in query order from most significant to least. Write $u(x)$ for its true, maximal score.

For a block store the single number $`c_P=\sum_{x\in P}u(x)`$, using

```math
c=\left\lceil\log_2\big(B(2^r-1)+1\big)\right\rceil
```

bits. To certify the value at one address, give one feasible transcript and its positive-query witnesses for every address in the block. Test the score sum against $`c_P`$. Every supplied score is at most the corresponding true maximum. Equality of the sums forces equality at each address, so simulating $M$ on the certified transcript at the requested address gives its actual bit. The witness costs $O(Br(Ak+1))=O(k)$ bits and checking takes $\mathrm{poly}(k)$ time. The writer obtains all true counts by exhaustive oracle simulation in $N2^{O(k)}$ time.


<a id="records-one-sided-keys--putting-the-counts-into-the-existing-proof"></a>

#### Putting the counts into the existing proof

Let $`Q_\tau`$ be the number of raw lookups across all endpoints of one amplified edge header. It is a constant $O(\tau^3)$ for fixed hyperedge arity $\tau$. For each lookup supply the true count of its containing block as an additional field **inside the compact proof statement**. The address of a scalar table row is still just the original edge header and proof. The writer computes the counts before verifying the indicated proof. The consistency branch checks the above local certificates and the common decryption bit. The other branch verifies an auxiliary preimage, exactly as before. Define the relation on all syntactically well-formed fields, including erroneous counts. Both the writer and the YES circuit supply only the actual counts. Each honest consistency witness costs $`O(Q_\tau Br(Ak+1))=O(k)`$ and the compact statement and proof each have $O(k)$ bits. At an off-image auxiliary value, perfect soundness on the true-count statement gives actual consistency on every accepted row.

**YES cost.** The count table has $N/B$ entries and $c$ bit planes. For each of the $`Q_\tau c`$ requested bits, even a separate ordinary circuit of size at most $2(N/B)/(k-b)$ suffices for its bit plane once $k$ is large. This is the single-lookup case of the lookup bound cited above. Thus, for $k\ge2b$, the added gates are at most

```math
4Q_\tau\,\frac{c}{B}\frac{N}{k}+ \mathrm{poly}(k).
```

Choose $B$ after $\delta,\tau,r$ so that $`4Q_\tau c/B\le1/\tau`$ and $c/B\lt \delta/12$. Such a constant exists since $c\le b+r+1$. These gates cost at most one extra unit of $N/(\tau k)$ in the common cover circuit, plus lower-order routing. Enlarge the fixed YES constant by two before choosing $\tau$ large enough for the desired gap. The bound one enforces by choosing $B$ afterwards is independent of that enlargement. The circuit can use the same count table on every auxiliary slice. The table writer writes all the records in ordinary polynomial time in the graph size.

**NO cost.** In honest samples, compute the true counts and use actual block certificates. On an image word, witness indistinguishability permits the switch to the preimage witness on this same fixed true statement. At subsequent hybrid steps, for each sampled raw address retain the same true count, including when its pad is replaced by a uniformly random bit. The auxiliary preimage remains a witness. In the final hybrid the message is independent of the seeds, their count fields and the independently randomized ciphertexts. The predicate used for the witness change has the same circuit bound after hardwiring the statement and candidate. An exact circuit on a fixed scalar slice succeeds on its honest samples by perfect completeness.

During the contradiction that reconstructs the raw key, store the entire count table **once**, for every row predictor and every edge. The new description cost is $cN/B\lt \delta N/12$. The input-dependent count fields needed on trial seeds are now queryable by the amplifier decoder. To see the clock is still chosen in the original order, first count oracle calls to the simulated short program and to this packed read-only table. The local predictors and reconstructions take $`\mathrm{poly}_\tau(k)`$ relative time and calls, just as before. A real count lookup costs a sequential scan of $O(N)$ bits times a polynomial in $k$; no search for negative certificates is performed inside this protected decoder. The full simulation remains bounded by a fixed polynomial in $N$. Machine-, prover- and arity-dependent polynomial factors in $k$ are eventually below $N$ for every fixed choice. With the original $\delta N/3$ charges for the program and for lost rows plus error repair, the total is at most $(1/3+1/3+1/12)\delta N+o(N)\lt \delta N$.

The demi-bit tester can hardwire the correct counts and true block witnesses for its polynomially many sampled headers; all honest proof computations on those samples remain polynomial in $k$. The separate verifier of exact scalar-table agreement in the hitting-list argument can recompute the counts by exhaustive search in graph-polynomial time, with its clock chosen after the new verifier is fixed. The rest of the argument therefore writes one total scalar table at the original form of cutoff. In the sparse-auxiliary version the ordinary derandomization tests may likewise compute or hardwire the counts and witnesses. Their fixed exponent is set before the sparse auxiliary-language parameters.

This construction clarifies the earlier star-header recovery bound. Exact verification of both values now uses a public table of $cN/B$ length-dependent bits outside the compact NP verifier. Its fraction of the key can be made arbitrarily small by choosing a larger fixed bucket. It still grows linearly with $N$ for each fixed bucket size.

The key and the separate hitting word still have different clock requirements. To recognize both bits of a one-sided key nondeterministically, take the entire $`N`$-point truth table as one bucket. A single $`O(k)`$-bit count and a nondeterministic $`N\mathrm{poly}(k)`$-time scan suffice: visit addresses in order, guess a mark and verify a positive witness at marked positions, and finally check the count. The bounded-transcript version uses the single total score in exactly the same way. Thus this family cannot itself satisfy H2's nondeterministic bit-graph hardness at a protected clock $N^D$ with $`D\gt 1`$. The record proof uses small buckets because its *proof coordinate* must stay linear in $k$.


<a id="records-one-sided-keys--reproducible-finite-check"></a>

#### Reproducible finite check

The following Python checks every one-sided block of eight addresses and all two-address blocks of deterministic two-query adaptive oracle instances. An adaptive oracle type consists of the answer to the first query and one possible second-query answer for each first response.

~~~python
from itertools import product

subset_pairs = 0
for positives in range(256):
    chosen = positives
    while True:
        assert (chosen.bit_count() == positives.bit_count()) == (chosen == positives)
        subset_pairs += 1
        if not chosen:
            break
        chosen = (chosen - 1) & positives

def oracle(node, first):
    return (node >> (1 + first)) & 1

def true_score(node):
    first = node & 1
    return 2 * first + oracle(node, first)

def feasible(node, transcript):
    first, second = divmod(transcript, 2)
    return first <= (node & 1) and second <= oracle(node, first)

assignments = accepted = feasible_pairs = 0
for types in product(range(8), repeat=2):
    actual = tuple(map(true_score, types))
    for transcripts in product(range(4), repeat=2):
        assignments += 1
        if all(feasible(node, tr) for node, tr in zip(types, transcripts)):
            feasible_pairs += 1
            matches = sum(transcripts) == sum(actual)
            assert matches == (transcripts == actual)
            accepted += matches
assert (subset_pairs, assignments, feasible_pairs, accepted) == (6561, 1024, 324, 64)
print(subset_pairs, assignments, feasible_pairs, accepted)
~~~

<a id="records-randomizedcertifiedkeys"></a>

### 2.3  A two-sided randomized evaluator suffices for the record key

The conditional one-query reduction can use a hard raw-key table whose bits are evaluated with two-sided error by a polynomial-time machine with a constant number of adaptive, positive-witness NP queries. Its writer compiles this evaluator to a different hard key with exact local certification. The resulting reduction is deterministic and, for every fixed $h\ge1$, writes one complete ordinary scalar B₂ table with $C(T)\le s$ on YES and $`C(T)\gt hs`$ on NO. The hitting, auxiliary and short-proof hypotheses of the record construction still apply. [Round 4 reduction](#records-conditional-reduction) · [Exact block-census compiler](#records-one-sided-keys)


<a id="records-randomizedcertifiedkeys--hypothesis-on-the-supplied-evaluator"></a>

#### Hypothesis on the supplied evaluator

Write $N=2^k$ for the key length. For each required fixed clock exponent $D$, suppose the following hold at every sufficiently large $k$.

- Some target table $`F_k`$ has deterministic addresswise description complexity $`K^{N^D}(F_k)\ge\delta N`$. The rate $`\delta\gt 0`$ is independent of $D$.
- A fixed uniform polynomial-time randomized machine with at most $r$ adaptive NP-answer positions gives the target bit with probability at least $1/2+\gamma$, except possibly on $\rho N$ addresses. Here $r$ is constant, $`\gamma\gt 0`$, $0\le\rho\lt 1/2$, and the binary entropy satisfies $`H_2(\rho)\lt \delta`$. All query answers use a uniform predicate with witnesses of at most $Ak$ bits. One can truncate witness search at that bound on all paths. It suffices that true queries on actual paths admit such witnesses.

Choose $\rho,\gamma$ fixed with the displayed slack for the clock used in the original proof. The common case has $\rho=0$ and success $2/3$ on every address. Neither an evaluation algorithm for $`F_k`$ nor advice identifying its exceptional addresses is used. With at most $O(k)$ coin bits the compiler below applies directly, including in the sparse-auxiliary construction. With $\mathrm{poly}(k)$ coin bits it applies under the original demi-bit assumption H3.


<a id="records-randomizedcertifiedkeys--derandomizing-the-coin-distribution"></a>

#### Derandomizing the coin distribution

H3 gives a uniform generator $`g_d:\{0,1\}^d\to\{0,1\}^{d+1}`$. Its off-range predicate belongs to E by exhaustively trying all seeds. An exact nondeterministic circuit for that predicate rejects the full image and accepts at least half of the universe. H3 therefore gives exponential worst-case nondeterministic circuit hardness, and hence exponential single-valued nondeterministic circuit hardness, for this E language at every sufficiently large length. Any small single-valued circuit yields an existential one by guessing a flagged valid computation whose value is one.

Shaltiel and Umans, Definition 6.4 and Corollary 6.7, give a generator with two-sided discrepancy against **existential nondeterministic circuits**. Footnote 15 gives deterministic evaluation when the hard language is deterministically evaluable. For a target size $t$, take source arity $`a=\lceil c\log_2 t\rceil`$ for a sufficiently large fixed $c$. Hardness $2^{\Omega(a)}$ supplies output length and test size at least $t$. The seed has $O(\log t)$ bits, evaluation takes $t^{O(1)}$ deterministic time, and one can truncate the output and make its discrepancy any fixed positive constant by increasing $t$. No SAT oracle is used to evaluate the generator. [Shaltiel and Umans, §6.2–6.3](https://users.cms.caltech.edu/~umans/papers/SU01-final.pdf#page=31)

Fix an address $x$ and regard the coin tape $z$ as input. A transcript $`u\in\{0,1\}^r`$ is feasible if the simulated path has a witness for each declared positive and uses zeros after halting. The genuine transcript is the lexicographically largest feasible one. Let $`A_u`$ be the event that $u$ is feasible and its simulated output is one. Let $`B_u`$ be the event $`A_u`$ and the existence of a larger feasible transcript. Both are existential NP tests. The second test guesses the larger transcript and both sets of positive witnesses. On each coin tape the accepting-output indicator equals

```math
\sum_{u\in\{0,1\}^r}(\mathbf1_{A_u}-\mathbf1_{B_u}).
```

Consequently a generator of discrepancy $\varepsilon$ on these size-$`\mathrm{poly}(k)`$ circuits changes the accepting probability by at most $2^{r+1}\varepsilon$. This argument handles the adaptive queries and the negative answers. Set $\varepsilon\le\gamma/2^{r+3}$. Enumerating the $`O(\log k)`$-bit seeds now gives an explicit coin law whose bias in the correct direction is at least $3\gamma/4$ on the promised good addresses. For the linear-coin version simply use the uniform law on all original tapes.


<a id="records-randomizedcertifiedkeys--computing-the-fixed-key"></a>

#### Computing the fixed key

Choose a small rational $`e\gt 0`$ with $\rho+e\lt 1/2$ and $`H_2(\rho+e)\lt \delta`$. The writer exhaustively evaluates bounded witnesses and the enumerated coin tapes to compute the one-output frequency at every address. Call an address stable if its majority bias is at least $\gamma/2$, taking a smaller rational margin if necessary. All of the original good addresses are stable and their majority bit equals $`F_k(x)`$.

Draw $`s_0`$ independent tapes from the enumerated distribution, for a sufficiently large **fixed odd** $`s_0`$. On each stable address their majority disagrees with its true distributional majority with probability at most $`\exp(-s_0\gamma^2/2)\lt e`$. Averaging over addresses gives one tape tuple with at most $eN$ disagreements on stable addresses. The writer checks all tuples in lexicographic order and chooses the first passing this test. It knows the stable addresses and their majority bits without knowing $`F_k`$. Define $`G_k`$ as the pointwise majority of this fixed tuple's outputs. Its disagreements with $`F_k`$ are contained in the at most $\rho N$ original bad addresses and the at most $eN$ checked disagreements.

There are $k^{O(1)}$ tuples for the pseudorandom case, or $2^{O(k)}$ tuples for the linear-coin case. Even scanning every address and exhaustively simulating the bounded witnesses for each tuple costs $2^{O(k)}$ time. The original writer's $k=O(\log n)$ makes this graph-polynomial. The selected indices are $O(\log k)$ or $O(k)$ bits respectively. Include them as length advice inside the compact public statement. With this field fixed, the machine for $`G_k`$ uses at most $`r s_0`$ adaptive positive-witness queries. The round-9 constant-size block census authenticates its deterministic bits with an $`O(k)`$-bit witness and an arbitrarily small constant rate of auxiliary storage. Its honest samples use the same fixed indices. [Census verification and storage](#records-one-sided-keys)

A fast description of $`G_k`$ together with the rank of the actual Hamming error set recovers $`F_k`$ using at most $`N H_2(\rho+e)+O(k)`$ additional bits. Integer binomial unranking and advice scanning take a fixed polynomial in $N$. Choose the protected clock $D$ for $`F_k`$ above this overhead and the original raw-key decoding clock, before choosing its randomized evaluator. The decoder only runs the hypothesized short program for $`G_k`$ and applies the stored corrections. It never searches for tapes or NP witnesses. Thus $`G_k`$ has positive fixed-clock hardness rate, sufficient for the original choice of cover arity.

This establishes a compiler for randomized certificates of a hard table, including a constant exceptional fraction with explicit entropy cost. The existence of a sufficiently hard table that admits the stated evaluator, and the other record assumptions, remain open. The finite replay checks the two-query probability identity and selection of a common tuple on four addresses. [Replay](../../sources/rounds-9-12.md#src-round10-records-check-isolation-and-coins-py)

<a id="records-uniquehittingwitness"></a>

### 2.4  A single accepting computation for the hitting-word contradiction

In the ordinary one-query record proof, the hitting-word lower bound H2 may be stated against **unambiguous** nondeterministic bit-graph recognition. On every address and proposed bit, the successful short decoder constructed by a failure of hitting has at most one accepting path. The same one globally fixed witness determines the answers at all addresses. This uses the existing demi-bit assumption H3. The output truth table, its cutoff, and the reduction's deterministic running time are unchanged. [Original exceptional-word proof](#records-conditional-reduction)


<a id="records-uniquehittingwitness--compact-isolation-of-a-complete-witness"></a>

#### Compact isolation of a complete witness

Let $`V:\{0,1\}^M\to\{0,1\}`$ be a deterministic circuit with a nonempty accepting set $S$, where $M\ge1$. Under H3 there are $O(\log T)$ bits specifying an extra deterministic filter that leaves exactly one accepting string, where $T\ge2$ is any fixed polynomial upper bound large enough to cover $M^2$, the size of $V$, and the tests below. The filter runs in $T^{O(1)}$ time. Its advice may depend on the particular $V$.

Choose $`j=\lceil\log_2(2|S|)\rceil`$, so $1\le j\le M+1$ and $\mu=|S|2^{-j}$ lies in $`(1/4,1/2]`$. A uniform $`j`$-by-$`M`$ binary matrix and independent $`j`$-bit offset give a pairwise independent hash $h$. If $`Z=|\{w\in S:h(w)=0\}|`$, then

```math
\Pr[Z=1]\ \ge\ \mathbb E Z-\mathbb E[Z(Z-1)]
\ \ge\ \mu-\mu^2\ \ge\ 3/16.
```

The first inequality follows pointwise for integer $Z\ge0$. The probability of exactly one is also $`\Pr[Z\ge1]-\Pr[Z\ge2]`$. Each threshold is a nondeterministic circuit test on the hash coins with size $O(|V|+M(j+1))$, by guessing one or two distinct witnesses. Use the deterministic Shaltiel–Umans generator from H3 with discrepancy at most $1/32$ for both tests and enough output bits for the hash. Some generator seed therefore leaves exactly one witness. Store $j$ and this seed. They occupy $O(\log T)$ bits, while the full affine hash may have $\Theta(M^2)$ bits. The deterministic predicate can regenerate the hash from its seed. The security notion used here is two-sided discrepancy for existential circuits, and it follows from H3's explicit hard off-range predicate in E. [Valiant and Vazirani](https://ics.uci.edu/~vazirani/ValVaz.pdf) · [Shaltiel and Umans, Definition 6.4, Corollary 6.7 and footnote 15](https://users.cms.caltech.edu/~umans/papers/SU01-final.pdf#page=31)


<a id="records-uniquehittingwitness--application-to-the-actual-reduction"></a>

#### Application to the actual reduction

Fix the key, short proof system, graph $E$, and record parameters. Let $R=2^\ell$ be the hitting-word length and $R^\eta$ the extractor entropy threshold, with $0\lt \eta\lt \beta$. Suppose the claimed hitting fails for source word $`W_\ell`$. The earlier extractor argument places it in a small set $\mathcal X$ of $`R`$-bit words for which every extractor seed hits the bad auxiliary set $`A_E`$. A prime and residue isolate $`W_\ell`$ among the members of $\mathcal X$. The advised graph and both integers use at most $2\lceil R^\eta\rceil+O(\log R)+O(n^\tau\log n)=o(R^\beta)$ bits. [Parameter and list details](../05-alternative-questions/page-2.md#questions-lengthwindows)

Make one fixed-length witness tuple containing a candidate $X$ and, in a fixed order, a padded NP certificate of membership in $`A_E`$ for each extractor seed's output. The verifier checks the residue, the full list of certificates, and syntax. Each check is deterministic on the supplied tuple. Every accepting tuple begins with $`W_\ell`$, and at least one accepts. The tuple length and verifying-circuit size are bounded by a fixed polynomial in $R,n,N,2^d$, polynomial in $R$ at the chosen scales. Fixed-length padding ensures that guessing one bit at each witness position gives exactly one computation path per binary tuple. Certificates for one $X$ can still have many different encodings at this stage.

Apply compact isolation to this entire verifier **before** reading the queried address. Include the short hash advice with the graph, prime and residue. The bit decoder guesses the full tuple once, runs the verifier and filter, and also checks $`X[x]=b`$. At a true bit there is exactly one accepting path, and at a false bit there are zero. The advice grows by $O(\log R)$ and the clock remains $R^{O(1)}$. Choose the protected hitting-word clock above this larger polynomial. In the original all-clocks H2 formulation this is immediate. For a single-clock statement, first fix the record primitives and generator, use their uniform running-time bounds to select the new simulated clock, and then request hardness at that clock as in the length-window formulation. The writer never looks for a witness-isolating hash or decides an exceptional-word predicate.

Thus the independent lower-bound premise suffices even if it concerns only machines whose computations on the supplied advice are unambiguous at the protected arity. Equivalently for this proof, one may forbid a short advised unary transducer with exactly one accepting path printing the whole $`W_\ell`$. Here unambiguity is required at the relevant length with the successful advice. Arbitrarily supplied advice can produce other path counts.

This is a normalization with explicit advice and clock cost. In fact any exact, two-sided nondeterministic bit-graph decoder for a table can be normalized in this way under H3. Form a single tuple of the table and one accepting computation per address for its stated bit, then apply the same filter. Relative to the original decoder, this costs $O(\log T')$ extra advice and polynomial time in $T'$, where $T'$ includes the original verifier time times the table length and all original advice. It does not give a strict separation between the two hardness assumptions when all polynomial clocks and H3 already apply. It does distinguish a genuine unique path from a unique output represented by many accepting paths. [Finite hash replay](../../sources/rounds-9-12.md#src-round10-records-check-isolation-and-coins-py)

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Background: the earlier monograph and the formal circuit model, page 5](../01-foundations/page-5.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 4 · [Page 2 →](page-2.md)

<!-- navigation:end -->
