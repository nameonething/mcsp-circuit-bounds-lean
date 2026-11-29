<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 3](page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 4 of 4 · [Partial tables, total writers and unrestricted sharing, page 1 →](../03-partial-tables-and-writers/page-1.md)

# Part 2. A conditional reduction to one ordinary MCSP instance

<!-- navigation:end -->

<a id="records-shortsetuparguments--more-setups-with-a-smaller-soundness-error"></a>

#### More setups with a smaller soundness error

There is a direct tradeoff when $r=O(k)$ can exceed $k$. Write $M=2^r$, let $e\le0.005$ be the soundness error, and set $b=\lfloor eM\rfloor+1$. If the soundness guarantee covers size $`cb(r+|z|_{\max}+q+1)`$, the number of bad setups is less than $b$. Otherwise, a circuit hardwiring any $b$ forgeries succeeds with probability $`b/M\gt e`$. The YES circuit can store the list of bad public strings and compare its input against them, using $O(br)$ gates. Thus $br=o(N/(\tau k))$ suffices in place of the short-setup bound. For a uniform setup of length $2k$, for example, soundness error $2^{-1.2k}$ at circuit size $2^{0.9k}$ makes both listing inequalities hold for large $k$.

<a id="records-finitelists"></a>

### 2.17  Graph-specific choices in the ordinary scalar record construction

The certified key, demi-bit and short proof system in [UniformShortRecords](page-1.md#records-conditional-reduction) give the following three reductions **without** the independently hard hitting word. They all use ordinary, completely written, one-output $`B_2`$-MCSP instances. Fix the gap $h$. The notation is $N=n\lambda$, $k=\log N$, auxiliary seed length $d=Ck$, and shared cover-circuit budget $`S=\lceil C_sN/(\tau k)\rceil`$. For all sufficiently large graphs, every nonimage slice is computable within $S$ on YES. On NO, at most

```math
K_0=\left\lfloor 2^{d+1-\alpha d}\right\rfloor
```

nonimage words have $`\mathrm{CC}(F_{y,E})\le2hS`$. To implement the bounds with rationals one can replace $\alpha$ by any smaller fixed rational. The original proof supplies these facts before using the hitting word. Its graph reduction and honest-record argument adapt Hirahara and Ilango. [Hirahara and Ilango, Theorem III.6 and §V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

**One bounded-time randomized query.** Enumerate the image and enumerate the first $2^d$ outsiders in lexicographic order. At least that many exist. Choose an index using exactly $d$ fair bits and emit $`F_{y,E}`$ with budget $2S$. Both the dictionary and the selected scalar table are written in graph-polynomial time. Every YES succeeds. On NO the error probability is at most $2^{1-\alpha d}$, including the specified gap.

**One deterministic query with $O(m)$ advice for source length $m$.** Choose a common power-of-two graph order $n(m)$ polynomially larger than the source-to-graph vertex bound and $m$. The disjoint-copy padding from the original proof preserves the gap uniformly. Now $d=\Theta(\log m)$ is a length parameter. Take $t=\lceil(m+2)/(\alpha d-1)\rceil$ independently chosen dictionary indices. For each fixed NO source the probability all $t$ indices are easy is at most $2^{-m-2}$. There are at most $2^m$ sources of length $m$. Thus there exists a single tuple of $td=O(m)$ advice bits working on every source of this length. The advice does not depend on which graph is supplied. Materialize its selected words and concatenate their records. Direct multiplexing costs $O(td)=O(m)=o(S)$ after the stated padding. A small cover works on every YES index, while one retained hard restriction suffices on NO. The conclusion is a length-advised many-one reduction. The argument does not compute its advice.

**Uniform deterministic block queries.** Take the first $`K_0+1`$ outsiders, which exist for large $d$. Divide them into blocks of at most $b=\lfloor S/(c(d+1))\rfloor$, where $c$ covers a direct binary multiplexer including padding by repeating the first word. Emit the complete concatenation of each block at budget $2S$. A SAT input is positive iff **all** queries are positive. Their number is $`\lceil(K_0+1)/b\rceil`$, which is polynomial in the source length. The uniform many-one question is whether these queries can be combined into one within the YES gate budget. Tiny cutoffs do allow deterministic synthesis by raw gate-list enumeration when $s\log(s+p)=O(\log m)$ for $p$ table inputs. At those cutoffs the complete target problem on polynomial-size output tables is itself in P.


<a id="records-finitelists--a-supplied-candidate-circuit-can-be-refuted-deterministically"></a>

#### A supplied candidate circuit can be refuted deterministically

On a NO graph, take any $`B_2`$ circuit $C$ at size at most $2hS$ with extra $j$ address inputs of length $O(\log n)$. Define

```math
A_{E,C}=\mathrm{im}g_d\ \cup
 \{y:\exists j,\quad C(j,\cdot)=F_{y,E}(\cdot)\}.
```

Given $E,C$, this predicate is deterministic graph-polynomial time. Enumerate the polynomially many $`j`$'s and every proof row, checking exact equality. Fixed inputs only decrease circuit complexity, hence $`A_{E,C}`$ lies inside the original bad set. The same is true for a polynomially long *supplied* list of $`C`$'s taken in union. Scanning all words therefore finds a single nonimage that refutes every fixed-index restriction of every supplied circuit on a NO graph. The scan also returns a witness row for each restriction. This is a constructive response to a finite list of proposed synthesizers. It does not assert that this word defeats circuits outside the supplied list.

This removes nondeterminism from the particular test at the price of including the shared candidate gate list as advice. A generic pseudorandom generator against all deterministic tests at this advice and clock faces a separate constraint. If an auxiliary indexer $J$ has a small ordinary circuit, $\mathrm{range}(J)$ is itself recognized deterministically by storing its gate list and enumerating the polynomial seed space. Its test accepts the entire indexed distribution but a sparse part of the uniform universe. A uniform distinguisher guarantee therefore cannot charge the full candidate gate list while also assuming an equally inexpensive generic indexer at the same resource bounds. The [template theorem](#records-templateseparation) gives a distinct obstruction using the actual record verifier.


<a id="records-finitelists--dynamic-keys-and-graph-weights"></a>

#### Dynamic keys and graph weights

Here is an unconditional consequence of even a sparse, graph-dependent supply of hard certified keys. Suppose at unbounded arities $k$ there is one $`k`$-input table requiring $2^{\epsilon k}$ ordinary gates for fixed $`\epsilon\gt 0`$. For each of those tables suppose bit 1 is certified exactly by a supplied Boolean verifier $`V_k(x,w)`$, with encoded verifier length, number of witness bits and number of input bits all $2^{o(k)}$. The tables, their verifier descriptions and their arities may be completely nonuniform. Then $\mathrm{NP}\not\subseteq\mathrm P/\mathrm{poly}$. Indeed, the uniform NP language of pairs $(V,x)$ for which the encoded verifier has some accepting witness has input length $2^{o(k)}$ here, using an explicit circuit with its declared inputs bounded by the encoding or padded by unary length fields. Polynomial-size circuits for this single language could fix the supplied verifier and formatting and would give ordinary circuits of size $2^{o(k)}$ for the hard table. A genuine constant-rate deterministic bounded-time key at a clock sufficient to evaluate gate lists has ordinary size $\Omega(2^k/k)$, so it meets this test. Choosing a different key for each NO graph or requiring a hard key at only one graph for each of infinitely many arities leaves this consequence intact.

Consider an alternative that concentrates the hard rows on a small set $H$ of graph vertices. Give each vertex a nonnegative storage weight $`w_v`$. Let $\mathrm{opt}(E)$ be minimum weighted vertex-cover cost and $`E[H]`$ the edges entirely inside $H$. Then

```math
\mathrm{opt}(E[H])\le\mathrm{opt}(E)
\le\mathrm{opt}(E[H])+\sum_{v\notin H}w_v .
```

Restriction proves the first inequality. Adding all vertices outside $H$ proves the second. For a promise $\mathrm{opt}(E)\le a$ versus $`\mathrm{opt}(E)\gt b`$, if the outside mass is at most $b-a$, exact evaluation on $H$ distinguishes the cases. When a suitable $H$ has $O(\log m)$ vertices on an $`m`$-bit input, take the heaviest $O(\log m)$ vertices and enumerate their subsets in polynomial time. This applies even if the original vertex IDs or storage capacities are large. It identifies the limit of putting all gap-relevant mass on the number of independent rows available from direct logarithmic-bit diagonalization. Modest changes in unweighted edge density alone do not give this conclusion.

<a id="records-matcheddensity"></a>

### 2.18  Matched degree sequences across the hypergraph cover gap

For every fixed arity $\tau\ge2$ and every fixed $0\lt \xi\lt 1-1/\tau$, there are simple, labelled, regular $`\tau`$-uniform hypergraphs $Y,Z$ on the same vertex set such that

```math
\mathrm{vc}(Y)=n/\tau,\qquad
\mathrm{vc}(Z)\ge(1-\xi)n,\qquad
\deg_Y(v)=\deg_Z(v)\gt 0\quad\hbox{for every }v.
```

The construction is deterministic in polynomial time in its output size. The two graphs have the same edge count. Their common degree can be held constant or raised to order $n^{\tau-1}$ while preserving both cover fractions.

Choose a fixed $b\ge\tau$ with $(\tau-1)/b\le\xi$, and put $D=\binom{b-1}{\tau-1}$. Choose a fixed large multiple $L$ of $b$ with $L^{\tau-1}\ge D$. Both initial graphs have $`n_0=\tau L`$ vertices.

- For $`Z_0`$, take disjoint complete $`\tau`$-uniform hypergraphs on $b$ vertices. Each vertex has degree $D$. In each component at most $\tau-1$ vertices can be independent, so the cover fraction is $1-(\tau-1)/b$.
- For $`Y_0`$, use $\tau$ classes indexed by $i\in\mathbb Z/L\mathbb Z$. Every shift vector $`a=(a_2,\ldots,a_\tau)`$ supplies the perfect matching of edges $`((1,i),(2,i+a_2),\ldots,(\tau,i+a_\tau))`$. Different vectors give disjoint edge sets. Select the first $D$ shift vectors. The result is $`D`$-regular, a whole class covers it, and any one perfect matching requires at least $L$ covering vertices. Thus $`\mathrm{vc}(Y_0)=L`$.

Take $s$ disjoint copies on each side and replace each vertex with $t$ clones, replacing every original edge by all $t^\tau$ choices of one clone per endpoint. The resulting graphs both have $`n=s n_0t`$ vertices, common degree $Dt^{\tau-1}$, and common edge count $nDt^{\tau-1}/\tau$. A set of clones is independent exactly when its occupied original vertices form an independent set. Hence maximum independent-set sizes and minimum cover sizes multiply by $t$. Varying $s,t$ gives every intermediate polynomial order of degree as well. For power-of-two arity $\tau$, take $b,L,s,t$ to be powers of two if the graph order must also be a power of two.

For the record cover gap one may take $\xi=\gamma/\tau$ at any sufficiently large fixed $\tau$ with $\gamma\ge1$. Any rule that selects weights or a raw-key table from just the labelled degrees and graph size receives identical inputs on each pair. A method that uses edge incidence, succinct circuit descriptions or restrictions specific to a particular SAT-to-graph reduction has additional information.

<a id="records-templateseparation"></a>

### 2.19  The actual record tables resist graph-specific template selection

Fix the certified hard key, the exponential demi-bit, and the short perfectly sound, perfectly complete witness-indistinguishable proof system from the [one-query construction](page-1.md#records-conditional-reduction). The hitting-word hypothesis is unnecessary for this result. Write $N=n\lambda=2^k$, $d=Ck$, and $`F_y=F_{y,E}`$ for the full scalar record table of one fixed labelled hypergraph. Write $`I_g=\mathrm{im}(g_d)`$, and let $\alpha$ be the demi-bit security exponent.

**Theorem.** There exists a fixed $`\epsilon\gt 0`$ such that the following holds for all sufficiently large parameter sizes and every NO graph. Take any list of at most $N$ nonimage words $z$. For each word allow every XOR shift $t$ on the proof coordinate. The number of auxiliary words $y$ satisfying

```math
\min_{z,t}\mathrm{dist}\big(F_y(h,\pi),F_z(h,\pi\oplus t)\big)
       \le \epsilon N
```

is at most $2^{d+1-\alpha d}$. None is in $`I_g`$. Distance counts **absolute truth-table rows**, and $N$ is the number of *raw key bits*. The template list may depend arbitrarily on the graph. The proof needs only that the fraction of isolated vertices is sufficiently small relative to the key's hardness rate, a condition supplied by the NO cover promise. The conclusion also applies to YES graphs meeting that condition.

**Distinct key addresses give distinct headers.** Choose an incident edge $e(v)$ for each nonisolated vertex. Write $`a_v=f(v,0)`$. Let $l\ge1$ be the XOR amplifier's number of raw reads. For every active $i=(v,u)$ with $u\ne0$, and for a candidate bit $b$, form the following header on $e(v)$. At every vertex other than $v$, use the all-zero seed and ciphertext $`1\oplus(l\bmod 2)a_w`$. At $v$, use seed $(u,0,\ldots,0)$ and ciphertext $`1\oplus b\oplus((l-1)\bmod 2)a_v`$. Each other endpoint decrypts to 1, while $v$ decrypts to $1\oplus b\oplus f(v,u)$. The correct candidate gives a consistent header $`h_i`$ with label 1. The wrong candidate gives an inconsistent header. The unique nonzero seed position identifies $v,u$ in every $`h_i`$. Thus the proof rows above different $`h_i`$'s are disjoint. The all-zero addresses themselves are supplied as $n$ baseline bits. This is the message-1 version of the [anchor calculation](page-3.md#records-keyadviceandanchor). [Hirahara and Ilango, Lemma III.5 and §V-A](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

Let $M$ count active addresses. On NO,
$M\ge (1-\gamma/\tau)n(\lambda-1)$, since all nonisolated vertices form a cover. For each $i$ fix one valid consistency witness $`w_i`$. For a nonimage template $z$ define

```math
p(y,z,t)=
 \Pr_{i,\rho}\big[V(z,h_i,P(y,h_i,w_i;\rho)\oplus t)=1\big],
```

where $i$ is uniform on the active addresses and $P,V$ denote the record prover and verifier with the fixed public fields. If the displayed tables differ in at most $r$ rows, then $p(y,z,t)\ge1-r/M$. At most $r$ different headers can contain a disagreeing proof row. At every other header, perfect completeness and label 1 make every honest proof accepted after the indicated change.

**Every image has a fixed cross-acceptance gap.** Let $`\delta\gt 0`$ be the key's bounded-time hardness rate, and let the original choice of $\tau$ leave $\gamma/\tau\lt \delta/3$. Choose a sufficiently small constant $`\eta\gt 0`$ and a constant integer $m$ such that $q=2\eta+0.51^m\lt 1/2$ and $`H_2(q)\lt \delta/3`$. We claim that $p(y,z,t)\lt 1-\eta$ for every image $y$, nonimage $z$, and shift $t$.

Otherwise at least $1-2\eta$ of the active true headers have conditional acceptance probability at least $1/2$. Fix one preimage of $y$. On each such header, switch the prover from the consistency witness to this one preimage. The deterministic test verifies the resulting proof after its XOR shift for the fixed statement with auxiliary word $z$. Per-statement witness indistinguishability gives acceptance probability at least $0.49$. The test uses only $\mathrm{poly}(k)$ gates.

On a requested active address form its header for candidate bit **1**, run the preimage prover $m$ times, apply the shift, and answer 1 iff the verifier at $z$ accepts at least once. When the true bit is zero the header is inconsistent, and perfect soundness at the nonimage $z$ ensures answer zero for *all* tapes. When the true bit is one and the address is in the preceding good fraction, the chance of error is at most $0.51^m$. Consequently some one shared $`m`$-tuple of tapes makes at most $qM$ errors across all active addresses. It costs $\mathrm{poly}(k)$ bits.

The decoder stores the isolated rows literally, all baselines, the chosen incident edges, $y,z,t$, the preimage, and these tapes. Store an enumerative encoding of the error positions in the full $`N`$-bit grid. The total description length is at most $`(\gamma/\tau+H_2(q))N+o(N)\lt \delta N`$. Its running time is a scan of the advice, fixed polynomial-time error-set unranking, and $\mathrm{poly}(k)$ work for each of the constant number of prover calls. This fits the raw-key decoder clock of the source proof. It contradicts key hardness. The argument tolerates the stated $1/100$ witness-change error even when $\delta$ is much smaller.

**One tester for the whole template list.** Fix $s=O((d+\log(2+N)+|\pi|)/\eta^2)$ independent pairs of an active truthful header and prover coins. Hoeffding's inequality and a union bound over all $2^{d+1}$ words, all stored templates and all proof shifts give a fixing approximating every $p(y,z,t)$ within $\eta/8$. Hardwire the sampled headers, their consistency witnesses and coins. Guess a template index and a shift. Accept if empirical cross-acceptance is at least $1-\eta/2$.

Every image is rejected. If $r/M\le\eta/4$, every $y$ in one of the proposed balls is accepted. The tester costs $O(Nd)+\mathrm{poly}(k)$ gates including its template table, below the demi-bit security size for the original sufficiently large $C$. Security bounds its accepted set by $2^{d+1-\alpha d}$. Taking, for example, $\epsilon=\eta(1-\gamma/\tau)/8$ proves the theorem for large $\lambda$. If the list is empty the count is zero.

**Implication for deterministic clustering.** A writer could enumerate all nonimages and compute all the above distances in graph-polynomial time. An $`r`$-row repair of a $`p`$-bit table costs $O(rp)$ ordinary gates by comparing addresses to the exceptions. Thus a small list whose repair neighborhoods covered *more* than the original bound on easy nonimages would have yielded a hard representative by counting alone. The theorem rules out that certificate on the actual record tables, even allowing proof shifts and many more edits than such a circuit repair could afford. Directly searching for a representative by a separate structural lower bound remains open.

**A constructive packing, including on a YES instance.** Given any list of at most $N$ nonimage templates, the writer can find another nonimage farther than $\epsilon N$ from all of them under every proof XOR shift. Enumerate the words, the shifts and the full table rows. Their product and $N$ are polynomial in the graph size. There are at least $`2^d\gt 2^{d+1-\alpha d}`$ nonimages at large lengths, so the preceding theorem guarantees success. Repetition constructs $N+1$ pairwise separated scalar tables. The same algorithm works on a star in which a fixed set of $\tau-1$ vertices shares an edge with each other vertex. That graph has no isolates and has a one-vertex cover. Every one of its separated nonimage tables has the original small exact YES circuit. Thus successfully finding many mutually distant record tables does not, by itself, certify a hard member.

<a id="records-correlatedrecordcapacity"></a>

### 2.20  Exact rates for local record recovery and cover recovery

Let $H=(V,E)$ be a finite hypergraph with nonempty edges. Edge $e$ carries a separately indexed record $`Y_e`$ of at most $`\ell_e`$ bits and vertex $v$ holds a key $`X_v`$ of at most $`b_v`$ bits. The lengths are nonnegative integers and represent fixed-width slots. All keys and records may be arbitrarily correlated. Recovery is exact on the joint support. Entropies below are in bits. A block of scale $t$ multiplies every slot length by $t$, and the normalized rate is $`H(Y_E)/t`$.

Write $`I(v)=\{e:v\in e\}`$ and define

```math
P=\max\left\{\sum_{e\in E}r_e:
0\le r_e\le\ell_e,\quad
\sum_{e\in I(v)}r_e\le b_v\ \text{for all }v\right\},
\qquad
k=\min_{\substack{C\subseteq V\\ C\cap e\ne\varnothing\ \forall e}}\sum_{v\in C}b_v.
```

If each vertex recovers every incident record from its own key, the maximum block rate is **$`P`$**. If every cover can recover the entire record tuple by pooling its keys, the maximum block rate is **$`\min(k,\sum_e\ell_e)`$**. Each value is attained at a finite common scale. These are storage and entropy statements; they impose no circuit-size cost or secrecy requirement on the decoders.


<a id="records-correlatedrecordcapacity--local-recovery"></a>

#### Local recovery

Order the edges $`e_1,\ldots,e_m`$. At scale one, set

```math
r_{e_j}=H(Y_{e_j}\mid Y_{e_1},\ldots,Y_{e_{j-1}}).
```

Every $`r_e`$ is nonnegative and at most $`\ell_e`$. For any vertex $v$, conditioning on all preceding records can only decrease entropy compared with conditioning on preceding incident records. The chain rule on the incident subsequence gives

```math
\sum_{e\in I(v)}r_e \le H(Y_{I(v)})\le H(X_v)\le b_v.
```

The middle inequality follows from exact decoding from $`X_v`$. No step assumes independent keys, independent records or linear recovery. A randomized decoder that succeeds with probability one using independent private coins also determines the record tuple on each supported key value. Finally $`\sum_e r_e=H(Y_E)`$ by the chain rule. At scale $t$ divide the conditional entropies by $t$ to obtain $`H(Y_E)\le tP`$. If there is public information $Z$ known to the decoders, the same argument with every entropy conditioned on $Z$ bounds fresh record entropy $`H(Y_E\mid Z)`$.

There is also a one-shot support bound. The possible record tuples form a set $S$ whose projection onto $I(v)$ has at most $`2^{b_v}`$ values at every vertex. Conversely, every such set is locally realizable: index each of its incident projections in the vertex key, draw a record tuple, and supply those local indices. In particular one may make the distribution uniform on any realizable $S$ and use the entropy bound to obtain $|S|\le\lfloor 2^P\rfloor$. These projection-size constraints are the fractional-cover counting setup of the Atserias–Grohe–Marx join bound on the dual incidence system, including single-record relations for the length caps. [Atserias, Grohe and Marx](https://www.cs.upc.edu/~atserias/papers/joins/queries-revised.pdf)

For achievability, take an optimal rational LP vector and a common denominator $t$. Put $`tr_e`$ independent fair bits in edge $`e`$'s record and zero-pad to $`t\ell_e`$ bits. Put a copy of every incident chunk, in public edge order, in $`v`$'s key and zero-pad to $`tb_v`$. The vertex constraints give an adequate slot. Reading the appropriate chunks recovers all incident records, and the joint entropy is $tP$. At any scale $t$, replacing $`tr_e`$ by $`\lfloor tr_e\rfloor`$ also gives normalized rate at least $P-|E|/t$.


<a id="records-correlatedrecordcapacity--recovery-from-every-cover"></a>

#### Recovery from every cover

Assume each cover $C$ has a decoder from $`(X_v)_{v\in C}`$ to $`Y_E`$, with no individual recovery condition. For every cover,

```math
H(Y_E)\le H(X_C)\le\sum_{v\in C} b_v,\qquad H(Y_E)\le\sum_e\ell_e.
```

The same bound scales by $t$. Put $`L=\min(k,\sum_e\ell_e)`$ and $`B=\sum_v b_v`$. For $L=0$ constant records attain the bound. Otherwise choose $q=2^t\ge B$ and fix $B$ distinct field points, allotting $`b_v`$ of them to vertex $v$. Draw $L$ independent uniform field symbols $`F_0,\ldots,F_{L-1}`$ and write them into the edge slots in a fixed public order, with zero padding. These slots now have $`\ell_e`$ field symbols each. Give vertex $v$ the evaluations at its assigned field points of

```math
p(z)=F_0+F_1z+\cdots+F_{L-1}z^{L-1}.
```

Every cover has at least $k\ge L$ distinct evaluations. Any $L$ recover $p$ by interpolation, so all records follow. Each field symbol occupies $t$ bits, giving $`tb_v`$ key bits at each vertex and $tL$ joint file bits. Concatenating copies, and padding leftover bits, also approaches the rate at every increasing block length. This is the usual Reed–Solomon erasure property. [Reed and Solomon](https://doi.org/10.1137/0108018)

The construction uses the chosen file dimension $L$. With the assertion $`\sum_e\ell_e\ge k`$ that dimension is $k$. Given $L$ and the slot allocation, encoding and interpolation take polynomial time in their explicit parameters. Choosing the *maximum* file dimension on an arbitrary input hypergraph can require its minimum cover weight. Even with unit vertex capacities on a graph, that parameter is the ordinary minimum vertex-cover size. The capacity theorem supplies a code for each specified hypergraph and dimension; using it in a uniform reduction requires a uniform rule for the chosen dimension. It also leaves the gate cost of evaluating any designated record to the application.


<a id="records-correlatedrecordcapacity--an-unbounded-separation"></a>

#### An unbounded separation

Take all $`r`$-subsets of $2r-1$ vertices as edges, with $`b_v=\ell_e=1`$. A cover has at least $r$ vertices because its complement must contain fewer than $r$ vertices. Any $r$ vertices suffice, so the cover rate is $r$.

Summing the local vertex constraints gives $`r\sum_e r_e\le2r-1`$. Every vertex belongs to $d=\binom{2r-2}{r-1}$ edges. The choice $`r_e=1/d`$ saturates every vertex constraint, hence the local rate equals $(2r-1)/r$. The ratio of pooled to local rates is $r^2/(2r-1)$, asymptotic to $r/2$. More generally the local rate never exceeds the pooled rate because every edge is counted at least once by any cover. This example permits local correlations of every kind covered by the entropy argument.

For the unit triangle ($r=2$), the local rate is $3/2$ and the cover rate is $2$. One unscaled local encoding has at most $\lfloor2^{3/2}\rfloor=2$ distinct record tuples, and two are attainable. At scale two, a fresh bit in each of its three records gives eight tuples, with each vertex holding its two incident bits. The pooled binary code already achieves two bits in one block: for independent $u,v$, use keys $(u,v,u\mathbin\oplus v)$ and records $(u,v,u\mathbin\oplus v)$ in fixed edge order. Any two of the three keys recover all the records.


<a id="records-correlatedrecordcapacity--finite-verification"></a>

#### Finite verification

Run `python -B check_capacity.py`. Of all 255 nonempty binary record supports for the triangle, exactly 36 admit local decoding and the largest has cardinality two. Among all 255 nonempty binary joint-key codebooks tested for cover decoding, the largest has cardinality four and there are two such codebooks. The checker also decodes the scaled local construction, checks all covers of the complete examples for $2\le r\le6$, and verifies 8,331 file/cover reconstructions across five small field-code instances, including capped and zero rates. [Executable finite check](../../sources/rounds-4-7.md#src-round7-capacity-check-capacity-py)

<a id="records-publiclistrounding"></a>

### 2.21  Rounding public weighted term lists in the encrypted-record argument

Equation (9.16) of the Revision 5 monograph extracts a feasible party set from the public weighted term lists in its Theorem 9.10. The following bound replaces the exponent $D+1$ on captured mass by $D$, where $D$ is the number of queried proof positions per local constraint. It uses the last party of each term as a knapsack item.


**Theorem 1.** 
There are $\nu$ formulas with explicitly listed terms of width $D\ge1$. A term is a set of $D$ distinct parties. A party set satisfies a formula whenever it contains one of that formula's listed terms. This includes the original monotone DNF case, where the public list may omit some accepting terms. Each listed term has a nonnegative rational mass, and the total listed mass in each formula is at most one. A party $v$ has positive integral cost $`w_v\le W/(2D)`$. Suppose some set $B$ of cost at most $W$ contains terms of total mass at least $x\nu$, with $0\lt x\le1$. A deterministic algorithm returns a set of cost at most $W$ satisfying a fraction at least
```math
\frac{x}{2(2D+1)(1+4D^2/x)^{D-1}}
\ \ge\ \frac{x^D}{2(2D+1)(1+4D^2)^{D-1}}.
```
For fixed $D$ the algorithm runs in time polynomial in the input length and $W$. It uses only the lists and costs. In the source construction $W=g\nu D$ is polynomially bounded, $g\ge2$ on sufficiently large inputs, and each used party has weight at most $\nu$.



**Proof.** 
Let $`d_v`$ be the sum of all listed masses incident to $v$. For the analysis keep parties in $`H=\{v:d_v/w_v\ge x\nu/(2W)\}`$. At most $x\nu/2$ of the mass contained in $B$ can be lost when parties in $B\setminus H$ are removed, by summing their incident masses. Also $`\sum_v d_v\le D\nu`$ gives $w(H)\le 2DW/x$.

Pack $H$ into public bins of capacity $W/D$ using next fit in a fixed order. At each closure the bin is more than half full because every individual cost is at most half the capacity. Thus there are at most $M=1+4D^2/x$ public bins. In the analysis only, apply the same procedure to $B\cap H$. This gives at most $P=1+2D$ private bins, because its cost is at most $W$.

For each term fix an ordering of its parties using their identifiers and distinguish the last one. Classify each of the surviving terms of $B\cap H$ by the ordered public bin indices of its first $D-1$ parties and by the private bin containing its last party. Ties and repetitions among public bin indices are permitted. At most $M^{D-1}P$ classes contain all surviving mass. One class therefore carries at least $x\nu/(2M^{D-1}P)$.

The algorithm tries every ordered tuple of $D-1$ public bins, including the empty tuple for $D=1$. Let $U$ be their union. Compute, for each $v$, the total mass of terms with last party $v$ and all earlier parties in $U$. This is an additive profit because each term has one distinguished last party. Include the profits for $v\in U$ automatically. Maximize the additional profit among $v\notin U$ by zero--one knapsack with capacity $\lfloor W/D\rfloor$. The resulting union has cost at most $(D-1)W/D+W/D=W$. At the tuple of the large class, its private last bin with $U$ removed is a feasible knapsack choice, so the computed union captures at least the mass of that class. A formula can have several captured terms; their combined mass is at most one. Thus dividing the captured mass by $\nu$ gives a lower bound on the true fraction of satisfied formulas.

Try every threshold among the ratios $`d_v/w_v`$ and include the full party set as a possible $H$. This realizes the required nonempty $H$ without knowing $x$ or $B$. With fixed $D$ the number of tuples is polynomial in the public list size. The standard integral dynamic program for knapsack costs a polynomial in the list size and capacity. Rational profits may be added exactly because a common denominator can be chosen with bit length at most the sum of input denominator bit lengths. Return the candidate containing a listed term in the greatest number of formulas. This test is directly computable from the lists. The stated lower bound follows from $x\le1$.
 ∎



**Application to public compressions.**

For Hirahara's local source, the proof of Theorem 5.2 gives a fixed $D$, threshold $\theta=\nu D$, and $w(x,a)$ equal to the number of constraints that query position $x$, at most $\nu$. Parties with zero weight there occur in no listed accepting term and can be discarded. See [Hirahara, proof of Theorem 5.2](https://eccc.weizmann.ac.il/report/2022/119/download/). On a successful YES instance the Revision 5 inequalities produce a set of cost at most $W=g\theta$ that contains mass at least $x\nu$. With the public list built for (9.14) one may use $`x=(\bar r-5/g)_+^2/\bar K`$; with its clipped list in (9.15), $`x=(\bar r-\bar\delta_{\rm real}-6/g)_+^2`$. On a NO instance no set of cost at most $W$ satisfies more than $1/g$ of the formulas. Consequently a uniform YES guarantee $x\gg g^{-1/D}$ suffices for the deterministic test. This includes fixed positive correlation with $\bar K=o(g^{1/D})$ in (9.14), and $`\bar r-\bar\delta_{\rm real}\gg g^{-1/(2D)}`$ in (9.15). Existence of an encoder meeting such a guarantee on every sufficiently large YES input, under the other hypotheses of monograph Theorem 9.10, implies $\mathrm P=\mathrm{NP}$ by the same source reduction. The rounding procedure starts from the public lists; it does not produce an encoder.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 3](page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 4 of 4 · [Partial tables, total writers and unrestricted sharing, page 1 →](../03-partial-tables-and-writers/page-1.md)

<!-- navigation:end -->
