<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 4 · [Page 3 →](page-3.md)

# Part 2. A conditional reduction to one ordinary MCSP instance

<!-- navigation:end -->

<a id="records-imagecompletions"></a>

### 2.5  What a full auxiliary address reveals on the record tables

An image of the demi-bit causes a concrete completeness failure for the unfiltered construction. On an explicit YES hypergraph with a one-vertex cover, **every image slice of the original table needs $\Omega(N/\log N)$ ordinary gates**. Replacing all image slices by zeros makes the range predicate readable through one fixed, honest header. A broader obstruction covers graph-dependent rules for assigning labels on an image slice from the endpoint decryptions. The next theorem uses the actual seed-dependent truth tables to cover publicly accessible readouts that retain average accuracy on each YES edge. [Seed-dependent theorem](#records-seeddependentslices)


<a id="records-imagecompletions--model"></a>

#### Model

Use the compact, perfectly complete record proof for a $`\tau`$-uniform hypergraph $E$ on $n$ vertices. Write $N=n\lambda=2^k$, with $\tau$ fixed, $\lambda$ a sufficiently large power of $n$, and $f(v,u)$ the raw key. At the required fixed deterministic clock the key has addresswise description length at least $\delta N$. Its XOR-amplified pad at $v$ is $`H(v,r)=\bigoplus_{i=1}^{p} f(v,r_i)`$, where $p$ is a fixed positive integer. An endpoint with ciphertext $c$ decrypts to $c\oplus H(v,r)$. The public relation admits a witness for consistent decryptions or for $y=g(w)$. Given the latter witness, the honest prover with fixed coins produces an accepted proof for *every* header, in time polynomial in its compact length. At a fixed $\tau$ this is $\mathrm{poly}(k)$. [Original construction and clock](page-1.md#records-conditional-reduction) · [Hirahara–Ilango, Lemma III.5 and §V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

Take the usual cover gap, with NO cover number at least $(1-\gamma/\tau)n$, and $\tau$ sufficiently large that $\gamma/\tau\lt \delta/2$. At the record YES cutoff, the explicit description of an ordinary gate list has at most $\delta N/3$ bits by the original choice of $\tau$. The same condition may be imposed at any required fixed multiple of the cutoff by increasing $\tau$. All comparisons below are for sufficiently large $n$.


<a id="records-imagecompletions--the-native-image-slices-on-a-yes-star"></a>

#### The native image slices on a YES star

Use the $\tau-1$ largest vertex IDs as anchors. For each other vertex $v$, include the edge consisting of $v$ and all the anchors. Any one anchor covers every edge. In increasing vertex order, $v$ is the first endpoint of its edge. Fix any image word $y=g(w)$ and any honest prover tape, for example all zeros. A native record on an accepted proof returns the first endpoint's decryption.

Store the $n$ bits $`a_v=f(v,0)`$. To read $f(v,u)$ for a nonanchor $v$, use seed $(u,0,\ldots,0)$ at $v$ and ciphertext $`((p-1)\bmod2)a_v`$. Set the other seeds and ciphertexts to zero. Generate the accepting proof using $w$ and query the proposed circuit for this slice. Its answer is exactly $f(v,u)$, regardless of consistency. Supply the $(\tau-1)\lambda$ missing anchor bits literally. Thus the key description length is bounded by the circuit's gate-list description plus

```math
n+(\tau-1)\lambda+O(k)=o(N).
```

Every image works, including the uniformly available $g(0^d)$. Each record address can be generated in $\mathrm{poly}(k)$ time after retrieving the baseline. Advice scans and the one candidate-circuit evaluation fit the original fixed polynomial decoding clock. A size-$`s`$ conventional gate list on $O(k)$ inputs costs $O((s+1)\log(s+k+2))$ bits, giving the claimed $\Omega(N/k)$ lower bound and violation of the designated cutoff. One image slice exposed by fixing $O(k)$ selector bits already gives this obstruction for a combined target. The honest diagnostic rows for distinct $(v,u)$ have distinct headers. If the exposed slice is edited on at most $\epsilon N$ arbitrary rows, storing the rank of the resulting error set costs at most $`H_2(\epsilon)N+O(k)`$ further bits, for $0\le\epsilon\lt 1/2$. The contradiction still holds whenever this charge and the gate-list charge together stay strictly below $\delta N$ by a constant fraction.


<a id="records-imagecompletions--masking-image-words-to-zero"></a>

#### Masking image words to zero

Now consider any nonempty graph. Suppose a proposed table on $(y,x,\pi)$ agrees with the native table at every nonimage $y$, and is zero at every image. Fix a valid edge and one header for which every endpoint decrypts to one. Hardwire this header and one $`O(k)`$-bit consistency witness. With a fixed honest tape generate $`\pi=P(y,x,w_{\rm cons})`$. The consistency branch is true for *every* $y$. Perfect completeness gives

```math
T(y,x,P(y,x,w_{\rm cons}))=\mathbf 1[y\notin\mathrm{im}g].
```

The composed preprocessor costs $\mathrm{poly}(k)$ ordinary gates at the original fixed parameters. Under H3 an exact circuit for the off-range predicate has more than $2^{\alpha d}$ gates, since it rejects the entire image and accepts at least half the universe. Hence $`C(T)\gt 2^{\alpha d}-\mathrm{poly}(k)`$, including on nonempty YES graphs. This argument charges the *entire synthesized circuit*. It works even if the implementation shares gates between masking and decryption. If every image slice is a constant that may vary arbitrarily with $y$, use two fixed honest headers with respective unanimous labels zero and one. XOR their observed answers. The result is again exactly the off-range predicate and gives $`2C(T)+\mathrm{poly}(k)\gt 2^{\alpha d}`$. [Demi-bit assumption](page-1.md#records-conditional-reduction)


<a id="records-imagecompletions--a-graph-dependent-choice-of-how-to-label-inconsistent-decryptions"></a>

#### A graph-dependent choice of how to label inconsistent decryptions

Suppose a polynomial-time target writer exposes a publicly accessible image branch, for example $y=g(0^d)$. On that branch with the fixed honest preimage proof, its answer may be any Boolean rule

```math
A_{E,e}(b_1,\ldots,b_\tau),\qquad
A_{E,e}(0^\tau)=0,\quad A_{E,e}(1^\tau)=1,
```

where $b$ is the vector of endpoint decryptions. The rule can depend arbitrarily on the graph, source instance and edge. On these honest preimage-proof rows it depends on the decrypted bits only once the instance and edge are fixed. The assertion concerns all seed choices on those rows. All other proofs, other auxiliary words, and other coordinates may have arbitrary values.

**Theorem.** If this writer maps every YES graph from the gap reduction to a table whose ordinary circuit has gate-list description at most $\delta N/3$ and the protected evaluation time, then SAT is in P. Only this YES upper bound is needed. For the original certified H1, the implication contradicts key hardness because the hard key's bit-one language is in NP and a polynomial-time algorithm for it would give the protected fast evaluator with constant program length.

**Extract the support in ordinary polynomial time.** For each edge $e$, probe its complete $`\tau`$-input rule. Use zero seeds at each endpoint and set the ciphertexts to the desired decryptions XOR the baseline pads. The table writer can obtain the raw baselines by its uniform exponential-in-$`k`$ evaluator, which is polynomial in graph size. Compute the specified public proof from the preimage on every probe. There are $2^\tau$ probes per edge. A vertex is essential on the edge if toggling its coordinate changes at least one result. Let $U$ be the union of these vertices. Each edge has an essential input because the two unanimous labels differ, so $U$ is a vertex cover. In particular every NO input satisfies $|U|\ge(1-\gamma/\tau)n$.

**Bound the size of this support on YES.** For each $v\in U$, store one edge, a setting of the other $\tau-1$ decryptions that witnesses essentiality, and the output when $`v`$'s decryption is zero at that setting. This costs $`O_\tau(n\log n)`$ bits in total. Give the key decoder the $n$ baselines, the $(n-|U|)\lambda$ bits outside $U$, and the candidate circuit. At an address $(v,u)$ in $U$, set $`v`$'s seed and ciphertext exactly as in the star proof. For each other vertex set its seed to zero and choose its ciphertext to realize the stored decryption. Supply the public preimage proof. At the witnessing setting, a single Boolean bit has a nonconstant unary restriction, either the identity or its complement. Thus the circuit answer XOR the stored output at zero equals $f(v,u)$. This avoids computing the full graph or its aggregator inside the protected decoding clock.

The description length on YES is at most $\delta N/3 + (1-|U|/n)N + o(N)$, where the last term includes vertex metadata and self-delimiting encoding. If $`|U|\gt (1-\delta/2)n`$, the resulting length is at most $5\delta N/6+o(N)$, contradicting hardness. The same argument allows the threshold $1-\delta/2$ to be replaced by any fixed threshold strictly above $1-2\delta/3$. A fixed rational strictly between $1-\delta/2$ and $1-\gamma/\tau$ therefore separates all sufficiently large YES and NO source instances by the polynomial-time computed size of $U$. Finitely many exceptional graph sizes are decidable directly.

The proof includes graph-dependent first-endpoint choices, majority and parity when they preserve both unanimous labels, and selectors described implicitly by the output truth table. The seed-independence assumption is substantive. For example, on a YES instance the unknown small cover defines a cheap extension that evaluates the public verifier and, upon acceptance, decrypts at its chosen covered endpoint. Giving a uniform writer a way to choose such supports would already distinguish the cover gap. Completions whose image-branch values depend irreducibly on seed addresses, proofs, or ciphertexts beyond their decryptions lie outside the support theorem.

[Finite replay of the support and key-bit reconstruction](../../sources/rounds-9-12.md#src-round11-records-check-image-completions-py)

<a id="records-seeddependentslices"></a>

### 2.6  Recovering a vertex cover from a seed-dependent accessible record slice

In the single-query record construction, a writer that keeps a publicly accessible image slice can change all its labels on inconsistent headers. It can make the new labels depend arbitrarily on ciphertexts, seed addresses and proof contents. Suppose that on each YES graph the printed table is cheap and, on every edge, that public slice predicts the bit of a uniformly sampled *unanimous* record with probability at least $3/4$. Under the construction's certified hard-key premise these two guarantees give a deterministic polynomial-time algorithm for SAT. The theorem makes no promise about the writer's output on NO. It strengthens the earlier support argument for seed-independent rules. [Previous image-slice calculation](#records-imagecompletions) · [Record parameters and protected clock](page-1.md#records-conditional-reduction)


<a id="records-seeddependentslices--hypotheses-and-scope"></a>

#### Hypotheses and scope

Take the $`\tau`$-uniform gap graphs and raw $`n`$-by-$`\lambda`$ key from the conditional reduction. Let $N=n\lambda=2^k$. At the fixed clock of its raw reconstruction the addressed word has description complexity at least $\delta N$. Its whole table can be generated in deterministic time polynomial in the graph scale by the two-sided certificate evaluator. The reconstruction clock may be smaller than that generation time. Let $`H_v(r)`$ be the amplified row on a uniform seed. For $\tau$ fixed, the tuple of $\tau$ seed addresses has $O(k)$ bits. The amplifier has the reconstruction guarantee of Hirahara and Ilango, Lemma III.5, at prediction advantage $1/(5\tau)$ and raw error $1/\tau$. The NO cover size is at least $(1-\gamma/\tau)n$. Choose $\tau$ so that $`\gamma/\tau+h_2(1/\tau)\lt \delta/3`$, as in the conditional proof. [Hirahara and Ilango, Lemmas III.3, III.5 and V.5](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

Let $`T_E`$ be the deterministic writer's single ordinary full table. For an edge $e$, its seed tuple $r$ and ciphertexts $c$, let $`D_e(r,c)`$ be a bit accessible from $`T_E`$. In the image application it is one lookup at a known $y=g(0^d)$, with the proof computed from that public preimage and a fixed honest prover tape. The preimage prover can run on *every* header. More generally a fixed polynomial-in-$`k`$ computation with queries to $`T_E`$ and public edge data suffices. The computation used by the short-program decoder gets no external key bits. Any graph metadata it needs must fit the original clock and description budget. The complete gap graph costs $O(n^\tau\log n)=o(N)$ at the chosen scale. The decision algorithm that analyzes the printed table may generate the entire key independently. These two computations have different inputs and clocks.

On YES assume the table has an ordinary circuit with description length at most $\delta N/3$ that can be evaluated in the standard protected time. Also assume for every edge
```math
\Pr_{r,\beta}[D_e(r,H(r)+\beta{\bf1})=\beta]\ge3/4 ,
```
where $\beta$ is a fair bit and $`H(r)=(H_{v_j}(r_j))_{j=1}^\tau`$ for that edge. Here and below the addition in data vectors is XOR. These assumptions allow all inconsistent-record answers and their implementation to depend on the full header. They also allow the honest-record error to be distributed differently on each edge. The cheapness and accuracy need to hold on the same YES table.


<a id="records-seeddependentslices--selecting-a-vertex-without-knowing-a-minimum-circuit"></a>

#### Selecting a vertex without knowing a minimum circuit

For $`s\in\{0,1\}^\tau`$ define $`g_e(s)=\mathbb E_r D_e(r,s+H(r))`$. Honest accuracy equals $`(1+g_e({\bf1})-g_e(0))/2`$. Along the fixed path $`0=s_0,s_1,\ldots,s_\tau={\bf1}`$ that flips slots in their header order, choose the slot $i(e)$ with largest signed increase $`g_e(s_i)-g_e(s_{i-1})`$, breaking ties by the first index. On YES this increase is at least $1/(2\tau)$. On every input a slot is chosen for every edge, regardless of the signs. Consequently $`U=\{v_{i(e)}:e\in E\}`$ is always a vertex cover. The writer's high-level description, the raw-key evaluator and the explicit table let a deterministic polynomial-time algorithm compute these means exactly by enumerating $r$. It never searches for a circuit computing $`T_E`$.

Fix an elected vertex of a YES graph, one edge electing it, and the corresponding step of the path. By averaging, there are fixed seeds and fixed ciphertexts at the other slots such that the mean difference over the elected seed alone is at least $1/(2\tau)$. The two plaintext vectors coincide at all other slots, so the same fixing works for both. Write $`D_b(r_i)`$ for the public readout with actual ciphertext $b$ at slot $i$, all the other data now fixed, and the proof recomputed on the resulting header. The difference reads
```math
\mathbb E_{r_i}\left[D_{1+H_i(r_i)}(r_i)-D_{H_i(r_i)}(r_i)\right]\ge 1/(2\tau),
```
where $D$ takes ordinary numerical values zero and one in the subtraction. For a fair bit $b$, the guess $`b+D_b(r_i)`$ (XOR) agrees with $`H_i(r_i)`$ with probability exactly one half plus half this mean difference. At least one fixed $b$ therefore gives a predictor of advantage at least $1/(4\tau)$. It depends on the circuit of $`T_E`$, the public preprocessor, the edge and only polynomially many bits in $k$ of row-specific advice. In particular it works even if the writer rearranges the inconsistent answers separately for each seed.


<a id="records-seeddependentslices--the-cutoff-forces-a-cover-gap"></a>

#### The cutoff forces a cover gap

Apply the amplifier reconstruction to every elected row. A single shared circuit description serves all the predictors. Per elected vertex, hardwire its chosen edge, fixed headers, the prediction bit and the reconstruction advice. This gives a raw-row predictor correct on at least $1-1/\tau$ of its $\lambda$ addresses. Encode the error positions at cost at most $`\lambda h_2(1/\tau)+O(\log\lambda)`$ per such row, store the unelected rows literally, and record the vertex flags and parsing information. With $u=|U|$ the exact raw-key description has length at most
```math
\delta N/3+(n-u)\lambda+u\lambda h_2(1/\tau)+o(N).
```
Time to recover a single addressed bit is within the original protected clock. With unit-cost calls to the circuit, the public preprocessing and the per-row reconstruction need only $`\mathrm{poly}_\tau(k)`$ time and calls. Simulate the circuit at its fixed evaluation clock and use the polynomial-time combinatorial unranking from the original proof to recover error positions. This simulation uses the hardwired fixings directly. It never computes $`g_e`$, searches through the public table for influences, or regenerates other parties' keys.

The key lower bound gives $`u/n\le (1-2\delta/3+o(1))/(1-h_2(1/\tau))`$ on YES. The choice of $\tau$ leaves a constant gap between that ratio and $1-\gamma/\tau$. On NO the computed set covers the graph, so its size is at least the latter fraction. Comparing with any fixed rational in the gap decides the NP-hard promise in deterministic polynomial time. Finitely many exceptions can be handled directly. Only the certified hard-key and reconstruction premises enter the proof. It applies to a public accessible readout irrespective of how the rest of the output is labeled.

If the public preimage prover uses fresh $\mathrm{poly}(k)$ coins and the $3/4$ hypothesis holds after averaging over them, the same argument gives $\mathrm{NP}=\mathrm{RP}$. Estimate each of the $\tau+1$ means per edge to accuracy $1/(100\tau)$ by polynomially many independent samples and use the same largest-difference rule. Simultaneous success has probability at least $2/3$. An elected true difference then exceeds $`1/(2\tau)-4/(100\tau)\gt 2/(5\tau)`$. Fix the random tape together with the other seeds for each predictor, so its advantage exceeds $1/(5\tau)$. Accept only on a small computed cover. This algorithm has one-sided error since every output set covers every graph. A source with an inaccessible proof of consistency or with no public readout of the honest labels falls outside this conclusion.

Under the full certified-key assumption, even the randomized-tape version gives $\mathrm P=\mathrm{NP}$. The key language lies in $\mathrm E$ and its deterministic protected clock can evaluate ordinary gate lists. A circuit of size $o(2^k/k)$ would give a description of $o(2^k)$ bits at that clock. Thus some language in $\mathrm E$ requires exponential circuit size at every sufficiently large arity. The Impagliazzo–Wigderson derandomization gives $\mathrm P=\mathrm{BPP}$ under that hypothesis. The same key language belongs to $\mathrm{NP}$ by its certificates and lies outside $\mathrm P$ by its stipulated hardness. Hence the claimed cheap, accurate, accessible YES writer is incompatible with the baseline key assumption. This consequence uses the all-large-lengths uniform key language. The extraction and one-sided decision argument alone need only the premises stated above at the relevant parameters. [Impagliazzo and Wigderson, STOC 1997](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf)

The finite Lean proof checks telescoping and the exact two-ciphertext prediction identity on every finite multiset of pad bits and responses. It verifies that one fixed ciphertext choice attains the mean guarantee. A separate exhaustive computation checks the selection with genuinely seed-dependent responses. [Finite proof](../../sources/rounds-9-12.md#src-round11-records-maskinfluence-lean) · [Finite calculation](../../sources/rounds-9-12.md#src-round11-records-check-seed-dependent-py)

<a id="records-globalseed"></a>

### 2.7  One short seed for every source input of a length

The record construction gives a **uniformly computable polynomial-size list of candidate reductions** with the following guarantee. For any fixed $`c\gt 0`$, at least a $1-m^{-c}$ fraction of the candidates are each correct on **every** source input of length $m$. Each candidate writes one complete ordinary scalar MCSP instance, with its specified constant-factor gap. Thus one $`O(\log m)`$-bit length advice suffices. The source may be any language in $\mathrm{NP}\cap\mathrm{coNP}$, assuming the record hypotheses H1, H3 and H4. For SAT the same result holds with the additional oracle-circuit hardness premise given below. Neither conclusion assumes the independent hard hitting word H2.

The seed is chosen once per length. This is stronger than having an independently successful random reduction on each fixed input, and improves the earlier $`O(m)`$-bit length advice. The argument does not identify a successful seed in deterministic polynomial time without an oracle. [Earlier finite-list reduction](page-4.md#records-finitelists) · [Record construction](page-1.md#records-conditional-reduction)


<a id="records-globalseed--a-predicate-on-the-entire-list"></a>

#### A predicate on the entire list

Fix the gap $h$. Reduce the source language to SAT and then to the gap vertex-cover instances. Pad the graphs at each source length $m$ to one common power-of-two order polynomial in $m$, as in the earlier reduction. Let $d=\Theta(\log m)$ be the auxiliary seed length and $S$ the shared YES circuit budget. Enumerate the first $2^d$ nonimages of $`g_d`$ in lexicographic order, using all seeds of $`g_d`$ to compute its range. This yields a deterministic graph-polynomial dictionary. Every entry gives a YES slice of cost at most $S$ on YES. On a fixed NO input the fraction of indices whose slices have size at most $2hS$ is at most $p=2^{1-\alpha d}$. One may use a smaller fixed rational security exponent than $\alpha$ when computing the parameters.

Let $t=\lceil(2m+2)/(\alpha d-1)\rceil$ at sufficiently large lengths. A string $a$ of $td=O(m)$ bits selects $t$ entries. Concatenate their full slices, using one selector index, and set the final cutoff to $2S$. On YES one cover circuit serves all slices. The extra $O(td)$ gates for their hardwired auxiliary words fit in the remaining $S$ after the usual polynomial padding. On NO one slice of size greater than $2hS$ suffices by restriction. No image word is exposed, for any $a$.

Call $a$ bad if some NO source input has **all** its selected slices of size at most $2hS$. Under a uniform $a$, independence on each fixed input followed by a union bound over at most $2^m$ inputs gives $`\Pr[\mathrm{bad}]\le 2^m p^t\le 2^{-m-2}`$. This sufficient failure event may include tuples whose combined table is nevertheless hard.

For a source in $\mathrm{NP}\cap\mathrm{coNP}$, badness is one uniform NP predicate on $(1^m,a)$. Guess a length-$`m`$ input, an accepting witness for its NO status, and one ordinary circuit within the allowed cap for each selected slice. The verifier computes the reduced graph and the selected words, enumerates every row of every selected slice, and tests exact agreement. All guesses and all runs take polynomial time in $m$, with fixed exponents. For SAT the NO condition says that every assignment fails the guessed formula. This puts badness in $`\Sigma_2^{\mathrm P}`$ by existentially guessing the formula and the circuits and universally checking the assignment. Syntax for malformed source encodings is handled deterministically. The quantifier for the unavailable NO witness is precisely where the two source cases differ.


<a id="records-globalseed--generating-the-candidate-writers"></a>

#### Generating the candidate writers

H3 supplies a uniform E function, the off-range predicate of its demi-bit, with almost-everywhere exponential nondeterministic circuit hardness. Otherwise a small existential circuit would accept at least half the uniform outputs and reject the whole image. Such hardness also rules out small single-valued nondeterministic circuits for that function. Shaltiel–Umans, Definition 6.4 and Corollary 6.7 with footnote 15, give a deterministically evaluable generator with two-sided discrepancy against existential nondeterministic circuits. For test size polynomial in $m$, output length $td$, and error at most $m^{-c}/2$, its seed has $`O_c(\log m)`$ bits and it evaluates in $`m^{O_c(1)}`$ deterministic time. Increase the fixed target-size power to cover the verifier, output and inverse error. The exponentially hard E function only has to be evaluated at arity $`O_c(\log m)`$. [Shaltiel and Umans, §6.2–6.3](https://users.cms.caltech.edu/~umans/papers/SU01-final.pdf#page=31)

For SAT one sufficient alternative is an E language of circuit complexity $2^{\Omega(\ell)}$ at every large arity $\ell$, measured against circuits with gates for a fixed $`\Sigma_2^{\mathrm P}`$-complete language. Apply the relativized hardness-to-randomness construction of Klivans and van Melkebeek to that oracle. The badness test reduces to one such gate with polynomial preprocessing. The generator itself is evaluated in ordinary deterministic polynomial time from the hard E function's truth table on $`O_c(\log m)`$ bits. Equivalently the argument may directly assume this short-seed discrepancy generator for the stated test. H3 remains in the record proof that established $p$. [Klivans and van Melkebeek](https://pages.cs.wisc.edu/~dieter/Research/r-gni.html)

In either case, the fraction of seeds producing a bad tuple is at most $2^{-m-2}+m^{-c}/2\le m^{-c}$ at all large lengths. One good seed gives a length-advised polynomial-time many-one writer simultaneously for all inputs of that length. The YES circuit stores only the $t$ selected words and never computes the pseudorandom generator. The entire candidate family can be listed uniformly. A preprocessor that receives only $1^m$ can also find a good seed by making all polynomially many badness queries nonadaptively to NP in the first case, or to $`\Sigma_2^{\mathrm P}`$ in the SAT case. Finite exceptional lengths can be decided directly.

Concatenating every seed's candidate is a different operation. Its direct lookup budget includes all candidate lists, and its number of seeds depends on the polynomial verification cost for full slices, including their candidate circuits. The preceding bounds pay for one selected list and provide no gate-cost bound for that larger union. A uniform deterministic seed choice for SAT, or a way to afford that union in one ordinary table, remains missing.

[Finite verification](../../sources/rounds-9-12.md#src-round12-records-check-global-seed-py)

<a id="records-demi-bit-limit"></a>

### 2.8  A size–error limit for nondeterministic demi-bits

Let $`g_d:\{0,1\}^d\to\{0,1\}^{d+1}`$ have polynomial-size Boolean evaluation circuits. Suppose for all large $d$ every nondeterministic circuit of size at most $2^{\sigma d}$ which rejects the entire image of $`g_d`$ accepts at most a $2^{-\epsilon d}$ fraction of all outputs. For fixed $`\sigma\gt 0`$ and $0\lt \epsilon\lt 1$, this entails

```math
2\sigma+\epsilon\le1.
```

In particular the conditional reduction’s one-bit assumption, which sets $\sigma=\epsilon=\alpha$, requires $\alpha\le1/3$. The original generator assumption asks only for some positive exponent, so this leaves its existence open. The proof uses a nondeterministic circuit with nonuniform counts in addition to evaluating the given generator. The distinction matters because a circuit listing individual outsiders alone gives the weaker requirement $\sigma+\epsilon\le1$. [Tzameret and Zhang, definition of demi-hardness](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.95/LIPIcs.ITCS.2024.95.pdf#page=14)


<a id="records-demi-bit-limit--proof"></a>

#### Proof

The output space has $2^{d+1}$ words, at least half of them outside the image. For large $d$ take $q=\lfloor\epsilon d\rfloor-2$ and split the space by its first $q$ bits. Some prefix slice contains at least half outsiders. Fix such a prefix in the distinguisher. With $m=d+1-q$, the slice has $M=2^m$ positions and its outsiders occupy at least $`2^{-q-1}\gt 2^{-\epsilon d}`$ of the entire output space.

Split the slice into blocks of $B=2^{\lfloor m/2\rfloor}$ consecutive positions. Give the circuit, nonuniformly, the exact number of *distinct* image positions in every block. On input $y$ reject if the prefix does not match. Look up the count of $`y`$'s block. The nondeterministic witness has a mark and a $`d`$-bit seed for each of the block's $B$ positions. Check that the queried position is unmarked, that the number of marks equals the stored count, and that the seed for each marked position evaluates under $`g_d`$ to exactly that position. There is no injectivity requirement on $`g_d`$. Every verified mark denotes an actual image position, and equality of counts forces all image positions in that block to be marked. Conversely the true set of marks has a seed for each marked position. The accepted language is exactly the slice's outsiders.

An ordinary multiplexer for all count bits costs $O((M/B)\log(B+1))$ gates. Counting marks, checking the queried mark, running the supplied generator and comparing its output to the block prefix and suffix cost $B\mathrm{poly}(d)$ more. This gives a nondeterministic circuit of size

```math
2^{m/2}\mathrm{poly}(d)
 = 2^{(1-\epsilon)d/2}\mathrm{poly}(d).
```

The construction proves a contradiction whenever $`2\sigma+\epsilon\gt 1`$. At equality polynomial factors prevent this estimate from deciding the boundary. The count table and prefix may depend on $`g_d`$ and $d$, as permitted by security against nonuniform circuits. No efficient algorithm for finding an outsider is inferred from their existence.


<a id="records-demi-bit-limit--finite-verification"></a>

#### Finite verification

This check enumerates all 4,096 functions from four seeds to eight possible outputs, including noninjective functions. In each case it chooses a half-slice, uses one count per two-cell block and enumerates the permissible markings. It checks the accepted set directly against the actual image.

~~~python
from itertools import product

maps = decisions = 0
for values in product(range(8), repeat=4):
    image = set(values)
    first = max((0, 4), key=lambda a: sum(i not in image for i in range(a, a + 4)))
    marked = [{z for z in range(2) if first + 2 * j + z in image} for j in range(2)]
    counts = [len(s) for s in marked]
    assert sum(1 for i in range(first, first + 4) if i not in image) >= 2
    for y in range(8):
        accept = False
        if first <= y < first + 4:
            block, pos = divmod(y - first, 2)
            for mask in range(4):
                witnesses = all(
                    not ((mask >> z) & 1)
                    or any(value == first + 2 * block + z for value in values)
                    for z in range(2)
                )
                if not ((mask >> pos) & 1) and mask.bit_count() == counts[block] and witnesses:
                    accept = True
        assert accept == (first <= y < first + 4 and y not in image)
        decisions += 1
    maps += 1
assert (maps, decisions) == (4096, 32768)
print(maps, decisions)
~~~

<a id="records-onequery"></a>

### 2.9  One explicit MCSP query with polynomial advice

Assume the three hypotheses of Hirahara and Ilango's Theorem V.7. For every fixed gap factor $g\ge 1$, SAT has a deterministic quasipolynomial-time many-one reduction with polynomial advice to explicit, total, single-output gap MCSP with factor $g$. The advice depends only on input length. The ordinary exact MCSP answer also distinguishes the outputs at their designated cutoffs. The construction uses a common cover circuit for a polynomial-size subfamily of the published queries. A uniform polynomial-time reduction remains open. [Hirahara and Ilango, FOCS 2025, §§IV–V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)


<a id="records-onequery--the-query-family-and-its-verifier"></a>

#### The query family and its verifier

Use the source's hard gap for vertex cover of $`\tau`$-uniform hypergraphs $E$ on $n$ vertices, with $\tau$ a sufficiently large constant. Set $\lambda\asymp n^{c\tau}$ for a sufficiently large constant $c$. The three assumptions give subexponentially secure SAT NIWIs, an almost-everywhere subexponential nondeterministic circuit lower bound for coNP, and an almost-everywhere lower bound $\delta 2^m/m$ on ordinary circuits for a language in $\mathrm P^{\mathrm{NP}}/\mathrm{poly}$. Choose one of the hard SAT-oracle circuits on $m=\Theta(\log n)$ bits supplied by V.6–V.7 as advice. It yields a function $f$ on $`[n]\times[\lambda]`$ with $\Omega(n\lambda)$ polynomial-time-bounded Kolmogorov complexity. To allow $\lambda$ to be a power of two without losing the lower bound under truncation, choose such a $\lambda$ and let $`m=\lceil\log_2(n\lambda)\rceil`$. One half of the length-$`2^m`$ hard table has complexity $\Omega(2^m)$, since short programs for both halves can be joined by selecting on the first bit, with polynomial time overhead. Choose the source hardness time bound to cover this simulation. Put this half first and append zeros through length $n\lambda$. Its SAT-oracle circuit restricts the first input bit of the hard circuit and tests the end of the chosen half. The choice of the half costs one advice bit. Let $H$ be the source's amplified table. Its second coordinate ranges through $`[\lambda']`$, where $\lambda'=\lambda^{O(\tau^2)}=\mathrm{poly}(n)$.

For a formula $\psi$ and header $`x=(e,(r_v,c_v)_{v\in e})`$, the original function $`F_{\psi,E}(x,\pi)`$ returns zero unless $e\in E$ and the NIWI verifier accepts $`\psi\lor\phi_x`$ with proof $\pi$. On acceptance it returns $`c_w\oplus H(w,r_w)`$ for the first vertex $w$ of the edge. The consistency formula $`\phi_x`$ is satisfiable exactly when the decrypted bits coincide throughout the edge. For an **unsatisfiable** $\psi$, verifier acceptance forces this consistency. A YES graph therefore admits the V.2 circuit that computes the same bit using the first vertex in a fixed small cover. Its bound is $`S_0=O(n\lambda/(\tau\log\lambda))`$. The cover, its circuit for the restricted hard keys, the edge-membership test and the generator for the consistency formulas are independent of $\psi$. The verifier can take the bits of $\psi$ as ordinary inputs within the same bound, since its variable-input size is polynomial in the formula and proof lengths. This is precisely where the reduction uses the form of the published queries. [Hirahara and Ilango, §V-A and Lemma V.2](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)


<a id="records-onequery--one-unsatisfiable-formula-for-several-no-graphs"></a>

#### One unsatisfiable formula for several NO graphs

Choose a polynomial simulation time $t$ large enough to evaluate encodings of every gate list up to the desired constant times $`S_0`$ on a supplied address. The lower bound for the time-bounded complexity of $f$ is chosen for the corresponding polynomial as in V.7. Fix $b=\Theta(n\lambda)$ strictly below the lower bound in V.5. The source obtains this margin by choosing $\tau$ sufficiently large compared with $\gamma$ and $1/\delta$. Fix a formula length $L=(\log n)^{O(1)}$ in the hardness regime described in V.7. Increasing the constant in this choice ensures both the NIWI security requirement and the nondeterministic UNSAT size bound used below. All formulas in the following lists have this same encoding length.

For every fixed NO graph $E$, there is a nondeterministic circuit $`D_E`$ on these formula encodings of size $B=\mathrm{poly}(n,\lambda',t,L)$ with two properties.

- $`D_E`$ rejects every satisfiable formula.
- $`D_E`$ accepts every unsatisfiable $\psi$ for which $`F_{\psi,E}`$ has an exact $`t`$-time program of length less than $b$.

These are the one-sided properties of the tester in the proof of V.3, which hold before the paper assumes all unsatisfiable slices are easy. Guess a program shorter than $b$ and require it to predict the secret correctly on at least 95 percent of independently sampled tests at each edge. Use the hardwired tables and witnesses of V.3 to generate tests. For a satisfiable $\psi$, V.5 says that every guess has an edge with success probability below 90 percent. An exact program succeeds at every possible honest test by V.4. Take $O(b+L+\log(|E|+2))$ independent tests per edge with a large enough constant. A Chernoff bound and a union bound over formula encodings, program strings and edges give fixed coins that reject all satisfiable inputs. Each exact program still passes. Every size here is polynomial in $n$ for fixed $\tau$ and fixed choices of exponents. On malformed strings use the syntax convention of the chosen UNSAT language, handled by a polynomial-size parser. [Hirahara and Ilango, Lemmas V.3 and V.5 and Proposition V.4](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

Choose $L$ so that UNSAT on the designated length requires more than $k(B+1)+\mathrm{poly}(L)$ nondeterministic gates for $k=4(L+1)$. This is compatible with $L=(\log n)^{O(1)}$, since the lower bound inherited by UNSAT in V.7 has the form $2^{L^{\eta}}$ for a fixed $`\eta\gt 0`$. The hardness test applies to valid formula encodings. Adding the parser accounts for the convention on other strings.

**Joint hardness.** Given any $k$ NO graphs $`E_1,\ldots,E_k`$, there is an unsatisfiable $\psi$ for which every $`D_{E_j}`$ rejects. Otherwise their OR decides UNSAT on this length, since each rejects all satisfiable formulas. The OR has at most $k(B+1)$ gates before syntax handling. Rejection implies that $`F_{\psi,E_j}`$ has no exact $`t`$-time program of length below $b$. Encoding a binary circuit of $u$ gates on the published $`O(\mathrm{polylog}\,n)`$-bit address costs $`O((u+1)\log(u+\mathrm{polylog}\,n+2))`$ bits. Consequently every such slice has circuit size $\Omega(n\lambda/\log(n\lambda))$. By the same choice of a sufficiently large fixed $\tau$ as in V.7, make this bound larger than $`2gS_0`$, with slack for the new lookup below.


<a id="records-onequery--a-list-that-works-for-every-graph-at-the-length"></a>

#### A list that works for every graph at the length

For any probability distribution $\mu$ on the finite nonempty class of NO graphs, some unsatisfiable $\psi$ makes $`D_E`$ reject with probability at least $2^{-L/k}$ over $E\sim\mu$. Indeed, put $`p=\max_\psi\Pr_{E\sim\mu}[D_E(\psi)=0]`$, taking the maximum over unsatisfiable length-$`L`$ formulas. On $k$ independent draws the probability that some such formula is rejected by all detectors is at most $2^L p^k$. Joint hardness makes this probability one. Here $`2^{-L/k}\gt 2^{-1/4}\gt 0.84`$. Applying finite minimax to the rejection indicator gives a distribution on unsatisfiable formulas for which **each** NO graph has rejection probability at least $2^{-L/k}$.

Draw a power-of-two number $r=O(1+\log M)$ of formulas from this distribution, where $M\le 2^{n^\tau}$ is the number of NO graphs. Pick the constant in $r$ large enough that a Chernoff bound and a union bound over $M$ graphs give a list from which **every** NO graph gets at least a $2/3$ fraction of hard slices. This list uses $O(n^\tau L)$ bits of advice and can contain repeated formulas. If there are no NO graphs, the list can use one fixed unsatisfiable formula. In particular, with this advice and $`\log_2 r=O(\log n)`$ random bits, one can output one original unmodified query, succeeding with probability one on YES and at least $2/3$ on NO. This sampling result concerns the advised distribution. The proof does not give a uniform efficient sampler for it.

Define the single table $`G_E(i,x,\pi)=F_{\psi_i,E}(x,\pi)`$. At a YES graph, retrieve the formula $`\psi_i`$ with a binary multiplexer tree using $O(rL)$ gates and reuse the common V.2 circuit. The function has size at most $`S_0+O(rL)`$. At a NO graph, fix $i$ to an index where $`D_E`$ rejects. The resulting restriction is a hard original slice. Fixing input bits costs no gates in the full binary basis. Choose $c$ so that $`rL=o(S_0)`$, and use a cutoff bounding $`S_0+O(rL)`$, for example $`2S_0`$ for large $n$ with the fixed explicit constant in the V.2 bound. Finitely many small input lengths can be decided directly. The gap is at least the prescribed $g$.

The index adds $O(\log n)$ address bits. The original NIWI proof coordinate has length $\mathrm{poly}(L,q\tau)=(\log n)^{O(1)}$ from §V-A, so the guaranteed table length and time to write it are $2^{(\log n)^{O(1)}}$. Given the advised oracle circuit, constructing its specific generator and evaluating its SAT gates by exhaustive search also takes quasipolynomial time. Equivalently, its polynomial-length truth table and generator can be included in the advice, making each output row evaluable in polynomial time while retaining the same explicit output bound. To follow the usual advice convention for SAT inputs of each bit length, supply the advice for all possible hypergraph vertex counts produced at that length. Their maximum and their number are polynomial because $\tau$ is constant. This adds only a polynomial factor.

**Advice in the original SAT input length.** A single list of $O(N)$ formulas suffices for SAT inputs of bit length $N$. Let $P(N)$ be a fixed polynomial upper bound on the vertex count produced by the source reduction. Choose one power of two $n'\ge P(N)^2$ within a factor of two of this bound. For a graph on $n\le P(N)$ vertices, form $d=\lfloor n'/n\rfloor$ disjoint copies and fill the last $u=n'-dn\lt n$ vertices with isolates. Minimum cover size multiplies by $d$. Its YES upper fraction is at most $\gamma/\tau$, and its NO lower fraction is at least $(1-u/n')(1-\gamma/\tau)\ge 1-(\gamma+1)/\tau$ for large $N$, since $u/n'\le 1/\sqrt{n'}$. Choose $\tau$ for $\gamma+1$ at the start. The construction is polynomial time and all source instances at this length now use the same vertex count. With $\lambda$ a power of two as well, $n'\lambda$ requires no truncation. There are at most $2^N$ NO graphs in the image at length $N$, so the sampling and union bound give $r=O(N)$. Supplying only the small hard SAT-oracle circuit and this formula list uses $O(N(\log N)^{O(1)})$ advice bits. The writer computes the generator and its key values in quasipolynomial time from the advised circuit. If a source encoding permits the empty graph, that case is decided directly before replication.

Reading the raw formula bits as a selector over *all* encodings does not give the V.2 bound. If $\psi$ is satisfiable, a proof using its own witness can accept even when $`\phi_x`$ is false. The selected vertex in the YES cover can then decrypt a different bit from the first vertex. Masking those indices by explicitly deciding UNSAT is cheap for a quasipolynomial-time table writer, but an independent circuit implementing that mask on all length-$`L`$ formulas exceeds the chosen cutoff by the assumed hardness. Likewise, treating every candidate SAT-oracle circuit as an address changes the key function whose cover restriction V.2 hardwires. The common decoder established above applies after choosing one hard circuit for the length. A uniform method for choosing suitable keys and formulas, and control of the NIWI proof-coordinate length at $O(\log n)$, are the outstanding steps on this route.


<a id="records-onequery--what-an-explicit-short-proof-coordinate-would-have-to-preserve"></a>

#### What an explicit short proof coordinate would have to preserve

Fix the chosen amplified keys, an unsatisfiable $\psi$, and a graph $E$. Consider a public polynomial-time decoder $P(x,u)$ that expands a short string $u$ into a proposed NIWI proof. Count all its advice in the length $a$ of its description. Suppose $`|u|\le d\log_2(n+2)`$ for a fixed $d$. For an edge $e$, draw the honest header by choosing independent uniform $`r_v`$ and a fair bit $b$, then setting $`c_v=b\oplus H(v,r_v)`$ on the edge. Say that a header is covered if at least one such $u$ gives an accepted proof for $`\psi\lor\phi_x`$. Put $\epsilon=1/(5\tau)$ as in HI's amplifier, and let $\rho$ be the fraction of isolated vertices. If every edge has coverage at least $2\epsilon$, then

```math
K^T(f)\ \le\ a+\bigl[\rho+(1-\rho)h_2(\epsilon)\bigr] n\lambda+o(n\lambda),
```

where $`h_2`$ is binary entropy and $T$ is polynomial in $n$ for the fixed decoder clock and $d$. Choose the time bound in the initial key-hardness construction large enough for this reconstruction. On a NO graph, its nonisolated vertices form a cover, hence $\rho\le\gamma/\tau$. For sufficiently large fixed $\tau$, the hard-table lower bound $K^T(f)\ge\delta' n\lambda$ therefore forces $a\ge (\delta'/2)n\lambda$. In a polynomial gate list representation this costs $\Omega(n\lambda/\log(n\lambda))$ gates. Choose $\tau$ as in the gap amplification so this dominates the YES cutoff.

To prove the inequality, fix a nonisolated vertex $v$ and one incident edge. Averaging gives values of $b$ and of the other vertices' seeds on that edge for which covered headers occur at least $2\epsilon$ of the time as $`r_v`$ varies. Record these choices, the edge and the other vertices' amplified bits in $O(\tau\log(n\lambda'))$ bits. Holding the other ciphertexts at their honest values, try both possibilities for $`c_v`$ and enumerate all short $u$. Since $\tau\ge 2$, changing just the honest $`c_v`$ creates inconsistent decryptions. Both disjuncts of $`\psi\lor\phi_x`$ are then false, and perfect soundness rules out every proof. Thus any successful trial recovers $`H(v,r_v)=c_v\oplus b`$. On the remaining inputs use the better of the two constant guesses, recorded in one bit. The resulting predictor has accuracy at least $1/2+\epsilon$ for $H(v,\cdot)$. Construction of each $`\phi_x`$ uses the same generator from §V-A, whose description costs $O(Q'\log Q')=o(n\lambda)$ for fixed $\tau$.

Apply HI's Lemma III.5 to this predictor, reusing the single decoder and generator as oracles in all vertex programs. Its uniform reconstruction adds $\mathrm{poly}(\log\lambda,\tau)$ bits per vertex and gives accuracy at least $1-\epsilon$ for $f(v,\cdot)$. Each such row can be made exact by recording the error positions with at most $`\lambda h_2(\epsilon)+O(\log\lambda)`$ bits. A combinatorial rank encoding allows polynomial-time decoding since $\lambda=\mathrm{poly}(n)$. Give isolated rows literally and record their identities in $n$ bits. This proves the bound. It addresses expansions preserving the stated honest-header coverage. Other constructions for a short address could use a different soundness argument. [Hirahara and Ilango, Definition III.1, Lemma III.5 and §V-A](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

<a id="records-rangesampler"></a>

### 2.10  Sampling one Hirahara–Ilango query from a demi-bit

Assume subexponentially secure SAT noninteractive witness-indistinguishable proofs as in Hirahara and Ilango, their almost-everywhere circuit lower bound $\mathrm P^{\mathrm{NP}}/\mathrm{poly}\not\subseteq\mathrm{i.o.}\text{-}\mathrm{SIZE}(\delta 2^m/m)$ for some $`\delta\gt 0`$, and an almost-everywhere demi-bit in $\mathrm P/\mathrm{poly}$. For each fixed gap $h\ge1$, there is a randomized quasipolynomial-time reduction with polylogarithmic advice that writes **one original explicit MCSP table and its cutoff**. Every output on a YES input has circuit size at most the cutoff $S$. On a NO input the probability that the output has size at most $hS$ is smaller than every inverse polynomial in the source input length. If the two advised circuit descriptions specified below can be generated in deterministic quasipolynomial time, the reduction is uniform. The output length remains quasipolynomial. [Hirahara and Ilango, FOCS 2025, §§III–V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf) · [Tzameret and Zhang, ITCS 2024, Definitions 19–20](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.95/LIPIcs.ITCS.2024.95.pdf)


<a id="records-rangesampler--the-two-resources-at-each-length"></a>

#### The two resources at each length

Use the fixed-uniformity gap-hypergraph reduction of Hirahara and Ilango (HI). Write $n$ for the resulting vertex count. If SAT inputs at the same length $N$ give different counts, take a fixed polynomial bound $P(N)\ge N$ on all counts at that length. Choose a power of two $n$ between $P(N)^2$ and $2P(N)^2$. Replace a graph on $`v\gt 0`$ vertices by $\lfloor n/v\rfloor$ disjoint copies and fewer than $v$ isolates. Minimum cover size multiplies by the copy count. The YES cover fraction remains at most $\gamma/\tau$ and the NO fraction is at least $1-\gamma/\tau-1/\sqrt n$. The latter is at least $1-(\gamma+1)/\tau$ for large $n$. Choose the fixed $\tau$ for $\gamma+1$, and handle an empty or finitely small source directly. This gives a common scale $n=N^{\Theta(1)}$ for the advice.

Take a power-of-two $\lambda\asymp n^{c\tau}$ with fixed sufficiently large $c$, and $`m=\log_2(n\lambda)`$. The first piece of advice is one $`\mathrm{poly}(m)`$-size SAT-oracle circuit for HI's table $`f:[n]\times[\lambda]\to\{0,1\}`$, whose time-bounded Kolmogorov complexity is at least $\delta' n\lambda$ for the needed fixed polynomial time and a constant $`\delta'\gt 0`$. HI's Lemma V.6 and proof of Theorem V.7 give this circuit under the stated worst-case hardness assumption. From the circuit the writer can build the particular verifier generator in quasipolynomial time. The published construction uses amplified keys $H(v,r)$, with $`r\in[\lambda']`$ and $\lambda'=\lambda^{O(\tau^2)}$. [Hirahara and Ilango, Propositions IV.2–3 and Lemma V.6](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

The second piece of advice is a polynomial-size Boolean circuit $`g_d:\{0,1\}^d\to\{0,1\}^{d+j}`$ of demi-hardness at least $2^{d^\epsilon}$, at every sufficiently large $d$, for constant $`\epsilon\gt 0`$. Use $j=1$ for the perfectly complete sampler. Demi-hardness means that if $s\lt 2^{d^\epsilon}$, every nondeterministic circuit of size at most $s$ which rejects every image point accepts a strictly smaller than $1/s$ fraction of all output strings. A two-bit stretch $j=2$ suffices for the direct sampler below. Starting from a one-bit demi-bit, the published stretching theorem gives $\lceil d^c\rceil$ extra bits for any fixed $0\lt c\lt 1$. Keeping its first $d+2$ output bits preserves the lower bound: a distinguisher for the projection ignores the remaining inputs to distinguish the longer generator, with the same uniform acceptance probability. A harmless polynomial size overhead, under a convention charging input nodes, is absorbed by decreasing $\epsilon$. [Iddo Tzameret and Lu-Ming Zhang, Definitions 19–20, Algorithm 24 and Theorem 25](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.95/LIPIcs.ITCS.2024.95.pdf)

Choose $`d=\lceil(\log_2(n+2))^A\rceil`$ with $`A\epsilon\gt 1`$. For every $`y\in\{0,1\}^{d+j}`$, write $`\psi_y`$ for a formula expressing $`\exists z\,[g_d(z)=y]`$. A fixed Tseitin encoding guesses the seed and gate values, checks each gate, and compares output wires to the bits of $y$. Output comparisons can have identical encoded widths for both polarities. Add tautological padding, with the same encoding length $L=(\log n)^{O(1)}$ for every $y$. Choose $L$ large enough for the encoded circuit and for HI's NIWI loss $`\varepsilon_{\rm WI}(L)\lt (n\lambda t)^{-2}`$, where $t$ is the circuit-simulation time below. Subexponential security permits this polylogarithmic choice. Equivalently, with $`\varepsilon_{\rm WI}(L)\le2^{-L^\alpha}`$, take $`L^\alpha\gt 2\log_2(n\lambda t)`$ with slack. A deterministic circuit of size $\mathrm{poly}(d,L)$ maps $y$ to its padded encoding once $`g_d`$ is fixed. The two advised circuits together have $(\log N)^{O(1)}$ description bits.


<a id="records-rangesampler--the-nondeterministic-test-on-range-statements"></a>

#### The nondeterministic test on range statements

For each $`\psi_y`$ use the **native** HI function $`F_{\psi_y,E}`$ of §V-A. Its address contains the edge, the seeds and ciphertext bits at its vertices, and the full proof $\pi$ for $`\psi_y\lor\phi_x`$. HI Lemma V.2 supplies a cutoff $S=O(n\lambda/(\tau\log\lambda))$ valid for every unsatisfiable $`\psi_y`$ on a YES graph.

Fix any NO graph $E$. Set $b=\Theta(n\lambda)$ below HI's V.5 lower bound on the description length of any program with at least 90 percent prediction success on **every** edge when $\psi$ is satisfiable. Choose the fixed $\tau$ large enough that every circuit of at most $hS$ gates on the published polylogarithmic address has a topological description shorter than $b$. Choose $t=\mathrm{poly}(n\lambda)$ to simulate these lists. The positive constant in $b$ is obtained from the hard-table bound after absorbing HI's $`4\sqrt{2\gamma/\tau}\,n\lambda`$ and lower-order terms, as in V.7. Use the hard-table time bound corresponding to this simulator. [Hirahara and Ilango, Lemmas V.2 and V.5 and Theorem V.7](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

There is a nondeterministic circuit $`D_E`$ of size $\mathrm{poly}(n,\lambda',t,L)$ such that

- it rejects every satisfiable length-$`L`$ formula, and
- it accepts every $\psi$ for which $`\mathrm{CC}(F_{\psi,E})\le hS`$.

Use the empirical tester in the proof of V.3. Guess a $`t`$-time program shorter than $b$, and test its predictions on independent honest transcripts for every edge. An exact program passes every test by Proposition V.4. For a satisfiable $\psi$, V.5 gives a failing edge of expected success below 90 percent for each guess. Take $O(b+L+\log(|E|+2))$ trials per edge, with a large constant and a 95 percent acceptance threshold. A Chernoff bound and a union bound over formulas, guesses and edges give a fixing of all coins which rejects every satisfiable input for every guess. The generator tables and witnesses in V.3 may be hardwired into this detector. The reduction never needs its description. This extraction uses V.4–V.5 and the tester construction. It uses no circuit lower bound for deciding UNSAT. [Hirahara and Ilango, proof of Lemma V.3](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

The composition $`y\mapsto D_E(\psi_y)`$ is a nondeterministic circuit of size $n^{O(1)}$. Every $y$ in the range of $`g_d`$ gives a satisfiable formula, so this circuit rejects every image point. Let $s=\lfloor 2^{d^\epsilon}/2\rfloor$. Eventually the circuit size is at most $s$, since $`A\epsilon\gt 1`$. Demi-hardness now proves

```math
\Pr_{y\text{ uniform}}[\mathrm{CC}(F_{\psi_y,E})\le hS]
\ \le\ \Pr_{y\text{ uniform}}[D_E(\psi_y)=1]\ \lt \ 1/s.
```

Thus all but a $1/s$ fraction of the original tables are above the *large* cutoff on this particular NO instance. The bound holds for every fixed NO instance, using its own detector and hardwired coins.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 4 · [Page 3 →](page-3.md)

<!-- navigation:end -->
