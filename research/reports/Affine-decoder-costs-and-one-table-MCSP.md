# When affine choices preserve circuit size

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/affine-records/README.md)

## Contents

- [1. Reconstruction costs and total decoders](#section-1)
- [2. A gate-exact test for one header](#section-2)
- [3. Which access structures pass the test?](#section-3)
- [4. Counting parties across many headers](#section-4)
- [5. The law of the unused vertices](#section-5)
- [6. Concentration and the cost of conditioning](#section-6)
- [7. Writing one ordinary MCSP instance](#section-7)
- [8. What the sampled measurements must reveal](#section-8)
- [9. Certifying a circuit-size-preserving fiber](#section-9)
- [10. Many unseen addresses at an exact cutoff](#section-10)
- [11. Two original graph tables near the code distance](#section-11)
- [12. Choosing record slices with limited advice](#section-12)
- [13. Giving different edges different words](#section-13)
- [14. The one-gate gap for a matrix input](#section-14)
- [15. When the samples themselves decide the source](#section-15)
- [16. Evidence and remaining questions](#section-16)

<a id="section-1"></a>

## 1. Reconstruction costs and total decoders

An honest ciphertext determines a label on a sampled address. Many total decoders can agree there. Choosing among them can change both the minimum circuit size and the set of secret keys the decoder uses. This note gives exact tests for those changes and a sufficient condition for writing one ordinary Minimum Circuit Size Problem (MCSP) instance.

For one binary linear sharing header, the best completion over all Boolean circuits costs the minimum weight of an affine reconstruction vector minus one. A public balance test identifies when every affine choice achieves this optimum. If the header is supplied as a matrix, deciding whether one gate can be saved is NP-complete.

### 1.1 One immediate consequence

Give each of $k$ disjoint $`\tau`$-vertex edges its own copy of the same local problem. A one-vertex decoder works on each edge. Yet a uniform choice among the valid affine decoders attains the minimum total of $k$ vertices with probability $(\tau /2^{\tau -1})^{k}$. For $\tau = 3$ the probability is $(3/4)^{k}$, even though choosing a cover here is computationally easy. Section 6 gives the exact information cost of changing that probability.

### 1.2 What the writer can use

If every potential completion exceeding the allowed circuit size differs from the true witness on sufficiently likely public measurements, Gaussian elimination constructs one full truth table. An independent sample verifies prediction accuracy while allowing the MCSP query to decide the table’s size. Missing addresses may occupy almost the entire truth table. Sections 7–10 give the hypotheses, proofs, symmetries and examples.

These results use all sixteen binary Boolean operations, with fanout, free constants and signed output. The general deterministic reduction from SAT to one ordinary MCSP instance remains open. Sections 11–13 return to the monograph’s two writers. Sections 14–15 give the one-gate hardness proof and an obstruction for short ciphertexts with affine honest supports. [ECCC report, §1](https://eccc.weizmann.ac.il/report/2026/091/download/)

<a id="section-2"></a>

## 2. A gate-exact test for one header

Let $L$ be a binary subspace of $`q`$-bit share vectors. A nonzero linear form on $L$ gives the secret. Let $p$ be a fixed pad, so the specified ciphertexts are $p+L$. Choose one reconstruction vector $u$ for the clear shares, and write $V = L^{\perp}$. All affine decoders on this header are indexed by a vector $w$ in $u+V$. On ciphertext $c$ their output is $w\cdot c + w\cdot p$. The constant follows by using the clear zero share. [Hirahara, Lemmas 4.5 and 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)

For $w$ of weight $h \ge 1$ the exact ordinary gate cost is $h-1$. An XOR tree attains it. A live circuit using $h$ distinct primary inputs has at least $h-1$ binary gates, by counting edges in its connected ancestor graph. Every $w$ here is nonzero because the original secret is nonconstant.

Any total completion, including a nonlinear one, depends on some set $S$ of essential inputs. Thus the secret on $L$ factors through projection onto $S$. A linear form on that projected space extends to its entire coordinate space, giving a reconstruction $w$ supported on $S$. The circuit needs at least $\vert S\vert -1$ gates. Minimizing proves the unrestricted optimum equals $`\min_{w\in u+V} \mathrm{wt} (w)-1`$.

### 2.1 Coordinate balance

Let $`v_{1},\ldots,v_{r}`$ be a basis of $V$. For coordinate $i$ form the $`r`$-bit column $`g_{i} = (v_{1i},\ldots,v_{ri})`$. For each occurring pattern $g$ let $d(g)$ be the number of its positions where $u$ has a zero minus the number where $u$ has a one.

Every affine extension attains the unrestricted optimum if and only if $d(g) = 0$ for every nonzero column pattern $g$. Computing the patterns, grouping identical columns and tallying the signs takes polynomial time.

For $\alpha$ uniform in $`F_{2}^{r}`$, the weight of $`w = u + \sum \alpha_{j} v_{j}`$ is one half of $`q - \sum_{g} d(g)(-1)^{\alpha \cdot g}`$. The characters are orthogonal. The weight is constant precisely when all its nonconstant coefficients vanish. Its variance is $`\sum_{g\ne 0} d(g)^{2}/4`$. Changing the representative $u$ can only reverse signs within whole patterns, so the property is intrinsic.

If $R$ is the difference between greatest and least gate cost, then $`\sqrt{\sum_{g\ne 0} d(g)^{2}} \le R \le \sum_{g\ne 0} \vert d(g)\vert`$. The first bound follows from variance $\le R^{2}/4$, obtained by bounding the squared deviation from the midpoint. The second follows directly from the weight formula.

<a id="section-3"></a>

## 3. Which access structures pass the test?

In a balanced pattern $g \ne 0$, split the coordinates into $`A_{g}`$, where $u$ is one, and $`B_{g}`$, where $u$ is zero. These sets have equal sizes. For each $\alpha$ the corresponding reconstruction selects $`A_{g}`$ or $`B_{g}`$ according as $\alpha \cdot g$ is zero or one. The positions with $g = 0$ have fixed coefficients.

Pair each coordinate of $`A_{g}`$ with a different coordinate of $`B_{g}`$. Swapping all pairs in the toggled patterns sends $u$ to the selected vector. The input swaps and an output sign for the pad preserve ordinary circuit size. They map the entire family of extensions to itself. Coordinate balance therefore supplies explicit cost-preserving transformations as well as a numerical gate test.

### 3.1 One binary share per party

Give the clear vector the uniform law on $L$. A party set $S$ recovers the secret exactly when some $w$ in $u+V$ is supported on $S$. Indeed the secret factors through projection onto $S$ precisely when it vanishes on that projection’s kernel. A linear form on the projected space extends to all bits in $S$. For an unauthorized set, a vector in the projection kernel toggles the secret, so that both secret values are equally likely given its shares.

In the balanced case the minimal authorized sets are exactly the supports obtained by these coordinated $`A_{g}/B_{g}`$ choices, plus the fixed one-positions. There are $2^{r}$ of them. Conversely such a system of independent generator rows and balanced blocks gives a linear sharing scheme when $u$ is outside $V$, by taking $L = V^{\perp}$ and secret $u\cdot c$.

All supports have equal cardinality, and distinct binary vectors have distinct supports. Thus none properly contains another. The characterization counts parties individually here. Bundled shares use the test in Section 4.

For two copies of a single secret bit, the affine reconstructions select either copy and both take zero gates. For three copies the reconstruction vectors are 001, 010, 100 and 111. The first three are free wires and the fourth costs two XOR gates. Shared honest labels alone do not select a cheapest total affine decoder.

<a id="section-4"></a>

## 4. Counting parties across many headers

A party may own several bit positions or supply keys at several headers. Write the whole vector of reconstruction coefficients in the form $w(\alpha) = u + G\alpha$, with $\alpha$ uniform on a binary cube of dimension $r$. This covers independently chosen affine decoders as well as publicly specified affine constraints coupling the headers. Group the coefficient positions by party. Give party $P$ a positive rational weight $`h_{P}`$.

Let $`E_{P}`$ be the event that every coefficient belonging to $P$ is zero. The cost $W$ is the sum of the weights of the parties used at least once. For each $P$ compute $`p_{P} = \Pr (E_{P})`$. For each pair compute $`p_{PQ} = \Pr (E_{P} \cap E_{Q})`$. An inconsistent binary system has probability zero. A consistent system of $`\mathrm{rank}\,j`$ has probability $2^{-j}$.

$`E[W] = \sum_{P} h_{P}(1-p_{P})`$.     $`\mathrm{Var} (W) = \sum_{P,Q} h_{P}h_{Q}(p_{PQ}-p_{P}p_{Q})`$. Every possible reconstruction has the same weighted party cost exactly when this rational variance is zero.

Both equations follow by expanding the sum of the indicators of the complementary events. At most quadratically many linear systems suffice. All denominators from probabilities have polynomial bit length. The same computation applies after fixing any prefix of $\alpha$, with the unfixed bits uniform.

### 4.1 Constructing two choices with different costs

When the variance is positive, examine both choices for the next bit. If their conditional means differ, complete the lower-mean branch by repeatedly choosing the lower conditional mean, and the higher-mean branch by choosing the higher. The two results lie strictly on opposite sides of the original mean. If the means coincide, follow a child of positive variance. Such a child exists by the law of total variance. Before all coordinates are fixed a split of the means must occur.

This is an exact test of key participation. Gate sharing, precomputed information and alternative circuits can affect the minimum gate count of a whole decoder across headers. Fixed-header gate counts in Section 2 and party costs answer different questions.

<a id="section-5"></a>

## 5. The law of the unused vertices

Let a finite hypergraph have vertex set $`[n]`$ and nonempty edges. Repeated edges represent independent headers. At edge $e$ each vertex receives the same clear secret bit, possibly masked by fixed pads at that header. A valid affine reconstruction selects an odd subset of $e$. Choose such a subset uniformly at each edge, independently across edges. Let $U$ be the union of the selections and $I$ its complement. Write $`d_{v}`$ for the number of edge occurrences containing $v$.

For every $`A \subseteq [n], \Pr (A \subseteq I)`$ equals $`2^{-\sum_{v}\in A d_{v}}`$ if A contains no whole edge. It equals zero if A contains an edge.

On an edge wholly within A at least one vertex must be selected. On a different edge, fixing the $\vert e \cap A\vert$ specified coefficients to zero leaves at least one coefficient free to satisfy the odd parity. The probability of those zeroes is exactly $2^{-\vert e \cap A\vert}$. The product over edges gives the formula, including isolated vertices.

### 5.1 The whole joint distribution

Expanding $`\prod_{v}[1+(z_{v}-1)1_{v\in I}]`$ and taking the expectation gives the multivariate generating function

```math
E[\prod_{v\in I} z_{v}] = \sum_{A \mathrm{independent}} \prod_{v\in A} 2^{-d_{v}}(z_{v}-1).
```

Its coefficients specify the distribution of $I$. Let $\alpha$ be the maximum number of vertices in an independent set. Since $I$ is always independent, $\Pr (\vert I\vert =\alpha)$ is the sum of $`2^{-\sum_{v}\in A d_{v}}`$ over the independent A of size $\alpha$. This is exactly the probability of using a minimum vertex cover. On a $`d`$-regular graph with $`i_{\alpha}`$ maximum independent sets, it is $i@4P\text{ computes the full table}6@$.

When every edge has size at least $\tau \ge 2$, the unused-vertex indicators are $`(\tau -1)`$-wise independent. On any set of fewer than $\tau$ vertices every joint all-ones moment factors, and inclusion-exclusion then gives the product law. For singleton edges the joint distribution formula still holds, while $\Pr (v \in I)$ is zero wherever a singleton edge forces $v$.

### 5.2 Two overlapping triples

For edges {1,2,3} and {3,4,5} the common vertex alone covers both. Of the 16 equally likely pairs of reconstruction vectors, one uses just that vertex. The counts using exactly 1, 2, 3, 4 and 5 vertices are respectively 1, 8, 2, 4 and 1. The average of $11/4$ vertices agrees with the marginal calculation in Section 4.

<a id="section-6"></a>

## 6. Concentration and the cost of conditioning

For $`z_{v} \ge 1`$, removing the independence restriction in the generating function only increases the sum. Hence its value is at most $`\prod_{v}[1+2^{-d_{v}}(z_{v}-1)]`$. In a $`d`$-regular hypergraph with $d \ge 1$ put $p = 2^{-d}$. With equal $z = \exp (t)$, Markov’s inequality and minimization over $`t \gt 0`$ give, for $p \lt a \lt 1$,

$\Pr (\vert I\vert \ge an) \le \exp (-n D(a \Vert p))$, where $D(a \Vert p) = a \ln (a/p) + (1-a) \ln ((1-a)/(1-p))$.

This bound requires no independence of the entire vertex family. For a matching of $k$ edges of size $\tau$, the exact probability $`p_{0}`$ of a minimum cover is $(\tau /2^{\tau -1})^{k}$, since each edge must select a singleton.

### 6.1 How much dependence can change the answer?

Let $P$ be the uniform law on all valid edge choices. For an event of probability $`0 \lt p_{0} \lt 1`$, the least entropy loss relative to $P$ among joint laws attaining event probability $b$ is

```math
b \log_{2}(b/p_{0}) + (1-b) \log_{2}((1-b)/(1-p_{0})).
```

Decompose relative entropy by the event and its complement. The remaining two conditional divergences are nonnegative and vanish if the two conditional laws are those of $P$. Since $P$ is uniform, the divergence is the full available entropy minus the new Shannon entropy. Thus the displayed cost is achievable as an information bound even if sampling the conditional law is computationally difficult. In particular forcing an optimal cover in the matching costs exactly $`k(\tau -1-\log_{2} \tau)`$ bits of entropy.

### 6.2 One exact moment determines all independent-set counts

Let $B = 2^{n+1}$ and substitute $`z_{v} = 1 + 2^{d_{v}}/B`$. The moment becomes $`\sum_{j=0\ldots n} i_{j}/B^{j}`$, where $`i_{j}`$ counts independent $`j`$-sets. Each digit $`i_{j}`$ is below $B$. Multiplying by $B^{n}$ and reading base $B$ recovers them all, including $\alpha$. All bit lengths are polynomial for explicit edges. To place every $`z_{v}`$ within $1/B$ of one, use $B^{s}$ as the radix instead, with $`s = 1 + \lceil \max (d_{v})/(n+1)\rceil`$. Exact evaluation thus includes the independent-set decision problem even for ordinary graphs. Estimating a few moments by sampling has a different precision requirement.

<a id="section-7"></a>

## 7. Writing one ordinary MCSP instance

On input $z$ of length $n$, a polynomial-time sampler returns a label $B$ and an $`m`$-bit address $X$, with $N = 2^{m}$ polynomial in $n$. Let $C(T)$ denote the minimum ordinary circuit size for a full table $T$. Fix a computable threshold $S$. Assume every circuit of at most $S$ gates has prediction error at least $`e_{0}`$ on a NO input. A size-$`S`$ circuit may depend arbitrarily on that input.

Suppose an algorithm using training samples outputs one full table or rejects. On YES, with probability at least $1-\delta$, it outputs a table $T$ satisfying $C(T) \le S$ and true prediction error at most $`e_{1} \lt e_{0}`$. Training, sampling, $N$ and $`1/(e_{0}-e_{1})`$ are polynomially bounded, and the error cutoffs are computable.

Validate $T$ on $v$ fresh samples, independently of everything used to choose it. If its error fraction is at most $`(e_{0}+e_{1})/2`$, output $(T,S)$. Otherwise, or if training rejected, output the fixed ordinary NO instance (two-input AND, cutoff zero).

Writing the pair takes polynomial time. On YES the chance of an erroneous answer is at most $`\delta + \exp (-v(e_{0}-e_{1})^{2}/2)`$. On NO it is at most $`\exp (-v(e_{0}-e_{1})^{2}/2)`$. Conditional on the training result, a small table on NO has true error at least $`e_{0}`$, and a larger table is already an ordinary NO instance. The independent Bernoulli indicators satisfy Hoeffding’s bound in either case. The writer never evaluates $C(T)$.

Under fair-message encryption, NO distinguishing advantage at most $\varepsilon$ for every size-$`S`$ circuit gives $`e_{0} = (1-\varepsilon)/2`$. This follows by expanding the accuracy of a fixed predictor under the two equally likely messages. Both cutoff and table belong to the ordinary, single-output problem. [Goldberg and Kabanets, Definition 39 and Lemma 58](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2025.34)

The validation sample bound depends on the error gap and target confidence. It has no circuit-count term. That saving relies on validating a single previously chosen table. A writer choosing the table using the validation outcomes would need a separate analysis.

<a id="section-8"></a>

## 8. What the sampled measurements must reveal

Suppose the writer can compute polynomial-size public features $`\phi (x) \in F_{2}^{k}`$ and a public bit $b(x)$ for each address. Write $`T_{a}(x) = b(x)+a\cdot \phi (x)`$. On YES some $`a^{*}`$ gives a table of size at most $S$ and labels every honest sample correctly. Each example supplies one linear equation in a. The writer rejects inconsistency, sets free variables to zero in a fixed elimination order, and prints all $N$ values of the resulting table.

Call a difference $h$ unsafe for this witness if $`C(T_{a*+h}) \gt S`$ or its prediction error exceeds $`e_{1}`$. Let $`p_{h} = \Pr [h\cdot \phi (X)=1]`$. If $t$ independent training samples are used, then

```math
\Pr (\text{any unsafe solution remains}) \le \sum_{h \mathrm{unsafe}} (1-p_{h})^{t}.
```

In particular $`p_{h} \ge \theta`$ for all unsafe $h$ suffices with $t \ge (k \ln 2 + \ln (1/\delta))/\theta$.

Indeed a particular difference survives precisely when all sampled equations vanish on it. This has probability $`(1-p_{h})^{t}`$. The statement applies to any tie-breaking rule. The same quantity is a lower bound on the probability that this particular bad solution remains available. It does not lower-bound the error of an interpolator specially designed to avoid it. Combined with Section 7 this proves the randomized one-query claim.

If sampled rows distinguish every nonzero difference in table values with mass $\ge \theta$, the writer recovers the witness table exactly. Alternatively, all differences invisible on the whole honest support may be harmless, for example by the symmetry test in Section 9. Two identical coefficient descriptions of a table need never be distinguished.

### 8.1 Deterministic versions

With logarithmically many sampler coins enumerate all tapes, and solve all equations. It suffices on YES that every solution on the full support has size $\le S$. On NO a small solution would predict every sample correctly. The same argument works with a polynomial-time list of tapes hitting each positive-mass unsafe difference on YES and the prediction-error test of every size-$`S`$ circuit on NO. A generator that fools these tests to error below their promised minimum mass gives such a list by seed enumeration. This is an additional property when the tapes are long.

<a id="section-9"></a>

## 9. Certifying a circuit-size-preserving fiber

The solution tables of the public equations form an affine space $T+V$ inside $`F_{2}^{N}`$. Compute a basis of the difference tables from the coefficient nullspace and discard linear dependencies. An input permutation, input bit complements and an optional output complement preserve minimum full-binary-basis circuit size. Any input sign is absorbed into every gate directly using that input, and a signed output also handles a circuit consisting of one wire.

### 9.1 Exact orbit test for a supplied group

For each public generator check that it maps $T$ into $T+V$ and that its linear part preserves $V$. These tests are Gaussian eliminations on full tables. Consider the group generated by the transformations passing the checks, or require all generators to pass when testing a specified group. Every interpolant has the same minimum if this group is transitive on the affine space.

With $r = \dim (V)$, transitivity under any fiber-preserving group of signed input permutations and output signs requires $r \le 2m+1-\mathrm{popcount} (m)$. For given generators that preserve the fiber, transitivity can be decided in polynomial time in the full table length and the number of generators.

The group order divides $2^{m+1}m$!. A transitive orbit of size $2^{r}$ must divide that order. Summing $\lfloor m/2^{j}\rfloor$ shows the exponent of two in $m$! equals $m-\mathrm{popcount} (m)$. If the bound passes, at most $2N^{2}$ candidates need be visited. Breadth-first search from $T$ under the generators gives an exact orbit count. With translations and an output sign alone, one can enumerate the $2N$ possible images of $T$ directly, even if some translations fail to preserve the whole fiber. Equal gate counts can also arise without any of these group certificates.

### 9.2 Example attaining the translation bound

For positive even $m$ put $`Q(x) = x_{1}x_{2} + x_{3}x_{4} + \ldots + x_{m-1}x_{m}`$. The difference $Q(x+u)+Q(x)$ has linear part given by swapping adjacent bits of $u$. Input translations and an output sign therefore realize all $2^{m+1}$ affine perturbations of $Q$. Each needs exactly $m-1$ gates because the paired products and their XOR attain the bound and all $m$ inputs are essential. An observed subsystem can cut this orbit down to the affine perturbations consistent with its labels. Every remaining word still has the same circuit size.

<a id="section-10"></a>

## 10. Many unseen addresses at an exact cutoff

### 10.1 A sparse sampling model containing arbitrary ordinary tables

Start from a nonconstant explicit function $f$ on $k$ bits, with $M = 2^{k}$ rows. For a requested bit $\binom{B}{x}$ uniformly, set $t = B+f(x)$, and send $(x,t,0^{j})$. The public chart is $`T_{a}(x,t,z) = t + a_{x}`$, with $M$ unknown coefficients. Under fair messages every $(x,t)$ is equally likely. A sample for each $x$ determines the entire witness, even though only the fraction $2^{-j}$ of all addresses can ever occur. Taking $j = k$ still gives a polynomial-size output.

The full table for $f$ has size $C(f)+1$. One additional XOR suffices. Conversely, after fixing the dummy bits, fixing the essential input $t$ removes at least one live binary gate and leaves $f$ or its complement. A nonconstant $f$ ensures the circuit for $t+f$ is not a single wire. If $`C(f) \gt s`$, any circuit of size at most $s+1$ therefore errs on at least one of the $2M$ equally likely $(x,t)$ rows. If $C(f) \le s$ the writer can recover a table at precisely the cutoff $s+1$. This example takes ordinary MCSP itself as the source and establishes no hardness from SAT.

### 10.2 Polynomial evaluations as measurements

For a multilinear degree-$`r`$ witness on $m$ address bits, take the squarefree monomials of degree at most $r$ as public features. Addresses of weight at most $r$ form an information set because the label at $U$ is the sum of coefficients indexed by subsets of $U$. Induction by $\vert U\vert$ recovers every coefficient. Inverse-polynomial sampling probabilities on these rows suffice even if every remaining address has probability zero. The existence of an appropriate low-gate polynomial witness and the separate NO prediction bound are source assumptions.

### 10.3 An easy-to-test limitation

If the writer can certify the circuit cutoff in polynomial time for every table it might print, then validation and this cutoff test already decide the promised sampling source with bounded error. If the source is SAT, self-reduction and final assignment verification give $\mathrm{NP} = \mathrm{RP}$. Thus the ability to interpolate alone can coexist with hard size verification. A degree or symmetry promise that also makes every resulting size easy to decide has a stronger consequence.

<a id="section-11"></a>

## 11. Two original graph tables near the code distance

The monograph’s original graph writer sends the three sorted neighbor slots per vertex into the coefficients of a field polynomial, then takes inner products of its evaluations with every binary mask. The budget for vertex cover is $N/2 + \lfloor \sqrt{N}\rfloor$ on the double-subdivided graphs of order $N$. Its paired construction embeds two independently specified formulas with one switch in a common graph. The note in the replay archive gives two labelings of this writer.

For a field of order $Q = 2^{r}$ with $r$ divisible by four, reverse the ports of $r/4-1$ separated neutral padding blocks in one graph. These reversals give an isomorphic graph. With the genuine switch, a synchronized labeling puts the polynomial difference at

```math
[2] X^{57}(1+X^{6}) \mathrm{Tr} _{F(Q)/F(4)}(X).
```

Here [2] is the field element with binary encoding 2. At switch $h$ the paired subdivision labels are $`u_{j}`$ and $`u_{j}+2`$ for $j = 2h$ and $2h+1$, with $`u_{j} = 19+(4^{j}-1)/3`$. The sorted neighbor differences occupy exponents $57+4^{j}$ and $63+4^{j}$ with coefficient [2]. The trace kernel has exactly $Q/4$ elements. All roots of $X^{6}+1$ already lie in the kernel. At each nonzero difference half the masks change. The Boolean distance is exactly $3/8$. Padding $N$ to $Q/12+O(1)$ puts this within $84/Q$ of the entire ambient code’s minimum relative distance.

### 11.1 How accurate a second size test would have to be

The size difference between these two tables is at most a known $D = O(r^{2})$, since the fixed polynomial correction has an $`O(r^{2})`$-gate circuit. Suppose an exact polynomial-time label-dependent cutoff exists. A polynomial-time algorithm giving $C(T)$ modulo $D+1$ on these original tables would then give $\mathrm{P} = \mathrm{NP}$. This uses only $O(\log \log N)$ bits per measured minimum.

For a mixed pair of children in SAT self-reduction, if the cutoffs differ by at least $D$, retain the higher-cutoff child. Otherwise both possible minima lie in an $`O(D)`$-length interval around the cutoffs. Opposite explanations consistent with the same residues would increase one candidate by at least $D+1$ and decrease the other by as much, contradicting the bound on their signed difference. Verifying the eventual assignment completes the argument. The full proof includes sharp asymmetric near-threshold comparisons and the graph construction. Neither a correct general cutoff nor the required size oracle has been obtained.

<a id="section-12"></a>

## 12. Choosing record slices with limited advice

In the monograph’s conditional record writer, a nonimage of a public demi-bit selects a full slice. On YES one small circuit can evaluate all such slices if given their selector words. On NO at most $K$ of the $D$ available dictionary ranks select a slice below the target hardness threshold. The premises used here are H1 (locally certifiable, description-hard key), H3 (secure demi-bit), and H4 (short, perfectly sound witness-indistinguishable proof for the record relation). The advice result below does not require $H2$.

Take $t$ selectors whose combined lookup fits the shared YES gate allowance. Write one table indexed by the selector number and the original address. On NO it suffices for one selected rank to lie outside the bad set, since restricting the selector cannot increase circuit size. There are $M$ possible source inputs or bad sets of interest at a common length.

For the polynomial $t$ and graph padding constructed in the companion proof, one common advice string of $`\log_{2} M + \log_{2}(K/t) + O(1)`$ bits suffices. For unrestricted $`m`$-bit source strings this is $m + O(\log m)$ bits. At the same $t$ the exact whole-bit count meets the worst-case optimum for $2^{m}$ independently adversarial bad sets of the stated size.

Use a lossless expander with loss $\varepsilon$ from advice strings to dictionary ranks. More than $\lfloor K/((1-\varepsilon)t)\rfloor$ trapped left vertices would have over $K$ neighbors. Conversely split at most $M\lfloor K/t\rfloor$ advice choices among $M$ adversarial sources. Each can trap all the entries used by its assigned lists. The proof chooses $\varepsilon$ small enough that both bounds fall in the same dyadic interval for $M = 2^{m}$, and checks all gate exponents. Normalizing the signed plane incidence graph of an indexed planar 3-SAT instance gives $O(m/\log m)$ advice for that NP-complete source encoding. Translating another SAT encoding charges its new size. [Guruswami, Umans and Vadhan, Theorem 3.5](https://people.eecs.berkeley.edu/~venkatg/pubs/papers/PV-condenser.pdf)

The companion also gives an advice-free sufficient condition on the ranks of bad nonimages. A nonzero Boolean polynomial of degree $\le r$ has at least $`\sum_{j\le s-r} \binom{d-r}{j}`$ nonzero values on the radius-$`s`$ Hamming ball in $d$ bits, for $r \le s \le d$. Fix a top monomial and use its odd parity on each of the disjoint cubes obtained by fixing at most $s-r$ outside ones. A lower actual degree only improves the bound. If fewer than this many of its nonzero ranks are bad, the ball hits a hard slice. The rank condition remains unproved for general NO inputs. [Hirahara and Ilango, §V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

<a id="section-13"></a>

## 13. Giving different edges different words

In the record construction of Section 12, fix a NO graph, its raw key and a candidate program $P$ of fewer than $u$ bits. $P$ receives an edge header, a slot $j$ and a proof. A proposed writer chooses one outsider word $`Y_{e,j}`$ for each edge $e$ and slot $j$. On that address it writes the original scalar record using that word. The number of slots $L$ is polynomial, so its index fits the original logarithmic address budget.

Call a vertex predictable if its raw row can be reconstructed to the source accuracy $1-1/\tau$ by the monograph’s clocked local reconstruction using $P$ and polylogarithmic local advice. If the raw key has length $N$ and protected description rate $\delta$, the unpredictable vertices form a set $W$ of size at least $`(\delta -u/N-h_{2}(1/\tau)-o(1))n`$. To see this, store $P$ once, the unpredictable rows literally, and error positions and local advice for the remaining rows.

On any edge wholly in $W$ the image-witness hybrid of the record proof rules out success $\ge 0.9$ for $P$ on honest tests for every image word. Otherwise one endpoint would be predictable. Fixing enough honest tests gives a deterministic circuit rejecting the whole image and accepting every outsider word for which $P$ is exact at that edge and slot. The demi-bit bound puts at most $K$ such words among the $D$ ranked outsiders. These conclusions use the record hypotheses and clocks of the monograph. [Hirahara and Ilango, §V](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

If the $`Y_{e,j}`$ are independent uniform dictionary words,

```math
\Pr (P\text{ computes the full table}) \le (K/D)^{L\cdot \vert E[W]\vert}.
```

This includes overlapping edges because, once $P$ and the graph are fixed, each necessary test concerns only its own chosen word.

Write $w = \vert W\vert$ and let a bound the independence number of the graph. If a random $`p`$-subset of $W$ contains some edges, deleting one vertex per internal edge leaves an independent set. Hence $`\vert E[W]\vert \ge (pw-a)/p^{\tau}`$ for every $0 \lt p \le 1$. A union bound over fewer than $2^{u}$ programs then gives a simultaneous NO estimate.

The missing YES step is a lookup for the edge words that fits the existing gate cutoff. Exact storage of $B$ independent $`d`$-bit ranks by a lookup of description length $\le b$ succeeds on at most the fraction $2^{b+1-dB}$ of placements. This identifies the cost an edge-dependent construction must address. The full argument and other proposed problems are in the archive.

<a id="section-14"></a>

## 14. The one-gate gap for a matrix input

Let $A$ be the $`d`$-by-$`q`$ matrix of a basis of the clear share space $L$. Let $b$ be the $d$ secret values on its basis rows. The reconstruction vectors solve $Aw = b$. In the graph on binary $`d`$-bit syndromes join each syndrome to itself plus each column of A. A shortest path from zero to $b$ gives a minimum-weight $w$. A path that repeats a column can delete those two steps because addition is commutative and each column added twice cancels. The circuit is the parity of the selected coordinates and a pad-dependent output sign.

Ordinary breadth-first search takes $O(q2^{d})$ word operations plus polynomial preprocessing and bit overhead. This is polynomial in the size of a list of the $2^{d}$ specified rows, even when the ambient table has many more rows. For matrix input the minimum-weight equation is classical syndrome decoding. The extra variables below supply a feasible decoder exactly one gate above the YES optimum. [Berlekamp, McEliece and van Tilborg, 1978](https://authors.library.caltech.edu/records/aw9vs-ann16)

From a three-dimensional matching instance with three sides of $t$ vertices each, one can construct a consistent matrix specification and a known $`t`$-gate affine decoder. Its unrestricted completion optimum is exactly $t-1$ on YES and exactly $t$ on NO.

Give each available triple one column of its incidence matrix $M$. Introduce $t+1$ more bits $`z_{1},\ldots,z_{t+1}`$, and constrain the coefficients by $`Mw + z_{1}\cdot 1 = 1`$ and $`z_{i} = z_{1}`$ for every $i$. The vector $w = 0$ with all $`z_{i} = 1`$ is always feasible and has weight $t+1$. If $`z_{1} = 1`$ no vector can weigh less. If $`z_{1} = 0`$ every element must be covered an odd number of times. At most $t$ selected triples cover at most $3t$ incidences. Covering all $3t$ vertices forces exactly $t$ disjoint triples, and they give a solution of weight $t$. [Karp, problem 17, Three-Dimensional Matching](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf)

For the new linear equations $Bw' = b'$, take the header share space to be the row space of $B$ and the secret on yB to be $y\cdot b'$. The exhibited fallback solution makes this well defined. A right-hand-side one ensures the secret is nonconstant. Section 2 proves the exact unrestricted costs. A short $w'$ is an NP certificate. Thus saving one gate is NP-complete for the succinct input, and verifying optimality of the supplied decoder is $`coNP`$-complete on this family. Printing an ordinary truth table would take $2^{q'}$ rows for $q'$ coefficient positions.

<a id="section-15"></a>

## 15. When the samples themselves decide the source

Assume that on every YES instance the honest support is one affine coset and the honest label is affine on it. Its distribution may assign arbitrarily unequal probabilities within the support. An arbitrary size-$`s`$ circuit decrypts correctly there. Include the constant-label case by using a free constant. Section 2 gives a size-at-most-$`s`$ affine predictor agreeing on the whole honest support.

From training samples pick a minimum-weight affine predictor consistent with them, or reject on inconsistency. Subtract an anchor example to eliminate the unknown additive constant. Compute a basis of these labeled differences, check linear consistency, then use the syndrome search in Section 14. With no example one may use zero. Since the ciphertext has $m = O(\log n)$ bits, the search is polynomial. A weight $h$ costs $\max (0,h-1)$ gates.

On YES the fitted predictor always has at most $s$ gates. Its true error exceeds $`e_{1} \gt 0`$ with probability at most $`2^{m+1}(1-e_{1})^{t}`$ after $t$ independent examples, because every candidate with larger error must have missed that error on all $t$ samples.

Reject if the constructed predictor costs too much. Otherwise validate it on fresh samples as in Section 7. If on NO every size-$`s`$ predictor has error at least inverse-polynomial $`e_{0}`$, take $`e_{1}=e_{0}/2`$. This directly decides the source with bounded error. For SAT, self-reduction with amplification and assignment verification gives $\mathrm{NP} = \mathrm{RP}$. With logarithmically many sampler coins, enumerate all tapes for a deterministic decision. The coset, pad and address probabilities may all be unknown.

### 15.1 Public headers

Suppose there are $H = 2^{b}$ headers in $b$ public bits and $q$ payload bits. Require affine honest support and labels within each nonempty YES header, and let the global witness cost at most $s$. Fixing its header bits gives the local size bound $s$. Fit a minimum-weight affine predictor per header, using zero on an unseen header. A binary selector tree combines them using at most $Hs+3(H-1)$ gates, since a two-way selector costs three full-basis gates. There are at most $2^{H(q+1)}$ such policies before any size restrictions. Replacing the preceding count by this number yields polynomial training for polynomial $H$ and logarithmic $q$.

If NO security extends to $Hs+3(H-1)$, the same bounded-error decision follows. At a smaller cutoff the size of the assembled circuit matters, since the original witness may share work across many headers.

The affine-domain premise matters. On the support defined by $`u_{1}+\ldots +u_{r} = x_{1}x_{2}`$, give the label $`x_{1}x_{2}`$. One AND gate suffices, while its only affine reconstruction uses all $r$ payload bits and costs $r-1$ gates. Holding $x$ fixed shows the payload slope is zero or all ones. The zero choice would make AND affine on the four $x$ values, so only the parity of all payload bits works.

<a id="section-16"></a>

## 16. Evidence and remaining questions

The archive contains executable checks, the affine table writer and the full companion proofs. Run `python replay.py` from its extracted root. The checks use exhaustive enumeration or exact integer and rational arithmetic.

### 16.1 Affine decoders and sampled tables

The program checked 2,823 affine coefficient spaces and cosets through width five, and 4,885 choices with weighted party partitions through width four. For all 3,848 nonconstant cases it constructed assignments on opposite sides of the exact mean. It checked 33,824 joint probabilities on 1,089 hypergraphs, including every three-uniform hypergraph on five labeled vertices. Direct enumeration independently reproduced the minimum-cover probabilities and all independent-set counts.

On three inputs it computed all 256 exact full-basis circuit minima. It compared all total functions against 616 translated sharing instances, checked 32,640 affine lines of tables and 2,048 interpolation systems. All 256 matching instances on three two-element sides attained the predicted one-gate gap. These are finite checks. The mathematical proofs establish the general results.

### 16.2 Original writer and record selection

The trace checker constructs the two actual 5,496-vertex subdivisions. Their vertex-cover excesses are 74 and 75 at budget excess 74. It checks the correction at all 65,536 field values and tests 691,834 numerical comparisons for the near-threshold lemma. The selector checker enumerates restricted polynomial weights, an explicit finite expander and dictionaries with exceptions. Details, commands and additional finite counts are in the archive.

### 16.3 What would advance the SAT question

For the sampling route, exhibit a polynomial-time SAT sampler, with its actual security cutoff, whose public chart meets the unsafe-difference bound on every YES input. For the record route, the sufficient low-degree condition concerns indices in the outsider dictionary. A density bound on bad indices alone does not supply it. The edge-specific bound in Section 13 establishes a NO estimate under independent placements. A uniform placement giving a sufficiently small common YES evaluator remains open.

The literature distinguishes ordinary full tables, partial tables and implicitly sampled functions. Hirahara proves randomized NP-hardness for partial MCSP. Goldberg, Juvekar and Kabanets establish conditional hardness for implicit MCSP and identify deterministic polynomial-time many-one hardness of ordinary MCSP as open. [Hirahara, 2022](https://eccc.weizmann.ac.il/report/2022/119/) · [Goldberg, Juvekar and Kabanets, 2026](https://eccc.weizmann.ac.il/report/2026/091/)
