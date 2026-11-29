<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 7 · [Page 4 →](page-4.md)

# Part 3. Partial tables, total writers and unrestricted sharing

<!-- navigation:end -->

<a id="writers-sharppartialoptimum--parameters-and-the-lower-bound"></a>

#### Parameters and the lower bound

Use $\Delta^2=O(\log n)$ and the polynomial key multiplier in the source construction, large enough to satisfy $`\lambda\ge(n\Delta w_{\max})^4`$ and $\nu\le\sqrt{\lambda}$ for $\nu$ formula records. Formula and weight metadata are public. The amplifier for each share position is evaluable by a nonadaptive list of raw-key queries at addresses computed from the displayed seed and parameters. The source's growth condition gives at most $r=\lambda^{o(1/\log\log\lambda)}$ queries even after collecting all $\Delta^2$ positions of one formula. Its pre- and postprocessing here costs $\lambda^{o(1)}$ gates besides the public formula and party routing. These are the bounds used for the direct-product call in Hirahara's completeness proof. The additional factor of at most $\Delta$ from collecting all parties is polylogarithmic. The number $q$ of displayed primary inputs is $O(\log\lambda)$. All logarithms are binary. [Hirahara, Lemma 8.3, completeness proof](https://eccc.weizmann.ac.il/report/2022/119/download/)

On the simultaneous typical-key event, every exact completion $F$ has description length at least $(1-o(1))M$ conditional on the public source, by the preceding assignment theorem. A live $`g`$-gate full-basis circuit has a depth-first description using at most $`(g+1)\lceil\log_2(q+g+2)\rceil+O(g+\log(q+g+2))`$ bits. Expand a gate on its first output-to-input visit, recording four opcode bits. The binary expansion tree has at most $2g+1$ shape bits and at most $g+1$ leaves needing a primary, constant or earlier-expansion pointer. Acyclicity rules out a back edge to a still active ancestor. A uniform interpreter can evaluate the recovered circuit without any secret keys. For $g\le M/\log M$ the displayed cost is at most $g\log M+o(M)$, uniformly since $M\ge\lambda$. Larger $g$ already meets the desired lower bound. [Circuit description](page-2.md#writers-proofindexedtables)


<a id="writers-sharppartialoptimum--one-common-memory-for-all-requested-raw-bits"></a>

#### One common memory for all requested raw bits

Given any assignment $A$ of positive weight, concatenate its raw party keys without gaps in one array of length $L=\lambda w(A)$. We have $`\lambda\le L\le\lambda n w_{\max}`$ and hence $\log L=\Theta(\log\lambda)$. For each authorized formula choose a linear reconstruction vector supported on its parties in $A$. Store in the formula metadata the positions used, owner offsets, raw key lengths and reconstruction bits. On unauthorized formulas output zero. On authorized formulas unmask the selected shares on the displayed seed and take their prescribed parity. This is a total function and on every authorized honest record it returns the secret. For words of length other than a power of two, choose zero on the padded addresses in the definition of the raw oracle. A bound check implements this convention. Routing the metadata by formula index costs $O(\nu\Delta^2\mathrm{poly}(\log\lambda))$. Even if the small preprocessing and decoding circuits depend on the formula or key lengths, store one per formula, select the $r$ addresses *before* the common lookup, and select the appropriate result after postprocessing. All these additional circuits, including offset addition and padding tests, have total cost $\nu\lambda^{o(1)}=o(L/\log L)$. All key accesses in the resulting ordinary circuit are counted.

The $r$ possibly distinct addresses must be read simultaneously. Uhlig's theorem, as stated in Hirahara's Lemma 8.2, gives gate cost $(1+o(1))2^b/b$ for the entire $`r`$-fold direct product of a Boolean table on $b$ bits when $r=2^{o(b/\log b)}$. To preserve the leading constant for arbitrary $L$, divide the address interval into the aligned dyadic blocks of its binary expansion. Call a block large if its length is at least $`L/[r(\log L)^3]`$. The binary length of each large block is $b=\log L-o(\log L)$, so the hypothesis holds uniformly on these blocks. Formally, the maximum of the required $r$ over source lengths producing a given large $b$ is still $2^{o(b/\log b)}$. Running the direct-product circuits on the low $b$ address bits for all large blocks costs at most $(1+o(1))L/\log L$ in total. The combined length of the smaller blocks is less than $`2L/[r(\log L)^3]`$. Ordinary binary multiplexer trees for each of the $r$ reads on that tail cost $O(L/(\log L)^3)$. At most $O(r(\log L)^2)$ further gates test the block prefixes and select the outputs. Combining all charges gives
```math
C_{B_2}(F_A)\le(1+o(1))\,L/\log_2 L .
```
This uses the theorem for many evaluations of **one** stored word. Paying a separate synthesis cost for each party would lose the common denominator $\log L$ when the number of parties grows. All metadata and circuit choices here are nonuniform functions of the exhibited assignment and keys. Its completed truth table can be written from those given data in ordinary polynomial time by simulating each displayed address. [Uhlig's theorem in Hirahara, Lemma 8.2](https://eccc.weizmann.ac.il/report/2022/119/download/)

Taking $A$ of minimum satisfying weight proves the upper bound for exact completion. Conversely for a fixed factor $a$, a completion of gate cost at most $a$ times the optimum has a description of at most $(a+o(1))M$ bits by the same encoding. The public assignment extractor consequently returns a satisfying set with $\lambda w(B)\le(a+o(1))M$. Checking satisfaction and the bound of a NO gap is a polynomial-time test. One may use any fixed slack between the factor achieved by a proposed writer and the source promise gap.

The circuit synthesis result for simultaneous inputs is due to Dietmar Uhlig. The source of the leading constant in the upper bound is that theorem applied to the common raw memory. [Uhlig, *Networks Computing Boolean Functions for Multiple Input Values*](https://doi.org/10.1017/CBO9780511526633.013)


<a id="writers-sharppartialoptimum--partial-prediction-accuracy"></a>

#### Partial prediction accuracy

Let $\tau(t)$ be the least weight satisfying a fraction at least $t$ of the formulas. For $0\le\gamma\le1/2$ let $`G_*(\gamma)`$ be the minimum ordinary gate count at prediction accuracy $1/2+\gamma$ on the honest distribution. Define $`J(t)=\lambda\tau(t)/\log_2(\lambda\tau(t))`$ when $\tau(t)\ge1$, and zero when $\tau(t)=0$. At the same parameters and on the same key event,
```math
(1-o(1))\,J\!\left(\max\{0,(2\gamma-\epsilon_0)/(1-\epsilon_0)\}\right)
\ \le\ G_*(\gamma)\ \le\ (1+o(1))\,J(2\gamma)
```
when $\tau(2\gamma)\ge1$. The lower bound follows by encoding the circuit and applying the proved description frontier. The upper circuit predicts exactly on the authorized formulas of the chosen assignment and outputs a fixed bit on the others. If zero assignment weight is possible for an authorized formula, its public reconstruction and routing may contribute $o(\lambda/\log\lambda)$ gates. The multiplicative upper bound assumes positive upper-end weight. At $\gamma=0$ a constant bit already succeeds with probability $1/2$.

These estimates identify the ordinary gate minimum after optimizing over completions. The exact witness-dependent completion and the source assignment remain unknown to an ordinary deterministic many-one reduction. The distinction is precisely where the assignment extractor on the published values becomes a barrier.

The finite checker verifies 1,811 memory-length and address-plane cases and 196,608 reconstructions of masked shares from one pooled array. The leading asymptotic uses the bounds above and Uhlig's theorem. [Pooled-address verification](../../sources/rounds-9-12.md#src-round11-ordinary-check-pooled-lookup-py)

<a id="writers-canonicalcolumns"></a>

### 3.10  One ordinary MCSP query for a multiplicative entropy gap

Let $`G:\{0,1\}^s\to\{0,1\}^m`$ be a Boolean sampling circuit in an input of length $n$, with $s,m,|G|\le n$. Write $H(G)$ for the binary Shannon entropy of $`G(U_s)`$. Fix a constant $0\lt \eta\le1$ and a public integer $1\le k\le n$. There is a randomized polynomial-time many-one reduction

```math
H(G)\le k \quad\text{versus}\quad H(G)\ge(1+\eta)k
\quad\longrightarrow\quad \text{ordinary scalar full-basis MCSP}.
```

There is one fully specified table. The writer prints the bits of independent samples as its columns. Its small YES circuit can use short descriptions of the observed samples which the writer never computes. The NO lower bound counts every fan-in-two circuit. A constant-factor hypothesis here allows a leading-constant synthesis theorem to distinguish the two cases. Goldreich and Vadhan's Entropy Difference problem places this source promise in SZK: compare independent copies of the sampler with independent uniform bits at a threshold strictly between the two entropies. A fixed number of copies depending on $\eta$ leaves an additive gap of at least one on both sides. Thus a deterministic reduction from SAT to this statistical promise would additionally imply $\mathrm{NP}\subseteq\mathrm{SZK}$. Allender and Das previously proved randomized oracle reductions from all of SZK to MCSP. The result here concerns the stated entropy promise and one explicit scalar table. [Goldreich and Vadhan, Comparing Entropies in Statistical Zero-Knowledge](https://www.wisdom.weizmann.ac.il/~oded/PSX/gv2.pdf) · [Allender and Das, Zero Knowledge and Circuit Minimization](https://people.cs.rutgers.edu/~allender/papers/szk.mcsp.pdf)


<a id="writers-canonicalcolumns--a-common-address-memory"></a>

#### A common-address memory

Suppose $B=2^b\to\infty$, $1\le a\le B^c$ for a fixed $c$, and a memory holds an arbitrary $`a`$-bit word for every $`b`$-bit address. All $a$ outputs at the *same* address can be obtained in a single full-basis circuit of size

```math
(1+O(\log\log(aB)/\log(aB)))\frac{aB}{\log(aB)}.
```

Here is a direct construction. Write $D=aB$ and $`v=\log_2D`$. Use $`\lceil3\log_2 v\rceil`$ low address bits, so their truth domain has size $`P\in[v^3,2v^3]`$ for large $B$. Precompute all high and low address minterms in $O(B/P+P+b)$ gates by prefix expansion. Partition the low domain into arbitrary intervals of at most $`t=\lfloor v-6\log_2v\rfloor`$ cells. For every interval compute the OR of every subset of its minterms in at most $2^t$ gates. For every output bit and high address, select one such precomputed wire per interval, then OR these wires. This costs at most $a(B/P)(\lceil P/t\rceil-1)\le D/t$ gates. AND each result with its high minterm and OR across the high addresses at cost at most $2D/P$. The subset dictionary costs at most $\lceil P/t\rceil2^t=O(D/v^4)$. These estimates give the claimed leading coefficient, uniformly in $a$. All address bits are shared across outputs. The scalar writer below pays a separate, negligible cost for selecting its requested output bit.


<a id="writers-canonicalcolumns--encoding-typical-columns-without-finding-their-codes"></a>

#### Encoding typical columns without finding their codes

Use $`u=2^{\lceil3\log_2(n+2)\rceil}`$, $`L=2^{\lceil32\log_2(n+2)\rceil}`$ and $B=L/u$. Sample $L$ independent columns from $G$. The table on $(x,j)$ returns bit $j$ of column $x$, where $`x\in[L]`$, padding unused bit indices with zero. Its length is polynomial in $n$. Set $M=kL$ and the gate cutoff to $`\lfloor(1+\eta/2)M/\log_2 M\rfloor`$, with an innocuous rounding approximation inside the constant margin. One may hardwire the finitely many small input lengths. All gates in the target circuit compute binary Boolean operations.

On the low-entropy side write $`Z(y)=-\log_2\Pr[G(U_s)=y]`$ on the support. It lies in $`[0,s]`$ and has mean at most $k$. For a block of $u$ samples, Hoeffding bounds the chance of total surprise above $u(1+\eta/8)k$ by $\exp(-2u(\eta k/8)^2/s^2)$. A union bound over the $B$ blocks tends to zero. A deterministic sampler with $s=0$ satisfies the same conclusion directly.

Call a block value heavy if its probability is at least $2^{-u(1+\eta/8)k}$. Take $q=\lceil u(1+\eta/8)k\rceil+1$. A random affine map $`h:\mathbb F_2^q\to\mathbb F_2^{su}`$ sends distinct inputs to pairwise independent uniform seeds. The number of inputs whose seed produces a given heavy block under $G^{u}$ has mean at least two and variance at most the mean. Its chance of being zero is at most one half. There are fewer than $2^q$ heavy blocks. Some fixed collection of $q+1$ such maps hits every heavy block, by independence and a union bound. This is an existence proof for the YES circuit. The maps are shared among **all** observed blocks.

For each observed heavy block choose a map number and a preimage with $`a=q+\lceil\log_2(q+1)\rceil`$ bits in total. The common-address memory returns all these bits when indexed by the block number. Thus $aB=(1+\eta/8+o(1))M$. Apply the selected affine map, select the $s$ seed bits for the requested column within its block, run $G$ once and select the requested output bit. Even evaluating all maps and then multiplexing costs $O((q+1)(q+1)su+\mathrm{poly}(n+u))$ gates with simple linear-size selectors for every register. More explicitly the remaining work is $O(qsu+su+|G|+m+u+s)$ gates besides the map evaluations, with harmless logarithmic factors for indexing. Since $q=O(n^4)$, $su=O(n^4)$ and $L\ge(n+2)^{32}$, this cost is $o(M/\log M)$. The memory lemma applies because $a=O(n^4)$ and $B\ge(n+2)^{28}$ at all large lengths. The gate cutoff accepts with probability tending to one. Neither sampling the chosen maps nor inverting $G$ is part of the writer.

On the high-entropy side, Hoeffding gives total surprise at least $(1+7\eta/8)M$ over all $L$ columns with probability $1-o(1)$. The output table uniquely specifies the sequence. Each such table has probability at most $2^{-(1+7\eta/8)M}$. A scalar circuit with $g$ gates on $p$ inputs has a depth-first encoding using $`(g+1)\lceil\log_2(p+g+2)\rceil+O(g+\log(p+g+2))`$ bits. Expand each reached gate only on its first visit, use constant many shape and operation bits, and specify a primary, constant or prior wire at each of at most $g+1$ leaves. Here $p=O(\log n)$. Summing over all circuits through the cutoff gives at most $2^{(1+\eta/2+o(1))M}$ possible tables. Multiplying by the maximum typical-table probability proves NO soundness. The cutoff and the table are produced in deterministic polynomial time given the writer's random tape. The unconditioned reduction is randomized.


<a id="writers-canonicalcolumns--a-concrete-rank-test-in-a-group"></a>

#### A concrete rank test in a group

In an explicitly presented cyclic group of known prime order $p$, assume canonical fixed-width encodings and polynomial-time multiplication and powering. The decisional Diffie–Hellman relation tests whether $c=ab\pmod p$ from $(g,g^a,g^b,g^c)$, where $g$ is a generator. Sample a column by choosing $`x,y\in\mathbb F_p`$ and printing the encoding of

```math
(g^x(g^a)^y,\ (g^b)^x(g^c)^y).
```

If $c=ab$, the column is $(g^t,(g^b)^t)$ for uniform $t$. An arbitrary sequence of these columns can be decoded using one $`\lceil\log_2p\rceil`$-bit exponent per column and the public group operations. This gives a scalar gate upper bound $`(1+o(1))L\log_2p/\log_2(L\log_2p)`$ as $p\to\infty$, choosing $L$ polynomially large enough to dominate the group-operation cost. If $c\ne ab$, the exponent matrix has determinant $c-ab\ne0$ and the two output elements are uniform and independent. The same scalar counting lower bound is $`(2-o(1))L\log_2p/\log_2(L\log_2p)`$ with high probability. A factor $3/2$ cutoff therefore distinguishes the tuples with one randomized MCSP instance, with perfect completeness in this specialized construction. To bound the running time, sample each field element by at most $`\lceil4\log_2(2L)\rceil`$ rejection trials from $`\lceil\log_2p\rceil`$ bits, using zero on failure. Across all draws the statistical error is $o(1)$. Every resulting column still has the one-exponent form on YES. Groups of bounded order can be decided by enumeration. No assumption about the hardness of Diffie–Hellman is used for this implication.


<a id="writers-canonicalcolumns--what-a-canonical-linear-record-ensemble-encodes"></a>

#### What a canonical linear record ensemble encodes

Let $A$ be any public binary $`m`$-by-$`v`$ matrix of rank $r\ge1$. Independently sample $`K(x)\in\mathbb F_2^v`$ at each of $L$ power-of-two layers. Print $`T(e,x)=(AK(x))_e`$ on its valid record addresses and zero elsewhere. For example take $L$ to be the next power of two above $(m+v+2)^4$, or any polynomially bounded larger power. As $L\to\infty$, uniformly over these matrices,

```math
C_{B_2}(T)=(1+o(1))\frac{rL}{\log_2(rL)}
\quad\text{with probability }1-o(1).
```

Each column is uniform on the binary column space, giving exactly $rL$ independent entropy bits across the table. The scalar circuit count just proved supplies the lower bound, for example taking a vanishing relative slack $1/\sqrt{\log(rL)}$. For the upper bound choose $r$ independent rows of $A$. Store their $r$ values at each layer in the common-address memory. Every record is a fixed linear combination of those values. Decoding the at most $m$ row indices and routing the $r$ combination coefficients costs $O(mr+m+\log L)$ gates, followed by $O(r)$ gates for the parity. This is $o(rL/\log(rL))$ even for rank one. This bound holds on **every** key array. It handles dense linear combinations and polynomially many simultaneous shares. Thus the leading ordinary gate cost of this canonical ensemble is governed by binary rank, which is computable by elimination. Incidence covers or shortest XOR programs can still affect smaller terms. The random Diffie–Hellman example differs precisely because its exponent matrix is hidden from the table writer.

Run `python check_canonical_columns.py` for finite checks of the synthesis, pairwise affine cover argument, group columns, canonical linear rank and syntax bounds in the companion note. These computations do not enumerate optimal circuits at asymptotic scales.

<a id="writers-witnesslocalsyntax"></a>

### 3.11  How much hidden wiring can a common table carry?

Fix a source instance and a randomized writer producing one whole scalar table $T$. Let $`K_i`$ be independent source key blocks. For each source witness $j$ using blocks indexed by $`S_j`$, suppose the construction can print the **same** $T$ from $`K_{S_j}`$ with another $`d_j`$ bits of auxiliary information. These bits may depend arbitrarily on the entire key array, may specify wiring, and may be impossible to compute efficiently. Equivalently there is a list $`\mathcal L_j(K_{S_j})`$ of at most $`2^{d_j}`$ possible truth tables. The lists themselves need not be publicly known or efficiently searchable. This is a hypothesis on the shape of a proposed YES circuit construction. Plain existence of one small circuit for one witness does not imply it for all witnesses.

Let $p$ be the probability that $T$ lies in **all** these lists simultaneously, and $`C=\Pr[T(K)=T(K')]`$ for independent, fully resampled runs of the writer, including its own coins. If two witnesses use disjoint keys, then

```math
C\;\ge\;p^3\,2^{-(d_1+d_2)}.
```

For $r$ disjoint witnesses the bound is $`C\ge p^{(2r-1)/(r-1)}2^{-\sum_j d_j/(r-1)}`$. When $p=1$ it is attained by $r$ independent uniform $`b`$-bit strings, taking their concatenation as the table, and letting each witness see one string and use $(r-1)b$ bits of advice. In particular, absent extra advice, two disjoint witnesses that always compute the same table make the table constant across key arrays. This assertion concerns random key dependence conditional on the original instance.


<a id="writers-witnesslocalsyntax--proof-including-overlapping-witnesses"></a>

#### Proof, including overlapping witnesses

Choose fractional packing weights $`\alpha_j\ge0`$ with $`\sum_{j:i\in S_j}\alpha_j\le1`$ for every raw key, taking $`\alpha_j\le1`$. Put $`a=\sum_j\alpha_j\gt 1`$. For a table value $t$, let $`P_t=\Pr[T=t]`$, $`q_{jt}=\Pr[t\in\mathcal L_j(K_{S_j})]`$, and $`Q_t=\prod_j q_{jt}^{\alpha_j}`$, omitting weights zero. The product-space form of Hölder's inequality gives $`\Pr[\forall j:t\in\mathcal L_j]\le Q_t`$. For integer disjoint groups this is ordinary independence. In general integrate one independent key at a time and apply Hölder with exponents $`1/\alpha_j`$ to all factors containing it, including a constant-one factor for slack. Equivalently this is Finner's inequality on the coordinate hypergraph. [Helmut Finner, A Generalization of Hölder's Inequality and Some Probability Inequalities](https://doi.org/10.1214/aop/1176989534)

Hölder on the table index gives $`\sum_tQ_t^{1/a}\le\prod_j2^{\alpha_jd_j/a}`$, since each expected list size is at most $`2^{d_j}`$. Now $`p\le\sum_t\min(P_t,Q_t)`$. Bound each minimum by $`P_t^{(2a-2)/(2a-1)}Q_t^{1/(2a-1)}`$ and use Hölder again, since $(a-1)/(2a-1)+a/(2a-1)=1$. The result is

```math
-\log_2 C \ \le\ \frac{\sum_j\alpha_jd_j+(2a-1)\log_2(1/p)}{a-1}.
```

The event and the bound allow a table value selected after all hidden source randomness is known. They make no assumption that the true witness bits or keys can be recovered from the table.


<a id="writers-witnesslocalsyntax--correlated-linear-views"></a>

#### Correlated linear views

If two witnesses instead see $AK$ and $BK$ of one uniform binary vector, let $`h=\dim(\mathrm{row}\,A\cap\mathrm{row}\,B)`$. Conditional on the $h$ common linear forms, the views are independent: extend their intersection basis separately to bases of the two row spaces. The concatenation of the common basis and the two extensions is independent. Apply the two-list bound conditionally, average the cubes of the conditional success probabilities, and use convexity. Two independent common views agree with probability $2^{-h}$. This proves $`C\ge2^{-h-d_1-d_2}p^3`$, attained for $p=1$ by appending the uniform common word to the product example. With $`p=1,d_1=d_2=0`$, the common output depends only on these common linear forms.


<a id="writers-witnesslocalsyntax--a-test-for-proposed-reductions"></a>

#### A test for proposed reductions

In a monotone formula system replace each variable $v$ by $`v_1\lor v_2`$ with identical weights. Any satisfying assignment lifts into either copy, giving two disjoint witnesses whenever the original has one. Conversely projecting any clone assignment to the original preserves every formula's truth and cannot increase its weight. This preserves even the optimum for satisfying a prescribed fraction of formulas. A constant number of copies changes the formula degree by a constant factor, preserving the logarithmic record width in the masked-share construction.

Suppose a proposed compiler first builds an arbitrary, fixed $`g`$-gate circuit from a witness and its selected keys. It may append $e$ arbitrary binary gates, tap any existing wires, and choose an output, even after seeing **all** keys. On $q$ primaries those extra choices cost at most $`d=2e\lceil\log_2(q+g+e+2)\rceil+4e+O(\log(q+g+e+2))`$ bits by listing the two input pointers and opcode per appended gate. The bound also permits changes inside the base circuit if their descriptions are charged to $d$. When $g=\Theta(M/\log M)$, $q$ is logarithmic, and $e=o(g)$, the extra description is $o(M)$. The preceding theorem implies a common table computable this way from either disjoint lift, with constant joint success, has collision entropy $o(M)$ on YES. A proposed YES ensemble retaining $\Omega(M)$ independent bits of collision entropy must use $\Omega(M)$ additional globally dependent description bits. Arbitrary rewiring of the entire base circuit can spend those bits.

For $`d_1+d_2=O(\log n)`$ and constant $p$, independent samples give equal whole tables with inverse-polynomial probability on YES. If a proposed writer also promises a polynomially separated upper bound on the NO collision probability, repeated independent comparisons distinguish the cases in randomized polynomial time. For instance, a NO proof that almost all tables have large **conditional description complexity** supplies such a bound. Given the source and writer, any atom of probability at least $2^{-b}$ has a description of $b+O(\log b)$ bits by enumerating the outputs on all bounded-length random tapes and recording its rank among the heavy atoms. If those simple tables have total probability at most $\delta$, then the collision probability is at most $\delta^2+2^{-b}$. A large ordinary gate lower bound by itself places no such limit on collisions. A deterministic writer or a source-dependent fixed high-complexity table, for example, can give collisions with certainty.

These are restrictions on canonical outputs obtained independently from several witnesses. The common-address construction in `CanonicalColumns.md` uses a different interface: the unknown circuit has a shared decoder and one privately chosen compressed index for every sampled block. Its global index data can vary across the entire output.

<a id="writers-partialrepair"></a>

### 3.12  Signed-projection repairs for partial MCSP

Let $C(f)$ be minimum single-output, fan-in-two circuit size over the full binary basis, with constants and negations free. For an explicitly given partial Boolean table $p$, let $`C_*(p)`$ be the minimum over its completions. The circuit theorems below are checked in Lean. The comparison with encrypted records uses a public-pad hybrid from the supplied Revision 5 monograph.


<a id="writers-partialrepair--exact-recovery-from-one-row-per-payload"></a>

#### Exact recovery from one row per payload

A signed projection substitutes a constant or a signed primary input at each coordinate. Let $`\sigma:\{0,1\}^q\to\{0,1\}^n`$ and $`\pi:\{0,1\}^n\to\{0,1\}^q`$ be two such maps. Suppose every $p(\sigma(u))$ is specified and that its value $G(u)$ satisfies $G(\pi(x))=p(x)$ at every specified $x$. Then

```math
C_*(p)=C(G).
```

Indeed, any completion $f$ gives $G=f\circ\sigma$, while $G\circ\pi$ completes $p$. Either signed projection can be compiled into a circuit with the same gate count. Substitute each literal into the truth table of the first gate that reads it, using fan-out wherever the same bit is read again. Constants and signed output wires also cost zero. The Lean construction handles zero payload bits separately and checks the translated circuit's value at every wire.

For $q\le n$, the total query $(G,s)$ has at most $N=2^n$ rows and uses the original threshold $s$. Given the projections, tabulating $G$ and checking the two conditions takes $O(nN)$ elementary address operations. An example with $r=n-q$ tag bits specifies only rows $`(u,u_1,\ldots,u_1)`$, with arbitrary value $G(u)$ and $q\ge1$. It has exactly $2^q$ specified rows. For $r\ge1$, every fixed-tag slice has holes. The checked theorem gives exact equality for each $G$, even with a specified fraction $2^{-r}$.

The maps can also be found in polynomial time in several public promise families. For example, allow each of $r$ unknown tag maps to be 0, 1, $`u_i`$, or $`1-u_i`$ for one unknown payload coordinate $i$. There are at most $q4^r$ assignments per payload/tag split. Trying all splits adds at most $N$ trials. Computing the prescribed $G$ and checking consistency identifies a valid map. General lists with different arbitrary pivots at every tag can have $(2q+2)^r$ members. The theorem for that general case takes the maps as supplied input.


<a id="writers-partialrepair--three-probes-with-an-erased-row"></a>

#### Three probes with an erased row

Let $`\sigma_1,\sigma_2,\sigma_3`$ be signed projections from $q$ to $n$ bits. Suppose at each payload $u$ at least two probe rows specify the same bit $G(u)$, and $G\circ\pi$ still agrees with every specified label of $p$. Then

```math
C_*(p)\ \le\ C(G)\ \le\ 3C_*(p)+4.
```

Every completion realizes the prescribed majority. Run its three signed restrictions once apiece, then compute $(a\land b)\lor(c\land(a\lor b))$ with four gates. The two middle wires $a,b$ each have fan-out two. The left inequality follows by pulling $G$ back along $\pi$. Thus partial YES instances of cost at most $s$ and NO instances of cost exceeding $3s+4$ reduce to one ordinary total MCSP query at $3s+4$. The raw explicit table determines the probes' majority. A search over triples of constant tags, if needed, has at most $2^{3r}\le N^3$ trials per split.

A finite example has three payload bits, two tag bits, and public probes at tags 0, 1, 2. In lexicographic payload order, erase respectively tags $0,0,0,0,0,1,1,2$, and always erase tag 3. Give each remaining row at payload $u$ the bit $G(u)$. The three probes succeed at every payload for every $G$. Exhausting the 64 pairs of constants and signed input literals shows that none supplies a complete section with the payload unchanged. This demonstrates the extra scope of the majority hypothesis.


<a id="writers-partialrepair--the-all-completions-multiplexer"></a>

#### The all-completions multiplexer

For comparison let $p$ have $h$ holes and $q\ge1$ address bits. Form $U(x,y)$ with $h$ independent selector bits by returning $p(x)$ at each specified row and $`y_i`$ at hole $i$. Write $`f_b`$ for the completion at $y=b$. Then

```math
C(U)\ \ge\ h+\max_{b\in\{0,1\}^h} C(f_b).
```

After fixing any prefix of the selectors, the next selector $`y_i`$ remains essential at its own address. Any different address, which exists since $q\ge1$, ignores $`y_i`$. The restricted function therefore has a gate in its output cone that reads $`y_i`$. Fixing either value turns that gate into a constant or a possibly negated wire. Its consumers can absorb that unary map into their binary truth tables, so the circuit loses at least one gate at each step. Use this argument along a string attaining the maximum.

The same argument applies to a family of completions controlled by $r$ seed bits if there is a distinct designated address reading each bit directly and another address independent of the current bit at every step. If fewer than $2^h$ functions at arity $q$ have size at most $k$, one of the $2^h$ distinct completions exceeds $k$, giving $C(U)\ge h+k+1$. This can hold even for a partial table with constant-zero completion. The explicit length is $N2^h$. Hirahara's construction has at least $N/2$ holes, so this multiplexer cannot be written at polynomial length on that source. The paper's complementary domain-size bound and its gate-gap estimates appear in the proofs of Theorems 8.5 and 8.7. [Hirahara, FOCS 2022](https://eccc.weizmann.ac.il/report/2022/119/download/#page=33)


<a id="writers-partialrepair--affine-probes-on-hirahara-s-encrypted-records"></a>

#### Affine probes on Hirahara's encrypted records

The numerical factor 3 in the positive reduction fits inside Hirahara's growing gap. In the paper's notation, YES circuits have size $O(s/\log s)$ while the NO bound is $\Omega(gs/\log s)$, with $g$ a positive power of a logarithm. The published reduction is randomized. Its encrypted-record geometry gives a different restriction on the probes. [Hirahara, Theorem 8.5 and Lemma 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/#page=33)

Fix a formula $j$ with $m\ge2$ disjoint term occurrences in the OR-copy and XOR-share implementation. The record address contains the public seed $z$ and ciphertext $`c=v+p_j(z)`$, with addition over $`\mathbb F_2`$. The pad itself is computed by the encoder from its sampled keys. Each term's plaintext leaves have parity equal to the common secret. If $`t_i`$ is the incidence vector of term $i$, write $H$ for the matrix with rows $`t_1+t_i`$, $2\le i\le m$. These $m-1$ rows are independent because term occurrences have disjoint active slots. A necessary validity condition is $`Hc=Hp_j(z)`$. Additional padding conditions only decrease coverage. [Hirahara, Lemma 4.5 and proof of Theorem 5.2](https://eccc.weizmann.ac.il/report/2022/119/download/)

Use the good-key event stated in the public-compression proof in Revision 5, Chapter 9. Its public-pad hybrid bounds the error of a public test of the seed and the pad, with $O(\log |I|)$ local parameter bits, by $1/g$ when replacing the real pad by a uniform pad independent of the seed. In particular, for any nonzero pad mask $w$, any seed mask $a$, and constant $b$,

```math
\left|\mathbb E_z (-1)^{w\cdot p_j(z)+a\cdot z+b}\right|\le 2/g.
```

The seed and pad masks have logarithmic length, and the good event applies simultaneously to these tests. This input about the encrypted source is analytic. The checked Lean circuit theorems above do not assume a pad hybrid. Supplied Revision 5 monograph, Chapter 9 · [Hirahara's underlying reconstruction, Lemmas 6.6, 8.1 and 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)

Consider **any affine ciphertext probe** $`c_j(z,u)`$ at physical seed $z$, where $u$ is a separate payload. Even if its coefficients were chosen after looking at the sampled keys, at each fixed $u$

```math
\Pr_z[(j,z,c_j(z,u))\text{ is valid}]
\ \le\ 2^{-(m-1)}+(1-2^{-(m-1)})\,\frac2g .
```

To prove this, set $`D(z)=H(c_j(z,u)+p_j(z))`$. The indicator of $D=0$ is the average of $(-1)^{\lambda\cdot D}$ over the $2^{m-1}$ syndrome masks $\lambda$. The zero mask contributes 1. Each nonzero mask has $H^\mathsf{T}\lambda\ne0$, and $`\lambda\cdot Hc_j(z,u)`$ is a seed parity plus a constant. The public-pad bound applies to each character using only its two masks and constant. Averaging proves the displayed inequality. This also allows an invertible affine seed reparametrization for each fixed payload, since the physical seed remains uniform and the ciphertext is affine in it.

For $m=2$, each probe covers at most $1/2+1/g$ of seeds. Three probes cover fewer than two specified rows on average once $`g\gt 6`$, so no triple can guarantee at least two at every payload and seed. For $m\ge3$ and $`g\gt 6`$, the displayed bound is below $1/2$; no finite list of these probes can guarantee a strict majority of specified rows everywhere. The copied-alphabet presentation in Revision 5 has many terms per nonempty constraint, with $m$ at least the number of copies of one accepting tuple. The bound approaches $2/g$ as $m$ grows. It concerns probes preserving the formula and leaving the physical seed uniform with an affine ciphertext. A nonlinear probe with access to the actual pad can land on a valid row with probability one.


<a id="writers-partialrepair--reproduction"></a>

#### Reproduction

From the checked project root, run `lake env lean ../round2/formal/LiteralRepair.lean`. Its five public theorems include the signed projection compiler, exact section equality, four-gate majority combination, three-probe theorem, and repeated-tag example. Running `python repair_examples.py` beside the module verifies the 64-section example and 16,384 small pad/probe pairs against the character bound, including 10,752 strictly subunit bounds and 337 equality cases.

<a id="writers-commonheaderencodings"></a>

### 3.13  Independent key layers for total verifier tables

The encrypted weighted-DNF construction gives the satisfying witness access to party keys. A candidate total writer could use those keys to evaluate an entirely different predicate at each address. We examine what happens if several independent key layers can evaluate that predicate using one common header. A frequent output of a local oracle algorithm has a small ordinary circuit that can be found and checked in randomized polynomial time. Even if only YES has local decoders, comparing the resulting certificates to the claimed ordinary NO cutoff can yield a BPP decision algorithm for the source. A separate construction gives a deterministic many-one reduction from a sufficiently gapped affine family of randomized total writers. The existence of a writer with the required gap is open.

Write $\mathcal C(y)$ for the minimum size of a fan-in-two Boolean circuit for a truth table $y$ of length $L=2^q$. Every binary Boolean gate is available and negations and constants are free. Logarithms with base two are written $`\log_2`$. Natural logarithms are written $\ln$.



<a id="writers-commonheaderencodings--computing-a-frequent-truth-table"></a>

#### Computing a frequent truth table


A deterministic row algorithm takes an address $`z\in\{0,1\}^q`$ and queries a key of $M\ge 1$ bits. Its oracle circuit contains at most $t$ bit-query gates in total and $a$ ordinary gates. A query address can depend on the answers of earlier gates. The ordinary count includes computations depending on the fixed instance, any fixed header and the choice of a local term for an address. Hardwiring these quantities into an ordinary circuit is allowed. A free lookup into an address-dependent side table would be an additional oracle. All queried key coordinates are valid.

Let $`\ell=\max(1,\lceil\log_2 M\rceil)`$ and $R=20(q+1)+1$. For $0\lt \alpha\le1$, set
```math
m=\left\lfloor\frac{\ln(1/\alpha)}{\ln(3/2)}\right\rfloor,\qquad
d_R=\lceil\log_2(R+1)\rceil,
```
and define an explicit gate bound

```math
S(\alpha)=R\big[a+t\{4t\ell^2+2tm(\ell+1)+3\}+2d_R\big]+2d_R .
```

When a collection of row algorithms uses different parameters, a common upper bound can be substituted in this formula.


**Theorem 1.** 
Let $K$ have $M$ independent fair bits, and let $F(K)$ be the entire truth table of the row algorithm. If $`\mathbb P[F(K)=y]\ge\alpha`$, then $\mathcal C(y)\le S(\alpha)$. In the proof one obtains a partial assignment to at most $tm$ key coordinates after which every row has probability at least $2/3$ of agreeing with $y$.



**Proof.** 
Initially condition on the entire key cube. At a current subcube $E$ the conditional probability $`\beta=\mathbb P[F(K)=y\mid E]`$ is positive. If some row has agreement less than $2/3$ on $E$, its query decision tree partitions $E$ into nonempty subcubes by transcripts. On each transcript the row output is fixed. Every occurrence of $F(K)=y$ belongs to an agreeing transcript. These transcripts together have conditional probability less than $2/3$, so one of them has conditional full-table probability at least $3\beta/2$. Replace $E$ by that subcube. Each such step fixes at most $t$ new bits. Since the conditional full-table probability never exceeds one, the number of steps is at most $m$. On termination all rows satisfy the desired conditional agreement bound.

For $t=0$ the row algorithm itself computes $y$. For $t\ge1$, identify addresses to the raw key with distinct points of the field of $2^\ell$ elements. Choose the coefficients of a polynomial of degree less than $t$ independently and uniformly in this field. At each address output one fixed nonzero binary linear coordinate of its value. Vandermonde interpolation makes the outputs at any at most $t$ distinct addresses independent fair bits. This also works if $`t\gt M`$ because no experiment uses more than $M$ distinct addresses. Override the bits at the prescribed coordinates of $E$ by their prescribed values. For every possible decision-tree transcript of a single row, its probability under these generated keys agrees exactly with that for the uniform distribution on $E$. This follows by applying independence to the distinct unprescribed coordinates in that transcript, including when later addresses depend on earlier answers.

Choose $R$ independent polynomials and take the majority of the $R$ row outputs. The probability of failure on a given row is at most $\exp(-R/18)$ by the Bernoulli tail bound. Since $L\exp(-R/18)\lt 1$, a fixed choice of the polynomials computes $y$ on every row. These coefficients and the partial assignment may depend on $y$. An ordinary circuit witnessing $\mathcal C(y)$ may contain them as constants.

In a binary polynomial basis, schoolbook multiplication in the field takes at most $\ell^2$ AND gates and $\ell^2$ XOR gates for unreduced convolution. Reducing the resulting polynomial modulo a fixed degree-$`\ell`$ irreducible polynomial takes at most $(\ell-1)\ell$ more XOR gates by eliminating higher-degree coefficients in decreasing order. Horner evaluation with additions therefore takes at most $4t\ell^2$ gates per query. To override a generated bit, form disjunctions of address-equality tests for the prescribed zero and one positions. Each equality takes at most $\ell-1$ gates, the two disjunctions use at most $tm$ gates altogether, and combining the flags with the generated bit uses at most two more gates. The looser bound $2tm(\ell+1)+3$ in (1) includes these gates. A $`d_R`$-bit counter can add each majority input with at most $`2d_R`$ XOR and AND gates. Comparing the result with the fixed majority threshold takes at most $`2d_R`$ further gates. Adding these costs proves (1).
 ∎



**Theorem 2.** 
Suppose the row oracle circuit is given explicitly. There is a randomized algorithm which, on input $y,\alpha,\eta$ with $0\lt \alpha\le1$ and $0\lt \eta\lt 1$, either fails or returns a verified ordinary circuit for $y$. If $`\mathbb P_K[F(K)=y]\ge\alpha`$, it returns such a circuit with probability at least $1-\eta$. Its running time is polynomial in the input size, $M,L,t,1/\alpha$ and $`\log_2(1/\eta)`$. Put
```math
m'=\left\lceil\frac{\ln(1/\alpha)}{\ln(4/3)}\right\rceil,\qquad
S_{\rm alg}(\alpha)=R\big[a+4t^2(m'+1)\ell^2+2d_R\big]+2d_R .
```
Each circuit returned has at most $`S_{\rm alg}(\alpha)`$ gates.



**Proof.** 
If $t=0$, verify the supplied ordinary circuit directly. Otherwise build a list of address constraints $E$ of the form $F(K)(z)=y(z)$. Initially the list is empty. If $y$ is an $`\alpha`$-frequent atom, every such list is satisfied by a uniform key with probability at least $\alpha$. At each stage estimate the agreement of each row under the uniform distribution conditioned on $E$, using fresh samples and additive accuracy $1/24$. If all the estimates are at least $17/24$, stop. Otherwise add an address with estimate less than $17/24$. On the event of accurate estimates, adding a row multiplies the mass of $E$ by at most $3/4$. Since the mass stays at least $\alpha$ for a frequent atom, there can be at most $m'$ additions. The algorithm fails if it would exceed this limit. When it stops with accurate estimates, every row has conditional agreement at least $2/3$.

A uniform key conditional on $E$ can be obtained by rejection sampling complete independent $`M`$-bit keys. The retained keys are independent. For failure budget $\rho$, $O(\log(L/\rho))$ retained keys suffice for simultaneously estimating all the row means to the stated constant accuracy. Limit the number of attempts to $O((\log(L/\rho)+\log(1/\rho))/\alpha)$ with sufficiently large absolute constants and fail if there are too few retained keys. If the mass of $E$ is at least $\alpha$, the binomial tail bound makes premature failure have probability at most $\rho$. Use fresh batches at each of at most $m'+1$ stages. Accounting for the stages by a union bound is valid even though their address lists are chosen adaptively.

For producing the returned gates, replace uniform keys by $`t(m'+1)`$-wise independent keys, given by field polynomials as in Theorem 1. The probability of $E$ and the joint probability of $E$ and agreement on any one row are exactly the same under both distributions. Each of these experiments uses at most $t(m'+1)$ adaptive bit queries, and for a fixed list of addresses its transcript probabilities are preserved. On the final list and with accurate estimates, the generated keys therefore also have mass at least $\alpha$ on $E$ and conditional agreement at least $2/3$ on every row. Retain $R$ independent generated keys satisfying $E$, form their hardwired majority circuit, and verify the result on all $L$ rows. One completed batch succeeds with probability at least $`1-L\exp(-R/18)\gt 1/2`$. Repeating $O(\log(1/\eta))$ independent batches gives the claimed guarantee after distributing failure probability over all sampling phases. Every rejection batch has a polynomial attempt limit of the same form as above, including when the target has smaller mass. For the final batches take the target number of retained keys to be $R$. One may find the irreducible polynomial for the field deterministically in time polynomial in $M$ by enumerating degree-$`\ell`$ polynomials and testing irreducibility, since $2^\ell\le 2M$.

Each lookup now uses at most $4t(m'+1)\ell^2$ ordinary gates. The majority construction has the same cost as in Theorem 1. Verification ensures every returned circuit computes the requested whole table regardless of the target frequency.
 ∎




<a id="writers-commonheaderencodings--a-common-header-and-multiple-whole-table-reconstructions"></a>

#### A common header and multiple whole-table reconstructions


Fix the source instance. Let $`K_1,\ldots,K_k`$ be independent key blocks, each a vector of independent fair bits, with $k\ge2$. A writer can use all of them and additional coins to produce a single $`b`$-bit header $H$ and a total table $T$. The header can depend arbitrarily on all the keys. For each $i,h$ there is a fixed row algorithm producing $`F_{i,h}(K_i)`$. The ordinary and oracle gate counts are bounded by the parameters used in (1). A reconstruction event $G$ of probability $p$ satisfies
```math
T=F_{i,H}(K_i)\quad\hbox{on }G\quad\hbox{for each }i.
```
These are equalities of entire tables on the same draw. A local choice hardwired for a fixed source instance is allowed as long as it is independent of the fresh keys and its row evaluation is charged. We never require conditional independence given $H$.


**Theorem 3.** 
For every $0\lt \alpha\le1$,
```math
\mathbb P[\mathcal C(T)\gt S(\alpha)]\ \le\ 1-p+2^b\alpha^{k-1}.
```
In particular, choosing $\alpha=(\delta/2^b)^{1/(k-1)}$ bounds the right side by $1-p+\delta$ for $0\lt \delta\lt 1$.



**Proof.** 
For fixed $h$ set $`P_{i,h}(y)=\mathbb P_{K_i}[F_{i,h}(K_i)=y]`$. Independence of the unconditional key blocks gives
```math
\mathbb P[G,H=h,T=y]\le\prod_{i=1}^k P_{i,h}(y).
```
Indeed the event on the left implies all the events in the product with that fixed $h$. If $`\mathcal C(y)\gt S(\alpha)`$, Theorem 1 gives $`P_{i,h}(y)\lt \alpha`$ for every $i$. Sum over such $y$, bound the first $k-1$ factors by $\alpha$, and use $`\sum_yP_{k,h}(y)=1`$. The contribution from each header is at most $\alpha^{k-1}$. Add the probability of $G^c$.
 ∎



**Consequence at a single cutoff.**

If each NO instance also admits the layer reconstructions on a joint event of probability $p\ge2/3$, take $\delta=1/12$. At least $7/12$ of its tables have circuits of size at most $S((12\cdot 2^b)^{-1/(k-1)})$. Soundness requiring $`\mathbb P[\mathcal C(T)\gt h]\ge2/3`$ is then impossible for every cutoff $h$ at least this large. A rule which only reconstructs for choices extendible to a satisfying global witness supplies no reconstruction guarantee on a NO instance. Its NO complexity remains a separate question.


**A changed verifier predicate.**

Consider a constraint $j$ with explicitly listed accepting terms and a public seed $z$. In each copied layer suppose that party keys in a term $u$ permit local evaluation of a pad bit $`d_{j,u}(z)`$. Designate a public reference value $`d_{j,*}(z)`$. Suppose a single header $H$ enables the relative pad $`d_{j,u}(z)\mathbin\oplus d_{j,*}(z)`$ to be evaluated for every locally accepting term. For any public Boolean verifier $V$, including a nonlinear verifier, use the total label
```math
T(j,z,v)=V\big(j,z,v,d_{j,*}(z)\big)
```
at every address, with the convention for unused address codes included in the charged row algorithm. A term recovers the reference bit and hence this verifier label. If each constraint has one available local term in each of $k$ independent copied layers, select the first such term in each layer for each constraint. This constructs the algorithms in Theorem 3 on any instance where the stated relative-pad property holds. Their cost includes selecting the term and evaluating $V$ and the relative pad from $H$. The number of distinct parties used by the entire first-term selection may be large on NO. Its key probes are still local on each row. This is the distinction used by Theorem 1. A separate header of $b$ bits at every address instead contains up to $bL$ bits in total. A short program generating those headers can be included with its actual bit length and gate cost.


**Allowing exceptional addresses.**

Write $`V_e=\sum_{j=0}^e\binom Lj`$ for $0\le e\le L$. Suppose the reconstruction event instead guarantees that each layer's table is within $e$ bit flips of $T$. A fixed pattern of at most $e$ flips has a row circuit of at most $e(q+1)+1$ gates using address-equality tests. For each fixed header there are at most $`V_e^k`$ choices of the $k$ correction patterns. Apply the fixed-header proof with the row algorithms corrected by these patterns and take a union bound. Consequently
```math
\mathbb P[\mathcal C(T)\gt S_e(\alpha)]\le 1-p+2^b V_e^k\alpha^{k-1},
```
where $`S_e`$ substitutes $a+e(q+1)+2$ for $a$ in (1). Alternatively, a sharper cutoff is $S(\alpha)+e(q+1)+2$ with the same probability bound. If $y$ is above this sharper cutoff, every table within $e$ flips of $y$ is above $S(\alpha)$. The chance that layer $i$ falls in that ball is then at most $`V_e\alpha`$. The sum over all centers $y$ of the last layer's ball probabilities is $`V_e`$. Bounding the other $k-1$ layers by $`V_e\alpha`$ proves the sharper claim, including arbitrary correlations of the error patterns with the keys.



<a id="writers-commonheaderencodings--yes-only-recovery-from-public-local-candidates"></a>

#### YES-only recovery from public local candidates


On a satisfiable source instance, a global witness can choose a local term for each constraint. The following argument allows even the choices of local candidates to depend on the entire random draw, including the keys of other layers. It needs each candidate's evaluation to use only its own layer. The code and parameters of every candidate must be publicly constructible in polynomial time.

Split the address into a slice number and a within-slice address of $q$ bits. Let $J=2^d$ be the number of slices, using public cheap padding if needed. The explicit table has $JL$ bits. For each slice $j$, layer $i$, instance $x$ and actual public $`b`$-bit header $h$, a polynomial-time procedure lists at most $B\ge1$ candidate row circuits. Every candidate meets the $a,t,M$ bounds above. The writer is a polynomial-time randomized algorithm which emits $H,T$, and the cutoff $`h_x`$ is computable in polynomial time. The draw includes the independent uniform key blocks $`K_i`$.


**Theorem 4.** 
Suppose that on each YES instance there is an event of probability $p\ge2/3$ on which, for every slice $j$ and layer $i$, some candidate from its public list at $(j,i,H)$ computes the *entire* slice $`T_j`$ using $`K_i`$. Assume on each NO instance that $`\mathbb P[\mathcal C(T)\gt h_x]\ge2/3`$. Set
```math
\alpha=(24J\,2^b B^k)^{-1/(k-1)}
```
or use any smaller positive rational value. Suppose $1/\alpha,J,B,k,M,L,a,t$ are polynomial in the source size and

```math
h_x\ \ge\ J S_{\rm alg}(\alpha)+3(J-1)
```

on YES. Then the source promise has a BPP algorithm. For an NP-hard source obtained by a deterministic polynomial-time promise reduction this gives $\mathrm{NP}=\mathrm{RP}$.



**Proof.** 
Fix a YES instance, a slice $j$ and a fixed header value $h$. For a table value $y$ on that slice, call it frequent if some candidate in any layer at $(j,h)$ outputs it with probability at least $\alpha$ over that layer's *unconditional* uniform key. Let
```math
Q_i(y)=\mathbb P_{K_i}[\text{some candidate in layer }i\text{ outputs }y\text{ on slice }j\text{ at }h].
```
For an infrequent $y$, $`Q_i(y)\le B\alpha`$ for every $i$. On any single draw there are at most $B$ distinct candidate output tables per layer, giving $`\sum_y Q_k(y)\le B`$. The event of common recovery, header $h$ and $`T_j=y`$ implies one of the candidate outputs equals $y$ in each layer. The independence of the key blocks gives an upper bound of $`\prod_i Q_i(y)`$, even for choices of candidate made after seeing the full draw. Summing over infrequent $y$ bounds the resulting mass at that header and slice by $B^k\alpha^{k-1}$. Summing over all headers and slices, the probability of common recovery with any infrequent slice at its actual header is at most $1/24$.

Sample the writer and run Theorem 2 on the explicit $`T_j`$ for every candidate of every slice at $H$. Use sufficiently small individual failure probabilities to get, with probability at least $1-1/24$, a verified small circuit for every slice that has a frequent candidate. If all slices have a verified circuit, join one per slice with a binary selection tree indexed by the slice number. Each internal multiplexer uses at most three ordinary gates, yielding the right side of (2). Accept only if all circuits have passed full verification and the actual total size is at most the given cutoff. This test is polynomial. On YES it accepts with probability at least $2/3-1/24-1/24=7/12$. On NO, acceptance provides an explicit ordinary circuit at the cutoff, so it has probability at most $1/3$. Amplification gives a BPP decision algorithm for the promise. Composing with the deterministic source reduction puts SAT in BPP. Amplify that decision algorithm to small inverse-polynomial error at each step of SAT self-reduction, and verify the produced assignment. This gives an RP algorithm for SAT, hence $\mathrm{NP}=\mathrm{RP}$.
 ∎


If $b/(k-1)=O(\log n)$ and $J,B$ are polynomial, one can choose a polynomially inverse rational $\alpha$ by rounding its base-two logarithm down to the next smaller reciprocal power of two. Formula (2) is a substantive restriction on the oracle gates, the public verifier cost, and the source cutoff. For example, if each slice has polylogarithmic $a,t,\log M,q$ and $b=O(\log n)$, its cost is polylogarithmic. A cutoff growing faster than $J$ times that polylogarithm satisfies the gate comparison. Hirahara's primitive hardwired raw-key lookup is expensive, while his Lemma 8.1 supplies a local amplifier with a small ordinary oracle skeleton. Any added verifier and any row-address transformation must satisfy their own bounds for this application. A decoder that treats the same random array as free side information in all layers may destroy the necessary independence. A global witness that accesses parties across slices in a manner outside the specified candidate lists also falls outside this argument.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 7 · [Page 4 →](page-4.md)

<!-- navigation:end -->
