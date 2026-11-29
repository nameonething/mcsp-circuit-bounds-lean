<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 7 · [Page 3 →](page-3.md)

# Part 3. Partial tables, total writers and unrestricted sharing

<!-- navigation:end -->

<a id="writers-layered-tables--synthesizing-the-memory-with-binary-gates"></a>

#### Synthesizing the memory with binary gates

Here is the joint lookup bound used above. A memory has $2^p$ rows, $m$ output bits per row, and $M=2^p m$ total stored bits, with $p$ of order $\log M$ and at least $`j=\lceil2\log_2\log_2 M\rceil`$. Split the address into $p-j$ high bits and $j$ low bits. Compute all minterms for the two parts, sharing prefixes, in $O(2^{p-j}+2^j+p)$ gates. Partition the $2^j$ low minterms into groups of at most

```math
b=\lfloor\log_2 M-4\log_2\log_2 M\rfloor
```

terms. Compute the OR of every subset in each group by extending smaller subsets. This costs at most $\lceil2^j/b\rceil2^b$ gates in total. Every output on a particular high address is the OR of at most $\lceil2^j/b\rceil$ precomputed wires, one per group. Combine these wires, gate the result by its high minterm, and OR over high assignments. The remaining cost over all outputs is at most $M/b+O(M/2^j)$. The two shared preprocessing terms are $O(M/(\log M)^2)$ for these parameters. Consequently the joint memory has a circuit of size

```math
\frac{M}{\log_2 M}+O\!\left(\frac{M\log_2\log_2 M}{(\log_2 M)^2}\right).
```

Our $p$ is asymptotic to $`\frac12\log_2 M`$. Substitute the estimates for $M$ and $P$, use $K\ge\ell^3$ and $\log E=O(\ell)$, and add the routing and decoding gates to obtain the claimed scalar upper bound. This elementary synthesis argument is included because independently synthesizing every output bit would give the wrong leading constant for a wide memory.


<a id="writers-layered-tables--counting-small-circuits"></a>

#### Counting small circuits

Every minimum circuit for a nontrivial scalar table can be trimmed to gates reachable backwards from its output. Traverse from the output in depth-first order, with ordered operands. The first visit to a gate makes it an internal node of an ordered binary tree. Every other operand visit is a leaf naming a primary input, a constant, or a gate already visited. With $g$ gates this tree has $g+1$ leaves. There are at most $4^g$ shapes, $16^g$ gate labellings, and $(q+g+2)^{g+1}$ leaf-name lists, where $`q=\ell+\lceil\log_2 u\rceil`$. Some such descriptions are invalid, which only enlarges the upper bound. Size zero, constant outputs, and summing over $g\le s$ are covered by the following estimate:

```math
\log_2 \#\{H:C(H)\le s\}
\ \le\ (s+1)\log_2(q+s+2)+6s+\log_2(s+1)+O(1).
```

Here $q=O(\log E)$. Put $`a=\log_2 E`$. At $`s=s_0\le E/a+O(1)`$, $`\log_2(q+s+2)\le a-\log_2 a+O(1)`$. The count logarithm is at most $`E-\Omega(E\log_2 a/a)`$. Independent uniform indices give every possible table probability exactly $2^{-E}$ by injectivity of each section map. Multiplying proves the probability estimate. Particular deterministic choices, such as choosing a zero section everywhere when it is available, can have much smaller circuits.


<a id="writers-layered-tables--consequence-for-attempted-reductions"></a>

#### Consequence for attempted reductions

The integer $e$ is computable in deterministic polynomial time by multiplying the $L$ public alphabet sizes and taking the floor binary logarithm of the product. All lengths in that operation are polynomial in $h$ under the hypotheses. Hence $`s_0`$ is computable as well.

Suppose a SAT reduction of the stated form sends a YES formula to $C(H)\le s(x)$ with probability at least $2/3$, and a NO formula to $`C(H)\gt s(x)+\Delta(x)`$ with probability at least $2/3$, where $s(x)$ is a deterministic polynomial-time cutoff. A gap of at least $cE\log\log E/(\log E)^2$ for a sufficiently large fixed $c$ puts SAT in P. On all sufficiently large YES inputs the lower-tail bound forces $`s(x)\gt s_0`$. On NO inputs a cutoff above $`s_0`$ would put its soundness threshold above the universal upper bound. Comparing the two integers therefore decides SAT, with finitely many short inputs handled separately. A fixed multiplicative gap $`C(H)\gt (1+\eta)s(x)`$ on NO, for any fixed $`\eta\gt 0`$, works by the same comparison: whenever $`s(x)\gt s_0`$, $\eta s(x)$ eventually dominates the error term.

If $s$ depends on the sampled indices or additional reduction coins, apply that comparison to the sampled cutoff. On YES its acceptance probability is at least $`2/3-\Pr[C(H)\le s_0]`$ and on NO it is at most $1/3$. This yields a bounded-error polynomial-time SAT algorithm if the proposed sampler and cutoff run in polynomial time. Amplification and SAT witness search then give $\mathrm{NP}=\mathrm{RP}$. Exact independent sampling has an ordinary polynomial-time implementation for the linear case below. For non-dyadic alphabets, statistical distance $o(1)$ from the uniform product suffices and can be attained by polynomially capped rejection sampling. The deterministic-cutoff conclusion also tolerates this error. The statement leaves smaller gaps, correlated choices between layers, and families outside the local resource bounds open.


<a id="writers-layered-tables--affine-incidences-and-graph-encodings"></a>

#### Affine incidences and graph encodings

For each $t$, let $`A_t`$ be a public binary matrix with $u$ rows and $v$ columns, and $`b_t`$ a public $`u`$-bit vector. Their entries can depend on the graph, the layer, and the row and column indices. Suppose they have the preceding polynomial local evaluation bounds, $u,v$ are polynomial in $h+\ell$, and the writer uses a fresh uniform vector $`Z_t\in\mathbb F_2^v`$ in each layer. Its section is $`A_t Z_t+b_t`$.

Gaussian elimination gives a canonical independent list of $`r_t=\mathrm{rank}\,A_t`$ columns. Every image point has a unique $`r_t`$-bit coefficient vector in this basis, even when the original $`Z_t`$ had redundant coordinates. Computing the ordered basis and evaluating one indicated row take polynomial time in $h+\ell$. Set $`d_t=2^{r_t}`$ in the theorem. Its entropy is exactly

```math
E=\sum_{t=0}^{L-1}\mathrm{rank}_{\mathbb F_2}(A_t).
```

This sum can vary with the instance and is polynomial-time computable. For $E\ge L$ and sufficient polynomial padding, a graph-dependent change of basis, a different rank in each layer, arbitrary affine offsets, and nonuniformly wide sections all obey the same estimate. In particular, packing an independently masked target table and its incidence table together this way cannot yield a robust NP-hard gap unless the indicated complexity collapse holds. The separate tagged-table result obtains a two-gate obstruction for a particular incidence layout without this asymptotic error. [Tagged incidence tables](page-1.md#writers-tagged-incidence-tables)


<a id="writers-layered-tables--how-much-correlation-between-layers-can-the-test-tolerate"></a>

#### How much correlation between layers can the test tolerate?

The synthesis bound holds for every joint choice of indices. If the joint distribution on the emitted tables has min-entropy at least $E-d$, each table has probability at most $2^{-E+d}$. The same counting proof bounds the lower tail by $2^{d-\Omega(E\log\log E/\log E)}$. Hence $d=o(E\log\log E/\log E)$ leaves the additive-gap classifier valid. It suffices that this entropy bound hold on YES instances, since the synthesis upper bound on NO is pointwise.

There is a wider range for a fixed multiplicative gap. For example, start with the locally indexed affine sections above and choose their basis coefficients uniformly subject to publicly given linear equations coupling different layers. Assume consistency. The joint tables are uniform on an affine family of some dimension $R\le E$, computed by Gaussian elimination on the public equations. Suppose $`\lambda\gt 1`$ is the intended multiplicative gap and $E/R\le\lambda-\delta$ for a fixed $`\delta\gt 0`$ throughout the promise. Then the same deterministic-cutoff SAT reduction again puts SAT in P. The usable threshold now is $`s_R=\lfloor R/\lceil\log_2 R\rceil\rfloor`$. Counting gives a vanishing probability of $`C(H)\le s_R`$ on YES. On NO the universal upper bound is $`(1+o(1))E/\log_2 E\lt \lambda s_R`$ uniformly, since $R\le E$, $R$ tends to infinity and $E/R\le\lambda-\delta$. The deterministic comparison is therefore valid on both sides, even when the rank loss is a fixed positive fraction of all section bits. With efficiently sampled key-dependent cutoffs, the corresponding conclusion is $\mathrm{NP}=\mathrm{RP}$ as above. Linear constraints supplied by an efficient polynomial-length matrix suffice for this computation.

The finite checker synthesizes actual two-input gates for shared memory lookups, checks irregular mixed-radix packing including word crossings and empty groups, and enumerates small affine images with nontrivial kernels. The asymptotic gate bounds above are paper proofs. [Verification](../12-replay-and-sources.md#verification)

<a id="writers-proofindexedtables"></a>

### 3.5  One ordinary MCSP query from locally certified partial labels

The compiler's finite truth-table semantics and decoder agreement are verified in Lean. The YES gate overhead and the transfer from a circuit to a time-unrestricted short program are proved below. [Finite verification](../../sources/rounds-9-12.md#src-round11-ordinary-guardprojection-lean)

Hirahara's partial-MCSP hardness theorem has a stronger NO conclusion than a gate lower bound. It excludes every sufficiently short **program**, with unrestricted running time, from predicting labels much better than chance. This permits all proof addresses of one ordinary scalar table to be searched in the soundness proof. A unique proof among polynomially many addresses is enough. No circuit for finding that proof is needed. [Hirahara, Theorem 1.2 and Lemma 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)


<a id="writers-proofindexedtables--a-deterministic-single-query-transformation"></a>

#### A deterministic single-query transformation

Let $`f:\{0,1\}^n\to\{0,1,*\}`$ be an explicit partial table and let $D$ be a distribution on its specified inputs. A public explicitly evaluable Boolean relation $V(x,w)$, with $b$ proof bits, certifies some specified rows. Require $V(x,w)=0$ whenever $`f(x)=*`$. Define $`P=\{x:\exists w\,V(x,w)=1\}`$. The printed scalar table on $n+b+1$ inputs is

```math
T(x,w,t)=[V(x,w)=1\text{ and } f(x)=t].
```

There are $2^{n+b+1}$ rows. For $b=O(n)$ and polynomial-time relation evaluation it can be written deterministically in time polynomial in the explicit source size. The writer uses only $V$ and the specified labels.

* **YES.** Suppose a circuit with $s$ gates agrees with $f$ on $P$, and $V$ has some circuit with $d$ gates. Then $C(T)\le s+d+2$ using one equality and one AND gate. Both circuits can depend nonuniformly on a satisfying witness. The table writer does not need their descriptions.
* **NO.** Suppose every program of binary description at most $B$ has $`D`$-agreement at most $1/2+\epsilon$, and $`D(P)\gt 2\epsilon`$. Given any circuit for $T$, a program enumerates all pairs $(w,t)$ at the requested $x$. If it finds a one, it outputs that tag $t$. Otherwise it outputs a fixed bit. One of the two fixed bits gives agreement at least $1/2+D(P)/2$, by averaging their accuracies. The program does not contain $V$, the source formula, any proof, or any samples of $D$. Thus it refutes the NO premise whenever the encoded circuit plus its interpreter and parameters fits in $B$.

Explicitly, a live $`g`$-gate circuit on $q=n+b+1$ primaries, with free constants and output sign, has a depth-first code of at most

```math
6g+2+(g+1)\lceil\log_2(q+g+2)\rceil
```

bits, plus $O(\log(q+g+2))$ self-delimiting bits for the parameters and the interpreter. Expand a gate at its first visit. The tree has $2g+1$ shape tags, four opcode bits per internal node, one polarity bit, and $g+1$ named leaves. Later visits refer to the original gate number. If the bound at $g=s+d+2$ fits in $B$ with this overhead, the table and that single cutoff distinguish the promise. The exponential-in-$`b`$ evaluation count never multiplies the circuit *description*. Neither a density of proofs per certified row nor a small deterministic circuit for the domain indicator occurs in the result.

For exact NO program hardness and all positive labels certified, the shorter one-rail table $`T_1(x,w)=V(x,w)\land[f(x)=1]`$ suffices. Its YES cutoff is $s+d+1$. Its existential projection is a total completion of $f$, so a short circuit again gives a short program for a completion. More generally, for any total two-tag representation whose search can return zero, one or two distinct labels, predict the unique returned tag and otherwise use one of two constant defaults. Its best agreement is at least

```math
\tfrac12+\tfrac12\bigl(D[\text{unique correct tag}]-D[\text{unique wrong tag}]\bigr).
```

This follows pointwise by averaging the two defaults, and permits errors in the decoding premise.


<a id="writers-proofindexedtables--what-the-known-hard-construction-supplies"></a>

#### What the known hard construction supplies

In the notation of Hirahara's Theorem 1.2, the partial table has $n$ address bits, its YES circuit has size $s/\log s$ up to the theorem's conventions, and its NO program budget is $s n^\epsilon$ at advantage $n^{-\epsilon}$. Thus it would suffice to produce an explicitly evaluable $`O(n)`$-proof-bit relation that certifies more than $2n^{-\epsilon}$ of the sample mass on NO, whose totalization has the small YES compiler above. For example $d=o(s n^\epsilon/\log s)$ suffices at the stated exponential-in-$`n`$ scale, since the circuit code then has length $o(s n^\epsilon)$. An original randomized partial-instance writer would still give a randomized reduction. A deterministic hard source with the same program soundness and certificate properties would give a deterministic one-query reduction.

Hirahara constructs the care support by enumerating masked share records. A YES circuit knows the random functions for a low-weight authorized set, sufficient to recover the secret from an honestly generated record. The proof does not give a small verifier for whether arbitrary purported masked shares lie in that support, even with an additional public proof address. Enumerating the sampler's random coins tests membership, but the sampler also has the independently sampled masks for *all* parties. Their circuit storage has to be charged. The companion **MaskedShareCertificates.md** proves that satisfying the honest-certificate conditions at this cutoff on Hirahara's hard source would itself give $\mathrm{NP}=\mathrm{RP}$, using its affine checks and the bounded-overlap mask design. [Hirahara, Lemma 8.3, completeness, and Theorem 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/)


<a id="writers-proofindexedtables--decoding-a-small-table-can-reveal-a-vertex-cover"></a>

#### Decoding a small table can reveal a vertex cover

Consider the two-share graph family. Each vertex has an independent fair $`L`$-bit word $`K_v`$. On each edge $e=uv$ and position $r$, the prescribed zero is at $`c=(K_u(r),K_v(r))`$ and the prescribed one at $c\oplus11$. The other two square entries are holes. The earlier vertex-cover construction proves that, for any fixed total completion $F$, its four-bit square either forbids all key pairs or forces at least one endpoint bit. Specifically the admissible pairs are $`\{c:F(c)=0,\,F(c\oplus11)=1\}`$, with at most one point on each of two opposite diagonals. Two admitted points agree in one coordinate. In a consistent collection let $`W_r(F)`$ collect all forced vertices. Each $`W_r`$ is a vertex cover and the key probability is exactly $`2^{-\sum_r |W_r|}`$.

Let $E$ be any public decoder that takes the graph, an explicit total table $T$ of new dimensions, and a key-dependent $`b_0`$-bit string. Let it output at most $p$ candidate completions. Its circuit complexity and the minimum gate counts of its outputs can be arbitrarily large. If at most $A$ different new tables meet the claimed ordinary gate cutoff, then

```math
\Pr[\exists\text{ small }T,\text{ side string and candidate }F:
 F\text{ is compatible},\ \min_r |W_r(F)|\gt h_0]
 \ \le\ A\,2^{b_0}p\,2^{-h_0L}.
```

For each fixed graph, enumerate the $`A\,2^{b_0}p`$ possible decoded tables conceptually and apply the preceding exact fiber bound to each. The same statement holds with independent decoder coins by conditioning on them. This extends the completion bound to arbitrary decoders of low-description data. In particular one may OR exponentially many circuit slices in the mathematical argument, or scan all explicitly printed proof rows in an algorithm.

At the earlier cutoff, $`\log_2 A\le1.10aL`$ for sufficiently large graph scale, when the new table still has $O(\log(hL))$ primaries, $a$ is the YES cover bound and $h$ bounds the graph size. Take $`h_0=6a/5`$. If a polynomial writer and decoder produce *some* compatible candidate from a small table with noticeable probability on YES, with $`b_0+\log_2p=o(aL)`$, the bound implies an efficiently extractible cover of size at most $\lfloor6a/5\rfloor$ with noticeable probability. Check every extracted set as a cover. On NO every cover exceeds $5a/4$, so the algorithm rejects. Repetition yields $\mathrm{NP}=\mathrm{RP}$ using the original NP-hard vertex-cover gap. This also applies to an existentially decoded table whenever its projection is a full completion. For partial-mass certificates alone the graph-rank calculation in the companion note measures the information cost directly. [Dinur and Safra, hardness of approximating Minimum Vertex Cover](https://annals.math.princeton.edu/2005/162-1/p08)

There is a version for auxiliary information measured by mutual information instead of bit length. For a fixed graph let $Z$ be the auxiliary string and $I=I(K;Z)$ in bits. In the reference experiment make $Z$ independent with its original marginal. The bad event above, now using only the sampled $Z$, has reference probability at most $`2^{-D_0}`$, where $`D_0=h_0L-\log_2(Ap)\gt 0`$. Under the true joint experiment its probability $u$ satisfies $`uD_0\le I+h_2(u)\le I+1`$, by applying data processing for relative entropy to the indicator. The decoding list can still use arbitrary computation. Efficient extraction follows whenever the writer's YES success probability dominates this upper bound. Large independently sampled public coins carry zero mutual information.

The certificate transformation gives positive soundness for one ordinary total table. Establishing cheap, sufficiently informative certificates for an NP-hard scalar source is the remaining step. The graph-family bound identifies a case in which allowing more computation in a public decoder does not supply it.

<a id="writers-graphcarerank"></a>

### 3.6  The ordinary gate cost of certifying a fraction of a masked graph domain

Let $G=(V,E)$ be a finite simple graph, $v=|V|$, $m=|E|\ge1$. Each vertex gets $L=2^\ell$ independent fair bits $`K_u(r)`$. At edge $e=uv$ and position $r$, the two valid addresses $`c=(c_0,c_1)\in\{0,1\}^2`$ are characterized by

```math
c_0\oplus c_1=K_u(r)\oplus K_v(r).
```

Choose $(e,r)$ uniformly among the $mL$ genuine edge-position pairs and choose either valid $c$ uniformly. A verifier is any ordinary binary-gate circuit $V(e,r,c,w)$, with any number of existential witness inputs $w$. Its accepted addresses are those admitting at least one witness. We minimize its size subject to accepting only valid addresses and accepting at least a fixed $`\delta\in(0,1]`$ of the displayed distribution. An ordinary circuit with no witnesses is also allowed. Unused edge addresses may be set to zero.

For $F\subseteq E$ let $`\rho(F)=v-\#\mathrm{components}(V,F)`$, counting isolated vertices. For $t=\lceil\delta mL\rceil$ set

```math
J=\min_{\sum_r|F_r|\ge t}\ \sum_{r=0}^{L-1}\rho(F_r),
\qquad F_r\subseteq E .
```

**Theorem.** Put $h=\max(2,v+m)$ and $`\ell=\lceil A\log_2(h+2)\rceil`$ for a sufficiently large fixed constant $A$. As $h$ grows, with probability tending to one the minimum verifier size is $`(1+o(1))J/\log_2 J`$. This holds uniformly in the graph for fixed $\delta$. The upper bound holds for every assignment of vertex words using a deterministic circuit with no witness inputs. The lower bound permits the accepted subset of rows, the circuit and all witnesses to depend on the words.

In particular, certifying the full domain for a graph with $c$ components costs $`(1+o(1))(v-c)L/\log_2((v-c)L)`$ with high probability. For a star with $m$ leaves, $J=\lceil\delta mL\rceil$ even for partial coverage. The minimum vertex cover of that graph has only one vertex. A YES circuit for the secret bit on valid star rows needs only the center word, which costs $O(L/\log L)$ gates. Thus certifying a constant fraction of this full domain can cost an unbounded factor more than computing its partial labels, even with unlimited existential witness bits. This is a statement about this class of verifiers. A reduction is free to handle stars separately or use a different totalization.


<a id="writers-graphcarerank--exact-count-of-keys-compatible-with-a-projected-verifier"></a>

#### Exact count of keys compatible with a projected verifier

Fix any verifier independently of the keys and project out its witnesses. In layer $r$ let $`F_r`$ consist of the edges with at least one accepted $c$. Accepting addresses of both parities at one edge is inconsistent with soundness. Otherwise the accepted positions give one equation $`K_u(r)\oplus K_v(r)=d_e`$ per touched edge. They are consistent exactly when their parity sum around every cycle vanishes. In the consistent case assign one free bit per component and propagate along a spanning forest. There are exactly $`2^{v-\rho(F_r)}`$ vertex colorings in that layer. Consequently

```math
\Pr[V\text{ accepts only valid }c]=
\begin{cases}
2^{-\sum_r\rho(F_r)},&\text{if every layer is consistent},\cr
0,&\text{otherwise}.
\end{cases}
```

Sound $`\delta`$-coverage requires at least $t$ touched pairs, since each touched pair accounts for at most $1/(mL)$ of the sample mass. Let $`q=\lceil\log_2m\rceil+\ell+2`$ be the number of displayed inputs. A live circuit of $s$ binary gates uses at most $s+1$ distinct existential variables. Rename those variables in first-appearance order without changing their projected acceptance set. The depth-first encoding then bounds the number of distinct projected verifiers of cost at most $s$ by

```math
2(s+1)\,64^s(q+2s+3)^{s+1}.
```

This also covers zero-gate outputs. A union bound multiplies this quantity by $2^{-J}$. We have $J\ge t/m\ge\delta L$, $J\le vL$, and $q=O(\log J)$. At $`s\le(1-\eta)J/\log_2 J`$, for any fixed $`\eta\gt 0`$, the failure probability is at most $2^{-(\eta-o(1))J}$. This proves the probabilistic lower bound for every possible number of witnesses.


<a id="writers-graphcarerank--the-upper-bound-and-a-computable-profile"></a>

#### The upper bound and a computable profile

Let $\phi$ be the lower convex boundary of all points $(|F|,\rho(F))$, $F\subseteq E$, on $`[0,m]`$. It is nondecreasing because the minimum rank at a given cardinality is nondecreasing. Any feasible integer selection has $J\ge L\phi(t/L)$. Some two subgraphs $`F_0,F_1`$ and a fractional mixture attain $(t/L,\phi(t/L))$, allowing one subgraph at a vertex of the hull. Use the higher-cardinality subgraph on the ceiling of its proposed number of layers and the other on the rest, grouping layers contiguously. Its total touched pairs are at least $t$ and its rank sum $R$ obeys

```math
L\phi(t/L)\ \le J\ \le R\ \le L\phi(t/L)+v .
```

For every selected layer and component of its assigned subgraph, choose a root. Store the bit $`K_x(r)\oplus K_{\rm root}(r)`$ for each nonroot vertex $x$ in the component. This uses exactly $R$ bits. On a selected edge take the XOR of the two endpoint lookups, using zero for a root, and compare with $`c_0\oplus c_1`$. On an unselected edge return zero. Every selected edge thus contributes both honest addresses.

The metadata comprise two fixed edge lists, their root flags, nonroot vertex indices, ranks and one layer boundary. Computing both lookup addresses costs $\mathrm{poly}(h+\ell)$ gates with a fixed exponent. For example, use a truth-table decoder on $O(\log m)$ edge bits to obtain two indices, combine the layer offset and the rank using ordinary binary multiplication and addition, and check membership. Arbitrarily chosen edges or roots are permitted for this nonuniform circuit bound.

Both simultaneous reads of an arbitrary $`R`$-bit memory cost $`(1+o(1))R/\log_2R`$ gates in total. For a power-of-two memory this is the two-copy case of Uhlig's theorem. For arbitrary $R$, split its contiguous address interval into the aligned dyadic blocks of its binary expansion. For blocks of length at least $R/(\log R)^3$ their binary logarithms equal $\log R-O(\log\log R)$, and Uhlig's estimate is uniform over these sizes. The remaining blocks total less than $2R/(\log R)^3$ cells and can be implemented by ordinary multiplexer trees for each read. Select both outputs by block-prefix tests using $\mathrm{poly}(\log R)$ extra gates. Since $J\ge\delta L$, choosing $A$ large makes the routing expense and the $`v`$-bit rounding error $o(J/\log J)$. This proves the upper bound. [Hirahara, Lemma 8.2, stating Uhlig's direct-product synthesis theorem](https://eccc.weizmann.ac.il/report/2022/119/download/)

The averaged profile $\phi$ is polynomial-time computable from $G$. Each segment slope belongs to the polynomial-size list $i/j$ with $`0\le i\le v,\ 1\le j\le m`$. For each slope $\lambda$ compute $`b_\lambda=\min_F(\rho(F)-\lambda|F|)`$ by submodular minimization, since graphic rank is submodular and cardinality is modular. Then $`\phi(x)=\max_\lambda(\lambda x+b_\lambda)`$. Rational multiplication clears the denominator before each call. For comparison, when $L=1$ deciding whether $\binom{k}{2}$ edges can have rank at most $k-1$ recognizes a $`k`$-clique. A graph component of rank $r$ has at most $\binom{r+1}{2}$ edges. Attaining $\binom k2$ at total rank $k-1$ forces a single nontrivial component and all its possible edges. This exact one-layer optimization is NP-hard. The theorem determines the leading cost after many independent key layers, for which the fractional profile suffices. [Schrijver, *A combinatorial algorithm minimizing submodular functions in strongly polynomial time*](https://homepages.cwi.nl/~lex/files/minsubm6.pdf)

More explicitly, define $`a_f=\max_{\varnothing\ne F\subseteq E}|F|/\rho(F)`$. Then $`J\ge t/a_f`$. If $F$ realizes this maximum, the line $`x/a_f`$ is the fractional profile from zero through $x=|F|$, by mixing $F$ with empty layers. For a forest $`a_f=1`$ and $J=t$ at all integer thresholds.


<a id="writers-graphcarerank--replay"></a>

#### Replay

Run **python check_certified_rows.py** beside this note. It compares exact key counts to the graphic-rank formula, exact finite-layer rank optima to their two-subgraph rounding bounds, clique recognition to the rank criterion, and proof-tag predictions to the partial labels. The checker uses elementary enumeration and exact rational arithmetic.

<a id="writers-maskedsharecertificates"></a>

### 3.7  Why honest-row certificates lose the secret-sharing hardness gap

Hirahara's strong program soundness allows a short circuit for one total table to be decoded by an arbitrarily slow program. A natural proposal prints a proof address that certifies some of the honest masked share records. On this particular source, affine checks of the shared data give a converse. A small description for any publicly readable certified subset also reveals a low-weight assignment satisfying all formulas on which the subset has appreciable mass. This argument works with Hirahara's linear reconstruction guarantee and pairwise NW design. It does not require a publicly fixed zero padding bit or a linear share *generator*. [Hirahara, Lemmas 4.5, 8.1, 8.3 and Theorem 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/)


<a id="writers-maskedsharecertificates--the-consequence-for-one-ordinary-table"></a>

#### The consequence for one ordinary table

Use the paper's hard CMMSA promise. A YES instance has an assignment of weight at most $`\theta_Y`$ satisfying all formulas. On NO every assignment of weight at most $`\theta_N`$ satisfies at most an $`\epsilon_0`$ fraction. Sample weights are the source distribution on formula indices (uniform on the explicitly listed formulas, with multiplicities). The hard parameters have $`\theta_Y/\theta_N=o(1)`$. Write $\lambda$ for Hirahara's polynomial key-length multiplier and $`\epsilon_a=\epsilon_0/(2\Delta^2)`$ for the advantage used by the amplifier in Lemma 8.3.

Suppose a polynomial-time writer, given the source and the sampled independent vertex keys, prints a total table $T$. From $T$ and public formula/design metadata, a fixed algorithm can test membership in a selected set $\mathcal A$ of displayed records in polynomial time. For example it may enumerate all explicit proof/tag positions. It gets no additional secret keys. Suppose the following events have probability at least $2/3$ on the corresponding inputs.

* On YES, $\mathcal A$ consists only of honest records, and $T$ has a description of at most $`(1-\eta)\theta_N\lambda`$ bits, where $`\eta\gt 0`$ is fixed and $`\theta_Y/\theta_N\lt \eta/2`$ at large sizes. A circuit fitting that binary description length is sufficient. The selected mass may be zero.
* On NO, $\mathcal A$ contains more than $`\epsilon_0+4\epsilon_a`$ of the honest sample distribution. The one-table transfer needing coverage above $`4\epsilon_0`$ satisfies this condition.

Then the promise has a randomized polynomial-time bounded-error decision procedure, giving $\mathrm{NP}=\mathrm{RP}$ for the NP-hard source. Thus the proof-indexed transfer cannot establish NP-hardness from these records through these promises without such a collapse. The statement allows arbitrary ways of computing the small YES table, including implementations unrelated to a displayed guard circuit. It concerns publicly decoded subsets of honest records. More general total representations may also accept ciphertexts outside the actual share support.


<a id="writers-maskedsharecertificates--what-affine-checks-expose"></a>

#### What affine checks expose

For formula $j$ let $`\Sigma_j\subseteq\mathbb F_2^{m\Delta}`$ be the union of the honest share vectors for either secret *before* masking, with their prescribed bit placement. Let $`P_j`$ be the space of vectors $a$ such that $a\cdot s$ is constant on $`\Sigma_j`$. Compute this space by taking the annihilator of the span of $`s-s_0`$, for any $`s_0\in\Sigma_j`$. Call a party exposed at $j$ if any of its bit positions has coefficient one in some $`a\in P_j`$. Denote the exposed set by $`E_j`$.

Let $W$ be the union, over all source formulas, of their mandatory parties. Monotonicity permits a polynomial-time test for a mandatory party $i$ by evaluating the formula with every party except $i$ set to one. On YES, every satisfying assignment contains $W$, so $`w(W)\le\theta_Y`$.

**Every $`E_j\cup W`$ satisfies formula $j$.** Let $u$ be a linear share reconstruction vector for the set of all parties. For every authorized set $S$, Lemma 4.5 supplies a linear reconstruction vector $`u_S`$ supported on $S$. The difference $`u+u_S`$ vanishes on every honest unlabelled share vector since both recover the secret. Consequently all reconstruction vectors agree at each unexposed coordinate. If $u$ is nonzero at such a coordinate, its party occurs in every authorized set and belongs to $W$. Thus $`E_j\cup W`$ contains every party used by $u$. Its shares determine the secret, and perfect privacy forbids this for an unauthorized set. The conclusion also handles pure AND access policies, where some parties can be mandatory and there can be no nontrivial parity checks.


<a id="writers-maskedsharecertificates--predicting-an-exposed-key-using-one-program"></a>

#### Predicting an exposed key using one program

Fix a uniformly drawn key array for which all subsets of raw keys have simultaneous high conditional Kolmogorov complexity, as in the counting step in Hirahara's proof. For each party $i$ its independent raw word has length $`w_i\lambda`$ and its amplified mask is $`\hat f_i`$. A record at formula $j$ contains the seed $z$ and a ciphertext vector

```math
\xi_l=s_l\oplus\hat f_{i(l)}(z|S_l).
```

Each $`S_l`$ has length $\ell$ and the intersection of any two design sets has size at most $\rho$, with $`2^\rho=O(\sqrt{w_{\max}\lambda})`$. The sample seed is uniform. Let $`d_j`$ be the honest conditional probability that the record lies in $\mathcal A$. Suppose $\mathcal A$ contains only honest records, $`d_j\ge2\epsilon_a`$, and $`i\in E_j`$.

Choose a coordinate $p$ of $i$ and a parity check $a$ with $`a_p=1`$. Write $c=a\cdot s$, independent of the honest share vector. At least a $`d_j`$ fraction of seeds have an accepted ciphertext. Fix the seed bits outside $`S_p`$ to a slice preserving that fraction on its $\ell$ free bits. For $l\ne p$ with $`a_l=1`$, the function $`\hat f_{i(l)}(z|S_l)`$ on this slice has at most $\rho$ free inputs. Supply its complete truth table using at most $2^\rho$ bits. This works when two coordinates belong to the same party as well.

Given $`x=z|S_p`$, an unbounded program with the reader for $\mathcal A$ enumerates all ciphertext vectors for this fixed $z,j$. Whenever some vector is accepted, soundness of the selected subset gives

```math
\hat f_i(x)=a\cdot\xi\oplus c\oplus
\bigoplus_{\substack{l\ne p\\a_l=1}}\hat f_{i(l)}(z|S_l).
```

Every accepted vector gives the same bit. On uncovered $x$ use the better of two hardwired constant defaults. The resulting program agrees with $`\hat f_i`$ on at least $`1/2+d_j/2\ge1/2+\epsilon_a`$ of its full uniform input cube. Beyond a shared description of $T$ it needs at most $m\Delta 2^\rho$ table bits, the outside seed, $a,c,p,j$, the default and parsing metadata. These data cost $o(\lambda)$ under the paper's choice $`\lambda\ge(n\Delta w_{\max})^4`$.

The list-decoding proof of Lemma 8.1 supplies an oracle program for approximately recovering $`f_i`$ from such a predictor with at most $`(w_i\lambda)^{1/2}\mathrm{poly}(1/(\epsilon_a\delta_a))`$ additional bits, taking its $`\gamma=1/2,\ \delta_a=1/\log n`$ parameters. Correcting the residual error costs $`w_i\lambda H_2(\delta_a)+O(\log(w_i\lambda))`$. These are $`o(w_i\lambda)`$ in the parameters of Lemma 8.3. The description of $T$ is stored once and reused by all these oracle simulations. This shared accounting follows directly from the oracle predictor in the proof of Lemma 8.1, and avoids charging the table's circuit once per recovered party. [Hirahara, Lemma 8.1, equations (8)–(10), and Lemma 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)

For any family $`J_+`$ with every $`d_j\ge2\epsilon_a`$, put $`B=\bigcup_{j\in J_+}E_j`$. For each $i\in B$ choose one exposing heavy formula and concatenate its auxiliary reconstruction data. The preceding argument gives, conditionally on the fixed source and $B$,

```math
K(f_B\mid B,\mathrm{source})\ \le |\mathrm{desc}(T)|+o(\lambda w(B))+O(\log(\lambda n)).
```

With probability at least $1-2^{-n}$ over independently sampled raw words, *every* subset $`B\subseteq[n]`$ has $`K(f_B\mid B,\mathrm{source})\ge\lambda w(B)-2n-O(1)`$. This is a counting bound and union bound over $2^n$ subsets, including adaptively selected ones. The public fixed source/design and the interpreter are available on both sides. Hence $w(B)\lambda\le(1+o(1))|\mathrm{desc}(T)|+o(\lambda)$. Empty $B$ satisfies the same weight conclusion. The argument gives an information bound for the support guard on YES, entirely independently of circuit-evaluation time.


<a id="writers-maskedsharecertificates--the-decision-algorithm"></a>

#### The decision algorithm

Compute every $`E_j`$ and $W$. Lemma 8.3 enumerates the joint honest-record support in time $2^{O(|x|)}$, polynomial in the original instance size. At a fixed seed the ciphertexts are one common translation of $`\Sigma_j`$, which preserves its difference span. Thus Gaussian elimination on these enumerated records recovers $`E_j`$ without needing a reconstruction algorithm. The distinguishing algorithm may of course use the actual sampler and its sampled keys to estimate masses.

Estimate each $`d_j`$ conditionally to additive $`\epsilon_a`$, with simultaneous failure probability as small as desired, by independent samples. Mark $`J_+=\{j:\widehat d_j\ge3\epsilon_a\}`$. On an accurate run every marked formula has $`d_j\ge2\epsilon_a`$, and every unmarked one has $`d_j\lt 4\epsilon_a`$. If the marked formulas have source mass at most $`\epsilon_0`$, accept. Otherwise form $`B=\bigcup_{j\in J_+}E_j`$ and accept if the assignment $B\cup W$ has weight at most $`\theta_N`$ and satisfies more than an $`\epsilon_0`$ fraction of the formulas.

On a successful YES draw, either the first test accepts or the affine-check bound and the weight margin give $`w(B\cup W)\le\theta_N`$. It satisfies every marked formula. On a successful NO draw the first test cannot accept, because a marked mass of at most $`\epsilon_0`$ gives total coverage at most $`\epsilon_0+4\epsilon_a`$. The second test directly contradicts the NO promise. Constant bounded error suffices. A polynomial-time bounded-error SAT algorithm gives an RP SAT algorithm by amplification over the two branches at each variable restriction and final deterministic witness verification.

The scope of this obstruction matters for future constructions. Merely making honest proofs sparse, making existential search difficult, or trying a different authorized-set circuit on YES does not avoid it. A proposed total representation can instead change what an accepted witness asserts about an input record, and must then supply a new decoding argument on NO.

Run **python check_share_exposure.py** for finite checks of the algebra. It verifies the exposed-plus-mandatory property on 125 three-bit perfect-privacy specifications admitting linear reconstruction, including 12 with non-affine honest support, and checks 384 masked-coordinate recoveries on partially certified bounded-overlap slices.

<a id="writers-hybridassignmentextraction"></a>

### 3.8  Recovering a small assignment from the values of a total table

A short, publicly evaluable predictor for Hirahara's masked-share records reveals more than a decision bit. Given the sampled mask keys, a deterministic algorithm reads the predictor on explicit rows and returns a set of source variables. When the predictor is an exact completion, this set satisfies every source formula. Average prediction advantage at least the source soundness parameter already suffices to satisfy a larger fraction than any permitted small assignment on NO. The short circuit for the predictor need only exist. The algorithm takes its values as input.


<a id="writers-hybridassignmentextraction--setup-and-theorem"></a>

#### Setup and theorem

Use Hirahara's notation in Lemma 8.3. The source has a distribution on monotone formulas $`\varphi_j`$, uniform over the displayed list. Each formula has $`m_j\le\Delta`$ participating variables, called parties. A uniformly random secret $b$ is shared among them. Each share has $\Delta$ bit positions, giving $`D_j=m_j\Delta\le\Delta^2`$ positions in all. Write $i(j,p)$ for the party owning position $p$. Its random raw key has $`w_i\lambda`$ bits and its amplified key is the Boolean function $`\hat f_i`$. A uniform seed $`z\in\{0,1\}^d`$ produces the pad $`Y_j(z)_p=\hat f_{i(j,p)}(z|S_p)`$. On a share word $s$ the displayed input is $`(j,z,s\oplus Y_j(z))`$. Distinct $`\ell`$-bit sets $`S_p`$ intersect in at most $\rho$ coordinates. Put $`\epsilon_a=\epsilon_0/(2\Delta^2)`$, where $`\epsilon_0`$ is the NO soundness parameter. Theorem 8.5 uses $\Delta=\sqrt{\log n}$. [Hirahara, Lemmas 4.5, 8.1 and 8.3, Theorem 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/)

Fix deterministic readers $`M_h(j,z,\xi)`$ obtained by a fixed algorithm from one explicit table $T$, the public source metadata and a member $h$ of an explicitly enumerable polynomial-size list. A single reader is sufficient. The public source consists of the CMMSA instance and construction parameters fixed before sampling the keys. Any key-dependent data used by the evaluator must be included in $T$ or selected by $h$. The extraction algorithm itself has the keys. Let $L$ be the length of any description of $T$ conditional on the public source. In particular an ordinary circuit for $T$ gives such a description by encoding its wires, binary gates and output.

**Theorem.** Outside a set of key arrays of probability at most $2^{-n}$, simultaneously for every $T$, the algorithm below computes one set $B$ with

```math
(1-o(1))\lambda w(B)\le L+o(\lambda).
```

Let $`p_{j,h}`$ be reader $`h`$'s success probability given formula $j$, over the true uniform secret, honest shares and uniform seed, with all keys fixed. For every $h,j$ for which $`\varphi_j(B)=0`$,

```math
p_{j,h}\le \tfrac12+u_j\epsilon_a\le \tfrac12+\tfrac12\epsilon_0,
```

where $`u_j`$ counts positions belonging to parties outside $B$. In particular, if a reader's average success is $1/2+\gamma$ and $`0\lt \epsilon_0\lt 1`$, then the fraction of formulas $B$ satisfies is at least $`(2\gamma-\epsilon_0)/(1-\epsilon_0)`$. At $`\gamma=\epsilon_0`$ this already exceeds $`\epsilon_0`$. A reader correct on every honest input gives $`\varphi_j(B)=1`$ for every $j$. The loss per formula depends only on the positions of that formula.


<a id="writers-hybridassignmentextraction--the-algorithm"></a>

#### The algorithm

For each $j,h$, form the explicit array indexed by every unmasked share word, including words outside the honest support,

```math
g_{j,h}(s)=2^{-d}\sum_z M_h(j,z,s\oplus Y_j(z)).
```

Start with $B=\varnothing$. Insert $i(j,p)$ into $B$ if some $j,h,s,p$ satisfies

```math
|g_{j,h}(s)-g_{j,h}(s\oplus e_p)|\gt 2\epsilon_a. \tag{1}
```

Compute each array by averaging integer counts. The algorithm makes at most $`\sum_{j,h}2^{d+D_j}`$ reader calls and at most $`\sum_{j,h}D_j2^{D_j}`$ edge comparisons. Pad evaluation is polynomial from the sampled raw keys. Here $d=O(\log n)$, $`D_j=O(\log n)`$ and the source and list are polynomial, so this is a deterministic polynomial-time computation. A rational threshold can be used throughout. More generally flag at twice any computable $`a\ge\epsilon_a`$, replacing $`\epsilon_a`$ by $a$ in the loss bound. A dyadic approximation with inverse-polynomial error smaller than $`\epsilon_0^2/(10\Delta^2)`$ preserves the strict separation at $`\gamma=\epsilon_0`$.


<a id="writers-hybridassignmentextraction--why-the-returned-variables-suffice"></a>

#### Why the returned variables suffice

Hold the positions owned by $B$ fixed and randomize the other $`u_j`$ positions by independent fair bits. Let $`\bar g(s_B)`$ be the resulting face average of $`g_{j,h}`$. Changing one of these positions changes $`g_{j,h}`$ by at most $`2\epsilon_a`$ by (1). A uniform completion differs from any fixed completion in $`u_j/2`$ positions on average. The triangle inequality gives the simultaneous, pointwise bound $`|g_{j,h}(s)-\bar g(s_B)|\le u_j\epsilon_a`$.

If $B$ is unauthorized for $j$, perfect privacy makes the restricted honest shares $`s_B`$ independent of the uniform secret. A prediction whose probability of output one is $`\bar g(s_B)`$ thus succeeds with probability exactly $1/2$. The displayed bound compares its success with $`p_{j,h}`$ for either secret. On authorized formulas the upper bound is one. Writing $`t=\Pr_j[\varphi_j(B)=1]`$ gives $`1/2+\gamma\le t+(1-t)(1/2+\epsilon_0/2)`$, as claimed. This part uses only perfect privacy.


<a id="writers-hybridassignmentextraction--why-the-returned-variables-have-small-weight"></a>

#### Why the returned variables have small weight

Orient a witnessing edge in (1) so its difference is positive. Fix its $j,h,s,p$ and abbreviate $i=i(j,p)$. If the other genuine pad bits $`Y_j(z)_{-p}`$ are known, compare the reader outputs obtained by guessing zero and one for $`Y_j(z)_p`$, using offset $s$ in both guesses. When the outputs differ, predict the bit making the reader output one. Break ties by a fair bit. The prediction succeeds with probability

```math
\tfrac12+\tfrac12\bigl(g_{j,h}(s)-g_{j,h}(s\oplus e_p)\bigr)\gt \tfrac12+\epsilon_a.
```

This identity holds because the true guess gives the first response and the false guess gives its neighbor. Fix a tie bit and the seed outside $`S_p`$ preserving this average. On the resulting slice the unknown target bit is exactly $`\hat f_i(x)`$ at uniform $`x=z|S_p`$. Every other pad bit can be supplied by a lookup table of at most $2^\rho$ bits since only the intersection with $`S_p`$ varies. Hence a program with oracle access to $T$ predicts $`\hat f_i`$ with the required advantage, using $`O(D_j2^\rho+d+D_j+\log(n|\{h\}|))=o(\lambda)`$ advice bits. Repeated occurrences of party $i$ at distinct positions cause no change to this intersection bound.

By Hirahara's Lemma 8.1, an oracle for this predictor gives an approximation to the raw $`f_i`$. The list-index advice costs $`(w_i\lambda)^{1/2}\mathrm{poly}(1/(\epsilon_a\delta))`$ bits for $\delta=1/\log n$. Correcting the remaining Hamming errors costs $`O(H_2(\delta)w_i\lambda+\log(w_i\lambda))`$. The total is $`o(w_i\lambda)`$ uniformly in the parameters of Lemma 8.3. Supply one witnessing edge and its correction data per party and the description of $T$ once. Self-delimiting the polynomially bounded component lengths costs $O(\log(n\lambda))$ per party. As we may use a shortest description of the polynomial-length $T$, delimiting it has the same logarithmic cost. Conditional on $B$ and the public source this gives $`K(f_B\mid B,\mathrm{source})\le L+o(\lambda w(B))+O(\log(n\lambda))`$. Independently uniform raw words satisfy $`K(f_B\mid B,\mathrm{source})\ge\lambda w(B)-2n-O(1)`$ for all $B$ simultaneously except with probability $2^{-n}$, by the counting bound and a union bound over subsets. Since $n=o(\lambda)$, the weight inequality follows. [Hirahara, equations (8)–(12) and Lemma 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)


<a id="writers-hybridassignmentextraction--the-minimum-description-and-a-canonical-completion"></a>

#### The minimum description and a canonical completion

This also gives a positive correspondence on every source family. Let $\tau(t)$ denote the least assignment weight satisfying at least a $t$ fraction of the formulas. Let $`K_*(\gamma)`$ be the smallest conditional description length of a total record predictor with honest-data accuracy at least $1/2+\gamma$. On the same simultaneous key event, for $0\le\gamma\le1/2$,

```math
(1-o(1))\lambda\,\tau\!\left(\max\left\{0,\frac{2\gamma-\epsilon_0}{1-\epsilon_0}\right\}\right)-o(\lambda)
\ \le K_*(\gamma)\le\lambda\tau(2\gamma)+O(\tau(2\gamma)\log n+\log\lambda).
```

The left inequality applies the theorem with the predictor itself as the table. For the right inequality, store an assignment $A$ of weight $\tau(2\gamma)$ as a list of indices and store the raw keys it uses. The table's program checks which formulas $A$ satisfies. On those it unmasks the owned shares and uses the public reconstruction algorithm. On the rest it returns zero. The latter formulas have a uniform independent secret before any share is seen, so the fixed guess succeeds half the time. Thus overall advantage is at least $`\Pr_j[\varphi_j(A)=1]/2`$. At $\gamma=1/2$ both bounds concern $\tau(1)$, giving $`K_*(1/2)=(1+o(1))\lambda\tau(1)`$ when $\tau(1)\ge1$. These are binary description lengths and do not identify the leading gate-count constant.

Given any explicit exact completion and the raw keys, compute $B$ and use this same decoder on $B$ to print a canonical exact completion in polynomial time. Its conditional description length is at most $(1+o(1))K(T\mid\mathrm{source})+o(\lambda)$. The input completion can assign the undefined rows arbitrarily. In this construction the choice of a sufficiently short initial completion remains the task requiring an unknown witness.


<a id="writers-hybridassignmentextraction--consequence-for-ordinary-scalar-mcsp"></a>

#### Consequence for ordinary scalar MCSP

Suppose a polynomial-time writer, on every YES source instance, has probability at least $2/3$ over its coins and Hirahara's independent raw keys of simultaneously printing $T$ with $`L\le(1-\eta)\theta_N\lambda`$ for some fixed $`\eta\gt 0`$, and allowing at least one public reader in the list to predict honest labels with average advantage at least $`\epsilon_0`$. Here every assignment of weight at most $`\theta_N`$ satisfies at most an $`\epsilon_0`$ fraction on NO. Run the extraction and **accept only when the returned $B$ has weight at most $`\theta_N`$ and satisfies more than an $`\epsilon_0`$ fraction**. These conditions are checked directly on the original formulas. The verifier rejects every NO instance regardless of the writer's behavior. On YES the displayed promises and the simultaneous key counting event give acceptance probability at least $2/3-2^{-n}$ for sufficiently large $n$. Thus such a writer would put the NP-hard source in RP, implying $\mathrm{NP}=\mathrm{RP}$. The description bound is in bits. For a gate cutoff $s$, use an encoding bound for the particular circuit basis and input arity. The authentic YES threshold $`O(\theta_Y\lambda/\log\lambda)`$ gives $`O(\theta_Y\lambda)`$ description bits, which fits this margin because $`\theta_Y/\theta_N=o(1)`$.

Hirahara's Lemma 6.6 defines a set by oracle Kolmogorov complexity and controls every advice string of a distinguisher. The proof uses hybrid prediction, bounded design intersections and amplifier list-decoding. The construction here reuses those information bounds. The observable quantities in (1) replace the uncomputable set for the actual finite local interfaces, giving an efficient deterministic assignment from keys and reader values. On any instance it returns a separating promise witness when its weight and score pass the two checks. Recovering an original SAT witness from one MCSP circuit is a different assertion. The theorem also requires a public map from the **values** of the printed table to predictions. A scalar reduction that permits predictions only through the unknown syntax of a small circuit lies outside its hypotheses. [Hirahara, Lemma 6.6 and proof of Lemma 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)


<a id="writers-hybridassignmentextraction--relation-to-unlabeled-guard-certificates"></a>

#### Relation to unlabeled guard certificates

The same algorithm and weight estimate also apply to a reader indicating membership in a certified subset of honest rows. On a successful honest YES draw, $`g_j(s)=0`$ for any $s$ outside the union of the honest share supports. If an affine check contains coordinate $p$, flipping that bit in **any** honest $s$ takes the word outside the support. Thus if any honest $s$ has $`g_j(s)\gt 2\epsilon_a`$, condition (1) flags every party exposed by an affine check at $j$. Those parties together with the mandatory parties satisfy $j$, by the reconstruction argument in `MaskedShareCertificates.md`. Mark such formulas using the maximum over the enumerable honest support. If marked mass is at most $`\epsilon_0`$, total honest guard coverage is at most $`\epsilon_0+(1-\epsilon_0)2\epsilon_a`$. Consequently the guard argument there also goes through with a NO coverage lower bound strictly above this value and arbitrary YES coverage. This use of an unlabeled reader needs the affine-reconstruction and mandatory-party argument. The label-prediction theorem above uses only perfect privacy and a YES advantage.

`python check_hybrid_assignment.py` checks the finite cube estimates, the exact predictor identity with bounded-overlap lookup tables, the authorization bound and the unlabeled-guard implication. These checks exercise finite examples. The asymptotic raw-key weight bound uses Hirahara's amplifier and the counting proof above.

<a id="writers-sharppartialoptimum"></a>

### 3.9  The minimum full-basis gate count over all completions of a masked-share table

There is a leading-constant gate characterization for the *partial* instance itself. Let $`w_*`$ be the least weight of an assignment satisfying every source formula, and let each unit of weight contribute $\lambda$ independent raw key bits. In the logarithmic-address regime of Hirahara's Lemma 8.3 and Theorem 8.5, set $`M=\lambda w_*`$. For $`w_*\ge1`$, with probability tending to one over the keys,
```math
\min_{F\text{ agrees with all specified rows}} C_{B_2}(F)
       =(1+o(1))\,\frac{M}{\log_2 M}.
```
The minimum ranges over ordinary scalar circuits, including arbitrary sharing between every party, formula and query to a raw key. The table fed to partial MCSP admits many possible completions. A writer for ordinary MCSP must choose the entries of one of them. Given the sampled keys and the *values* of any exact completion with gate cost within a fixed factor $a$ of the minimum, the deterministic algorithm above recovers a satisfying assignment of weight at most $`(a+o(1))w_*`$. Writing down one such near-minimum completion from the source and the keys alone would therefore solve the corresponding gap promise with one-sided randomized error. [Assignment recovery](#writers-hybridassignmentextraction) · [Hirahara, Lemmas 8.1–8.3 and Theorem 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/)

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 7 · [Page 3 →](page-3.md)

<!-- navigation:end -->
