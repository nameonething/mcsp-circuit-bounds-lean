<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 3](page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 4 of 7 · [Page 5 →](page-5.md)

# Part 3. Partial tables, total writers and unrestricted sharing

<!-- navigation:end -->

<a id="writers-commonheaderencodings--header-information-and-affine-total-writers"></a>

#### Header information and affine total writers



**Proposition 5.** 
Let $`q_y=\mathbb P[G,T=y]`$. Under the common-header hypotheses, even without bounds on the row algorithms,
```math
\sum_y q_y^{1/k}\le 2^b.
```
For each $0\lt \delta\lt p$, there is a family of at most $2^{kb/(k-1)}\delta^{-1/(k-1)}$ tables whose total probability on $G$ is at least $p-\delta$.



**Proof.** 
Write $`q_{h,y}=\mathbb P[G,H=h,T=y]`$. By the fixed-header product bound and H\"older's inequality,
```math
\sum_y q_{h,y}^{1/k}\le
\prod_{i=1}^k\Big(\sum_yP_{i,h}(y)\Big)^{1/k}=1.
```
Use $`(\sum_h q_{h,y})^{1/k}\le\sum_h q_{h,y}^{1/k}`$ and sum over $y$. Put $\tau=(\delta/2^b)^{k/(k-1)}$. The mass of all $`q_y\lt \tau`$ is at most $\tau^{1-1/k}2^b=\delta$, while there are at most $2^b/\tau^{1/k}$ values $`q_y\ge\tau`$. This yields the count.
 ∎


The entropy bound can be attained at $p=1$. Let the $`K_i`$ be independent $`d`$-bit strings, let $`H=(K_1\oplus K_2,\ldots,K_1\oplus K_k)`$, and let $T$ be the vector $`(H,K_1)`$ padded with zeros to a power of two. Any layer determines $`K_1`$ from its key and $H$. The table is uniform on $2^{kd}$ values and $b=(k-1)d$.


**Corollary 6.** 
If the uniform seed of the writer maps affinely onto its set of total output tables, let $D$ be the rank of this affine image. If $p=1$, then $D\le kb/(k-1)$. More generally $`D\le (kb+k\log_2(1/p))/(k-1)`$ for $0\lt p\le1$.



**Proof.** 
Each $`q_y`$ is at most $2^{-D}$. Therefore $`\sum_y q_y^{1/k}\ge 2^{D(1-1/k)}\sum_y q_y=p\,2^{D(1-1/k)}`$. Apply Proposition 5.
 ∎



**Proposition 7.** 
If a public local candidate $`F:\mathbb F_2^M\to\mathbb F_2^L`$ is affine as a function of its raw key, membership in its image and the exact frequency of any supplied slice $y$ can be found in deterministic polynomial time. Every attained value has an explicitly constructible ordinary row circuit with at most $a+tr\ell$ gates, where $r$ is the rank of the image.



**Proof.** 
Evaluate the candidate on the zero key and each unit key. Gaussian elimination on the unit-key differences obtains a basis consisting of $r$ pivot columns and tests whether $y-F(0)$ is in their span. Each attained $y$ has probability $2^{-r}$ by uniformity on the affine image. Express $y-F(0)$ in the pivot basis. The corresponding raw key has at most $r$ ones. Simulate a query by an OR of at most $r$ equality tests on its address, costing at most $r\ell$ gates. This gives the circuit.
 ∎



**Corollary 8.** 
Under the YES and NO hypotheses of Theorem 4, suppose every local candidate is affine in its raw key, $b=O(\log n)$, and the writer's full table $T$ is affine in all of its independent fair seed bits. Its header can be arbitrary. Suppose a specified, computable bound $`D_0=O(\log n)`$ bounds the full table's image rank on every YES instance. The one-cutoff gate requirement can now be replaced by
```math
h_x\ge J\big(a+t\ell\lfloor\log_2(1/\alpha)\rfloor\big)+3(J-1)
\quad\hbox{on YES}.
```
Then the source promise is decidable in deterministic polynomial time. For a deterministic NP-hard promise reduction the consequence is $\mathrm P=\mathrm{NP}$.



**Proof.** 
Find the rank and a basis of the writer's full-table image by zero and unit seed evaluations. Reject if its rank exceeds $`D_0`$. Otherwise enumerate all tables in the image and all $2^b$ headers. For each table and each trial header, search all candidate lists with Proposition 7. A frequent slice has an attained table in a candidate of rank at most $`\lfloor\log_2(1/\alpha)\rfloor`$. Require circuits for all slices and verify their combined size against the cutoff. Mark a table if some header succeeds. On YES the proof of Theorem 4 shows that the actual sample table and header have frequent candidates everywhere with probability at least $2/3-1/24$. The table's marginal law is uniform on its affine image, so at least this fraction of distinct tables are marked. On NO every marked table has an actual circuit at the cutoff, giving a fraction at most $1/3$. A majority test decides the promise. The argument allows many headers to be inconsistent with a given sampled table because every mark still has a verified circuit. If a fixed global YES witness yields one whole-table reconstructor in each layer, Corollary 6 supplies the required YES rank bound.
 ∎



**An exact test for a linear observation model.**

For a fixed row, let all raw keys form a vector $K$ over $`\mathbb F_2`$. Suppose the common header is $A K$ and layer $i$ observes $`P_iK`$. A Boolean row predicate $f(K)$ is computable from the observation $`(AK,P_iK)`$ for every $i$ precisely if it is constant on every coset of $`\sum_i(\ker A\cap\ker P_i)`$. Indeed invariance under each observation kernel is equivalent to factoring through that observation. Invariance under all the kernels is equivalent to invariance under their sum. The common linear parity observables form $`\bigcap_i(\mathrm{row}A+\mathrm{row}P_i)`$ by annihilator duality. Every common Boolean predicate is an arbitrary function of a basis of these common parities. With independent coordinate blocks and $b=0$, the sum of the kernels is the entire key space and every common predicate is constant.


**Theorem 9.** 
Let a deterministic polynomial-time writer map an instance $x$ of size $n$ and a seed $`K\in\mathbb F_2^M`$ to a full $`2^q`$-row table $`T_x(K)`$. Suppose $M,2^q$ are polynomial in $n$, the table as a function of $K$ is affine over $`\mathbb F_2`$, and its image rank $D$ is $O(\log n)$ on *all* instances. Let $s=s(x)$ be computable in polynomial time. Put $h=s$ if $D=0$ and
```math
h=(D+1)s+D^2+2D
```
if $D\ge1$. Suppose on YES the image contains an affine basis of $D+1$ tables each of circuit size at most $s$. It suffices that such small tables have probability greater than $1/2$ under the uniform seed. Suppose on NO the image contains even one table of circuit size greater than $h$. Then the source language has a deterministic polynomial-time many-one reduction to ordinary total single-output MCSP in the stated basis.



**Proof.** 
Evaluate the writer at the zero seed and all unit seeds. Subtract the zero table from the unit-seed tables and use binary Gaussian elimination to find independent image directions $`B_1,\ldots,B_D`$. The deterministic decision reduction writes
```math
U(u,z)=\left(T_x(0)+\sum_{j=1}^D u_jB_j\right)(z),
\qquad u\in\mathbb F_2^D,\quad z\in\{0,1\}^q,
```
and the integer $h$. The additional address space is polynomial because $D=O(\log n)$. A uniform seed gives the uniform law on the affine image. A proper affine subspace contains at most half of that image, so probability greater than $1/2$ of small tables implies the stated affine-basis condition.

For $D\ge1$, write a YES affine basis as $`Y_0,\ldots,Y_D`$. For each $u$, its table is the affine combination of those basis elements with unique barycentric coefficients $`\lambda_j(u)\in\mathbb F_2`$ summing to one. Each $`\lambda_j`$ is an affine function of $u$, so uses at most $D-1$ XOR gates and a possible free negation. Evaluating all $D+1$ small row circuits, computing their coefficients, multiplying by the respective coefficients, and XORing the products costs at most
```math
(D+1)s+(D+1)(D-1)+(D+1)+D=h.
```
The circuit can hardwire its choice of the YES basis. On NO fix $u$ at the parameter of the hard table. Restriction preserves or decreases ordinary gate count, so $`\mathcal C(U)\gt h`$. At $D=0$ the single output table suffices.
 ∎


The rank on NO, the YES affine basis, and the harder NO table are separate hypotheses of Theorem 9. A rank bound obtained only by applying Corollary 6 on YES does not control the deterministic writer's output length on NO. One can alternatively reject high-rank inputs immediately if their rank exceeds a specified computable logarithmic bound that is proved for every YES input. Rejection can output a fixed negative MCSP instance, for example two-input XOR at cutoff zero.


**Corollary 10.** 
Suppose the writer is affine in its uniform seed, and on each YES instance a specified logarithmic bound holds on its image rank $D$. On YES suppose $k\ge1$ fixed global reconstructors of ordinary row cost $a$ and at most $t$ queries to their respective independent $`M`$-bit keys can each evaluate the full table using the same $`b`$-bit header, on one event $G$ of probability at least $2/3$. The reconstructors may be supplied by an unknown source witness. Set
```math
\alpha_0=2^{-(D+b+2)/k}.
```
Then in Theorem 9 one may take $`s=S(\alpha_0)`$. Thus, at ranks within the logarithmic bound, it would suffice to prove that one NO seed gives a table above the resulting cutoff. This replaces the raw-key storage cost in the YES circuit by the parameters of its local oracle computation.



**Proof.** 
For a table $y$ in the uniform affine image, put $`p_y=\mathbb P[G\mid T=y]`$. At least $5/9$ of the tables have $`p_y\ge1/4`$, since the average of $`p_y`$ is at least $2/3$. For each such table there is a header value $h$ with $`\mathbb P[G,H=h,T=y]\ge 2^{-D-b-2}`$. Holding that header fixed, independence gives $`\prod_i \mathbb P[F_{i,h}(K_i)=y]\ge 2^{-D-b-2}`$. Some factor is at least $`\alpha_0`$. Theorem 1 bounds $\mathcal C(y)$ by $`S(\alpha_0)`$. These tables constitute more than half of the affine image and hence contain the required affine basis. When constructing the reduction, use integer upper bounds rounded conservatively, or any smaller computable reciprocal power of two for $`\alpha_0`$.
 ∎




<a id="writers-commonheaderencodings--nonlinear-writers-of-bounded-algebraic-degree"></a>

#### Nonlinear writers of bounded algebraic degree



**Theorem 11.** 
In Theorem 9, allow the writer's table coordinates to be Boolean polynomials of any fixed degree at most $r\ge1$ in its uniform raw seed. Let $D$ now denote the dimension of the affine hull of the attainable tables. It can be computed deterministically in polynomial time. A specified $O(\log n)$ bound on $D$ for YES inputs suffices, using immediate rejection at higher rank. The same single-output many-one construction and gate count hold if a fraction strictly greater than $1-2^{-r}$ of the YES seeds give size-$`s`$ tables, and every remaining NO input has an attained table above the stated cap. Filling the entire affine hull can introduce unattained tables.



**Proof.** 
For the multilinear algebraic normal form $`T(K)=\sum_{|S|\le r}B_S\prod_{i\in S}K_i`$, compute each vector coefficient as $`B_S=\sum_{R\subseteq S}T(1_R)`$, with $`1_R`$ the indicator seed of $R$. For $S\ne\emptyset$ this is a sum of differences $`T(1_R)-T(0)`$. Conversely, every attainable difference $T(K)-T(0)$ lies in the linear span of the nonconstant coefficients. The span computed from these polynomially many evaluations thus yields the affine hull exactly.

A nonzero degree-at-most-$`r`$ Boolean polynomial on a uniform cube has nonzero probability at least $2^{-r}$. To see this, choose a largest-degree monomial of degree $j$. Fixing all variables outside it leaves its coefficient equal to one because no larger monomial is present, and the parity of the $2^j$ values over its own variables is therefore one. If the small attainable YES tables failed to span the hull, they would belong to some proper affine hyperplane of the hull. Its affine defining functional, composed with $T$, would be a nonzero polynomial of degree at most $r$ vanishing at more than $1-2^{-r}$ of the seeds. This contradicts the preceding weight bound. The construction and gate proof of Theorem 9 now apply to an affine basis of small attained tables. On NO an actual hard table is one of the slices of the written hull table.
 ∎


The density threshold for this spanning implication is sharp. For a hard row table $Y$ and $r$ independent bits, $`T(K)=K_1\cdots K_rY`$ is zero with probability $1-2^{-r}$. The single small value zero does not span its two-element image. More generally, the exact threshold is the largest mass of a proper affine hyperplane of the attained table hull. A subset of seeds having greater mass must span the hull, and at the threshold a maximizing hyperplane exhibits failure.

The common-header concentration can itself bound the required hull dimension. If common recovery holds on YES with probability $`p\gt 1-2^{-r}`$, choose $0\lt \delta\lt p-(1-2^{-r})$. By Proposition 5, at most $2^{kb/(k-1)}\delta^{-1/(k-1)}$ tables capture mass at least $p-\delta$. The proof above says they span the hull. Its dimension is therefore at most this count minus one. In particular a constant header, fixed $r$ and a constant positive success margin bound the YES hull dimension by a constant. Simultaneously, Theorem 3 supplies enough small tables to span it, with $s=S((\delta/2^b)^{1/(k-1)})$. A hard NO table at the resulting cap would give the deterministic reduction.


**Proposition 12.** 
For a quadratic writer whose attained table hull has positive dimension $D=O(\log n)$, all proper affine hyperplane masses can be computed in deterministic polynomial time. The following condition is necessary and sufficient for *every* set of seeds of mass at least $2/3$ to have table values spanning the hull. Every nonconstant linear projection on the hull, evaluated as a quadratic polynomial on the seed, must be balanced or have polar rank at least four. Under this condition the density requirement in Theorem 11 can be replaced by $2/3$. A zero-dimensional hull already consists of one table.



**Proof.** 
Pick coordinates on the hull from the basis of the vector coefficients above. Enumerate the $2^D-1$ nonzero linear projections on these coordinates. Each produces a nonconstant polynomial $Q$ of degree at most two. Compute its alternating polar form $B(u,v)=Q(u+v)+Q(u)+Q(v)+Q(0)$ and its even rank $\rho$ by binary linear algebra. On the radical of $B$, the function $v\mapsto Q(v)+Q(0)$ is linear. If it is nonzero there, translation by an appropriate radical element pairs opposite signs. Otherwise
```math
\big|\mathbb E_K(-1)^{Q(K)}\big|^2
  =\mathbb E_v(-1)^{Q(v)+Q(0)}\,\mathbb E_K(-1)^{B(K,v)}
  =2^{-\rho}.
```
For an individual hyperplane's mass one can determine the sign too. Compute a symplectic basis by choosing a pair $e,f$ with $B(e,f)=1$, passing to its orthogonal complement, and repeating. Write each pair's coordinates as $`a_i,b_i`$. After the constant $Q(0)$ is removed, the summand on that pair is $`a_ib_i+\lambda_i a_i+\mu_i b_i`$, with $`\lambda_i=Q(e_i)+Q(0)`$ and $`\mu_i=Q(f_i)+Q(0)`$. Its signed mean is $`(-1)^{\lambda_i\mu_i}/2`$. On a zero linear radical the total mean is the product of these factors times $(-1)^{Q(0)}$.

The more likely side of a hyperplane has mass $(1+|\mathbb E(-1)^Q|)/2$. A nonconstant balanced projection gives $1/2$, an unbalanced rank-two projection gives $3/4$, and higher unbalanced ranks give at most $5/8$. These are all the possibilities. Thus in the absence of an unbalanced rank-two projection, every hyperplane has mass strictly below $2/3$. Such a projection, when present, gives a side of mass $3/4$ with values in a proper affine subspace.
 ∎



**A bounded-error quadratic writer with exceptional projections.**

Suppose that at rank $D=O(\log n)$ at least $2/3$ of YES seeds have small tables, and at least $2/3$ of NO seeds have tables above the gate bound $h$ of Theorem 9. There is then a deterministic polynomial-size list of ordinary MCSP questions for which a YES input has at least one affirmative answer and a NO input has none. To see this, any codimension-$`c`$ affine subspace of the hull has preimage mass at most
```math
1-\tfrac12(1-2^{-c}).
```
Indeed each of its $2^c-1$ nonzero defining affine tests has violation probability at least $1/4$ by the quadratic minimum weight, while each outside seed violates exactly $2^{c-1}$ tests. In particular a set of mass $2/3$ spans either the full hull or a hyperplane of mass at least $2/3$. Enumerate the full hull and all hyperplanes of mass at least $2/3$ by Proposition 12. For each, write the table of the associated affine space and ask MCSP at cutoff $h$. On YES one of these spaces has an affine basis of small tables. The same circuit count used for its smaller dimension is at most $h$. On NO every listed space has mass at least $2/3$ and so contains an attained table of complexity greater than $h$. This proves a nonadaptive disjunctive truth-table reduction. Constructing a single MCSP instance for this disjunction remains a further requirement for a many-one reduction.

The weighted-DNF and partial MCSP source parameters are given in [Hirahara, Theorems 5.2 and 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/). The local comparisons here concern the current project's Revision 5 monograph, Chapter 9. No source label-prediction premise enters the common-header bounds. A deterministic NP-hardness proof still requires a concrete total writer whose NO lower bound holds at the YES cutoff.

<a id="writers-privateheaders"></a>

### 3.14  Proof-free tables indexed by privately sampled records

Suppose a writer privately generates honest encryption records for a hypergraph and discards their proofs. It publishes a Boolean table addressed by a short sample index. A vertex in a given cover should let a small circuit recover the bit at every sample incident to that vertex. This note establishes an exact information bound for that design, a circuit upper bound for independent local keys, and an explicit linear system for the actual XOR masks in the Hirahara–Ilango construction. Private proof generation can take arbitrary time in the first two results.


<a id="writers-privateheaders--1-the-information-capacity-of-endpoint-decoding"></a>

#### 1. The information capacity of endpoint decoding

Fix a finite hypergraph $E$ on $`[n]`$. Each edge $e$ owns a block of sample indices with Boolean labels $`B_e`$. Empty blocks and isolated vertices are allowed. Write $`I_v=\{e:v\in e\}`$. Fix all common metadata $p$, including any information the endpoint decoders need about the indexing scheme. Vertex $v$ holds one of at most $`2^{\ell_v}`$ possible local states. Its deterministic decoder, using $v,p$ and that state, recovers the entire restriction $`B_{I_v}`$. Every incident vertex must succeed on each possible jointly decodable table. Private setup may correlate the local states arbitrarily.

**Fractional cover bound.** Let $`\mathcal B_p`$ be the set of jointly decodable tables. Then

```math
\log_2|\mathcal B_p|\ \le
F(E,\ell):=
\min_{x_v\ge0\, :\,\sum_{v\in e}x_v\ge1\ (e\in E)}
            \sum_v x_v\ell_v .
```

For the empty feasible set the counting assertion is vacuous. Otherwise, take $B$ uniform on $`\mathcal B_p`$ and order the edge blocks. In the chain rule expansion of $`H(B_{I_v})`$, conditioning each block on *all* earlier blocks can only reduce entropy. Each edge's conditional entropy is counted with weight at least one after summing with $`x_v`$. Thus $`H(B)\le\sum_v x_vH(B_{I_v})\le\sum_v x_v\ell_v`$. This is the fractional-cover join bound applied to the incident label projections. [Atserias, Grohe and Marx, *Size Bounds and Query Plans for Relational Joins*](https://doi.org/10.1137/110859440) and [Madiman and Tetali, *Information Inequalities for Joint Distributions*](https://doi.org/10.1109/TIT.2010.2046253).

**Sharpness as a normalized information rate.** The dual program maximizes $`\sum_e y_e`$ subject to $`y_e\ge0`$ and $`\sum_{e\ni v}y_e\le\ell_v`$. For integer capacities choose an optimal rational solution and a positive integer $L$ clearing all its denominators. Assign an independent uniform block of $`Ly_e`$ bits to each edge and give each vertex all incident blocks. Each local state uses at most $`L\ell_v`$ bits. The whole table has entropy $LF(E,\ell)$. This construction permits the designer to choose the block lengths. If each edge has a fixed capacity $`m_e`$ labels, add $`y_e\le m_e`$ to the dual and an additional charge $`m_e z_e`$ with cover constraint $`z_e+\sum_{v\in e}x_v\ge1`$ to the primal. The same proof works after scaling the block and state budgets together. The scaling factor can depend on the whole instance. Directly using $`\lfloor Ly_e\rfloor`$ loses at most $|E|$ bits.

**What a cover promise can certify.** Suppose the proposed YES proof exhibits an integral cover of weight at most $C$, with weights $`\ell_v`$. Suppose the NO proof requires that the global label entropy conditional on the fixed metadata exceed the *same* $C$. Then YES implies $F(E,\ell)\le C$ and NO implies $`F(E,\ell)\gt C`$. If the hypergraph, capacities and threshold are computable from the source instance in polynomial time, the fractional-cover LP already separates those promises in polynomial time. For a $`\tau`$-uniform hypergraph with $`\ell_v=\lambda`$, the universal upper bound is $n\lambda/\tau$, by taking $`x_v=1/\tau`$. An individual low-entropy table can still have high circuit complexity. This distinction matters when the claimed NO proof is computational.

**Imperfect decoding.** Let $`m_v`$ count all sample bits incident to $v$. If every feasible table differs in at most $`d_v`$ positions from one of its possible local decoded views, that local projection has at most $`2^{\ell_v} V(m_v,d_v)`$ possibilities, where $`V(m,d)=\sum_{i=0}^{\min(m,d)}\binom mi`$. The bound becomes $`F(E,(\ell_v+\log_2 V(m_v,d_v))_v)`$. On the completeness side, select a covering endpoint by a fixed routing circuit. Its wrong sample bits are a subset of the union of the routed vertices' error positions. With $u$ wrong positions among $M$ addresses, hardwiring the exceptions repairs the Boolean circuit exactly in $`O(u\lceil\log_2(2M)\rceil)`$ gates, by address comparison and a final XOR. This gives an explicit gate charge when using average agreement in ordinary exact MCSP.


<a id="writers-privateheaders--2-a-small-ordinary-circuit-from-independent-local-keys"></a>

#### 2. A small ordinary circuit from independent local keys

Assume now that $E$ is $`\tau`$-uniform for $\tau\ge2$. The raw local keys $`K_v`$ are independent uniform $`\lambda`$-bit strings. The writer may use all the keys, private coins, private witnesses and arbitrary computation to choose the table $B$ and a common transcript $P$ with at most $2^a$ possible values. Fix one deterministic uniform-in-vertex evaluator $D(p,v,k,e,j)$ that, on every honest outcome and every incident vertex, returns the true label of sample $j$ on $e$. It need not reveal the record's validity predicate, internal randomness, proof, ciphertext, or coordinates.

For fixed $p,b$, let $`q_{p,b}=\Pr[P=p,B=b]`$. Let $`\mu_{p,v}`$ be the distribution on incident label views obtained by evaluating $D$ on all incident samples using a fresh unconditional uniform local key. Correctness and independence give

```math
q_{p,b}\le \prod_v \mu_{p,v}(b_{I_v}).
```

The right side uses the original independent key distribution. Conditioning the keys on $P=p$ would generally destroy independence. For each fixed $p$,

```math
\sum_b\prod_v \mu_{p,v}(b_{I_v})^{1/\tau}\le1 .
```

Indeed, if this sum $Z$ is positive, normalize its summands to a probability distribution $Q$. Then $`\log Z=H_Q(B)+\tau^{-1}\sum_v\mathbb E_Q\log\mu_{p,v}(B_{I_v})\le H_Q(B)-\tau^{-1}\sum_vH_Q(B_{I_v})\le0`$ by cross-entropy and the chain-rule bound above. Use one log base throughout. Summing over $p$ therefore gives $`\sum_{p,b}q_{p,b}^{1/\tau}\le2^a`$, and

```math
\Pr[-\log_2 q_{P,B}\gt t]\le 2^{a-(1-1/\tau)t}.
```

Fix a positive-mass $(p,b)$. Try one *common* dummy key $u$, sampled uniformly, for every vertex. The expected number of vertices on which it fails anywhere is

```math
\sum_v[1-\mu_{p,v}(b_{I_v})]
\le -\sum_v\ln\mu_{p,v}(b_{I_v})\le-\ln q_{p,b}.
```

Linearity of expectation suffices. Some common dummy key has at most that many exceptions. Hardwire the common key, and store each exceptional vertex identifier with an actual key that decodes its full view correctly. For $0\lt \eta\lt 1$, with setup probability at least $1-\eta$, this uses at most

```math
R=\left\lceil (\ln2)\frac{\tau}{\tau-1}
      \bigl(a+\log_2(1/\eta)\bigr)\right\rceil
```

exceptional keys. An equality comparison per exceptional identifier and a multiplexer chain for the key bits cost $O((R+1)(\lambda+\log(2n)))$ gates. Route each sample to a fixed endpoint, use the selected key and run the decoder. The resulting ordinary Boolean circuit has size

```math
s_{\rm route}+s_{\rm dec}+O((R+1)(\lambda+\log(2n))).
```

Here the first two terms include extracting the addressed edge and sample, selecting one endpoint, supplying fixed metadata, decoding, and producing the prescribed output on padding addresses. They can depend on the fixed input graph. For a short transcript, a cheap router and a cheap decoder, this gives a small circuit even on an instance with a large minimum cover. In particular, for constant $\tau,\eta$, $a=\mathrm{polylog}n$ and $\lambda=n^{\Theta(1)}$, the exceptional-key overhead is $o(n\lambda/(\tau\log\lambda))$. At $a=0$, the inequality $`\sum_b q_b^{1/\tau}\le1`$ forces a single table with probability one. Since the uniform local keys have full support, any dummy key works there.

**Correlated private keys with small entropy deficit.** Allow an arbitrary joint law on the raw keys and let $`\Delta=n\lambda-H(K_1,\ldots,K_n)`$ bits. Retain a fresh uniform dummy key for each marginal view distribution $`\mu_{p,v}`$. Put $`L=\sum_v\mathbb E[-\log_2\mu_{P,v}(B_{I_v})]`$. Given $P=p,B=b$, the true $`K_v`$ must belong to a set of size $`2^\lambda\mu_{p,v}(b_{I_v})`$. Hence

```math
L\le n\lambda-\sum_vH(K_v\mid P,B)
  \le n\lambda-H(K\mid P,B)\le\Delta+H(P,B).
```

Cross-entropy and the fractional-cover inequality give $`L\ge\sum_vH(B_{I_v}\mid P)\ge\tau H(B\mid P)`$. Since $H(P)\le a$, this yields $H(B\mid P)\le(\Delta+a)/(\tau-1)$ and $L\le\tau(\Delta+a)/(\tau-1)$. For every fixed $(p,b)$, the minimum exception count over the common dummy key is at most $`-\sum_v\ln\mu_{p,v}(b_{I_v})`$. Its expectation over setup is therefore at most $(\ln 2)\tau(\Delta+a)/(\tau-1)$. Markov's inequality gives a factor $1/\eta$ for success probability at least $1-\eta$. This extension permits correlated high-entropy local states, including distributions with nonuniform individual marginals. On a triangle, assign one independent bit to each edge and store the two incident bits at each vertex. Then $a=0$, $\tau=2$, $\Delta=3$, and $H(B)=3$, attaining the entropy bound.

The result charges every common string used by the local decoder to $p$. Correlated private advice held locally is counted as part of the raw keys, using their actual joint entropy deficit in the extension. Section 1 allows arbitrary correlations. If endpoint correctness is only available for a cover on YES inputs, the above circuit argument cannot be transferred to NO inputs. With an index permutation independent of the plaintext vector and a fixed number of records, publishing only the original independent uniform plaintext bits gives identically distributed tables on YES and NO. A plaintext-dependent reordering can change that distribution.


<a id="writers-privateheaders--3-exact-reconstruction-for-the-native-xor-masks"></a>

#### 3. Exact reconstruction for the native XOR masks

Hirahara and Ilango use a $`k`$-wise XOR of entries of the per-vertex raw table during hardness amplification. A valid header encrypting a common bit has $`c_{j,v}=b_j\oplus H_v(r_{j,v})`$ for each incident vertex. Consider a proof-free indexed variant in which the sampled tuple of raw coordinates and its ciphertext bit can both be recovered from $E,p,j,v$. No public validity test is required. [Hirahara and Ilango, Lemma III.5 and Section V-A](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf).

Write the raw table as $`f_v\in\mathbb F_2^\lambda`$. Let $`A_v`$ have one row for each sample incident to $v$, equal to the parity vector of the $k$ requested coordinates, with repeated coordinates counted modulo two. Let $`c_v`$ be its ciphertext column. The exact set of tables compatible with some raw keys is

```math
\mathcal B=\{b : b_{I_v}\in c_v+\mathrm{im}\,A_v\text{ for every }v\}.
```

Here $`b_{I_v}`$ lists every sample bit in the incident blocks. Gaussian elimination decides whether the simultaneous equations are consistent and, when consistent, computes a particular $`b_0`$, a basis of the possible differences $`b-b_0`$, and the exact dimension $d$ of $\mathcal B$. Write $`r_v=\mathrm{rank}\,A_v`$. Section 1 gives $`d\le F(E,r)\le\tau^{-1}\sum_v r_v`$ in the uniform case. Each feasible $b$ admits exactly $`2^{\sum_v(\lambda-r_v)}`$ raw-key tuples by separate rank-nullity at each vertex. Since every sample has an endpoint, each feasible raw-key tuple determines exactly one $b$. Thus independent uniform raw keys satisfy this fixed public system with probability $`2^{d-\sum_v r_v}`$. This probability refers to a fixed list of tuples and offsets. When setup chooses the public header data after seeing the keys, the probability must be computed for that joint procedure.

There is also a short *time-bounded description* of every compatible table. Run the public indexing algorithm and elimination, supplying the $d$ coefficients of its expansion relative to the particular solution and basis. For polynomially many samples and polynomial-time public coordinate recovery, this costs polynomial time in the sample count, key-table length, and input size. Given $E,p$ and the public dimensions, the description length is $d+O(\log(M+n\lambda+2))$, with $M$ the sample count and a fixed encoding convention. Thus the global conditional time-bounded description length available in this public model is at most $n\lambda/\tau+O(\log(M+n\lambda+2))$. A corresponding ordinary circuit small enough to cross a particular MCSP cutoff would require a gate-size bound for the indexed reconstruction.

**What an arbitrary exact classifier recovers.** Query the classifier on all $M$ indices. Recover the linear constraints on each $`f_v`$ and solve them, using $`\lambda-r_v`$ free bits per vertex to select the actual key in that fiber. Given the initialized classifier and the public data, the reconstruction runs in polynomial time in their sizes, $M$, and $n\lambda$. Replacing the classifier by the preceding description of $b$ proves that every feasible full raw key has conditional polynomial-time description length at most

```math
d+\sum_v(\lambda-r_v)+O(\log(M+n\lambda+2))
\;\le\; n\lambda-(1-1/\tau)\sum_vr_v+O(\log(M+n\lambda+2)).
```

Alternatively, fix a vertex and suppose its sampled tuples include a fraction $\alpha$ of the full amplified domain. Scan the index list on input a tuple. At a hit, the classifier plus the public ciphertext recovers the exact amplified bit. At a miss, use whichever fixed default bit agrees more often on the missed domain, specified by one advice bit. This gives agreement at least $1/2+\alpha/2$. When $\alpha\ge2\epsilon$, the reconstruction guarantee of Hirahara–Ilango Lemma III.5 applies. Time includes enumerating all indices and evaluating the classifier. The lemma concerns a uniform random tuple in the full amplified domain. A small indexed classifier alone supplies no such marginal-coverage guarantee.

For unamplified coordinate reads, take the bipartite incidence graph between sample positions $j$ and used key cells $(v,r)$, labelling the link by $`c_{j,v}`$. The feasibility criterion is that the XOR of the link labels on every cycle vanish. When feasible, one freely chosen bit per component determines all sample and cell values in that component by propagation. This gives the exact values of $d$ and the number of free phases, counting only components containing a sample.


<a id="writers-privateheaders--4-a-proof-free-endpoint-computation-with-hidden-exponents"></a>

#### 4. A proof-free endpoint computation with hidden exponents

There is a direct polynomial-table example of correct proof-free endpoint evaluation that illustrates a remaining computational question. For a graph and $\lambda=\mathrm{poly}(n)$, fix a cyclic group $G=\langle g\rangle$ of known order $q=\mathrm{poly}(n)$, with an efficient uniquely encoded group operation. Provide a small public circuit $P(v,r)\in G$. The writer can enumerate $g^i$ for $0\le i\lt q$ and precompute the discrete logarithms $`x_{v,r}`$ of every public point $P(v,r)$. For edge $`e=\{v,w\}`$ and $`r,s\in[\lambda]`$, it writes a designated representation bit of $`g^{x_{v,r}x_{w,s}}`$. Invalid addresses can be assigned zero. The table and running time are polynomial if routing, padding and group operations have polynomial cost. A vertex $v$ with its own exponent table recovers exactly the same bit from $`P(w,s)^{x_{v,r}}`$, and $w$ works symmetrically. A cover gives an exact circuit by routing to a covered endpoint and storing its exponent table. Its overhead includes access to $`|U|\lambda\lceil\log_2 q\rceil`$ stored key bits for cover $U$, endpoint selection, graph routing, evaluating $P$ and exponentiation. This uses the basic Diffie–Hellman equality. [Diffie and Hellman, *New Directions in Cryptography*](https://doi.org/10.1109/TIT.1976.1055638).

This example's keys are determined by the public point family. Its entropy conditioned on that family is zero. If the exponents themselves have a small public circuit, the header bit has a small direct circuit for every graph. With other point families, a soundness proof would have to establish an ordinary circuit lower bound for a single bit of these publicly indexed samples with arbitrary graph-dependent hardwiring. The construction supplies the polynomial writer and its endpoint decoder. A NO lower bound and a polynomial-time many-one reduction to ordinary explicit MCSP remain open.

One specific transfer from a small sample classifier to a random-input group predictor encounters a quantitative limit. Write $N=n\lambda$. At most $N$ points can occur in the public family. An algorithm that guesses a fair bit unless *both* independent uniform challenge elements belong to that family has prediction advantage at most $\tfrac12(N/q)^2$. To gain at least $1/s$ this way requires $q\le N\sqrt{s/2}$. Conversely, if point encodings and multiplication have $\mathrm{polylog}(q)$ length and gate size, absolute discrete logarithm on *any* group element has a nonuniform $`O(\sqrt q\mathrm{polylog}q)`$-gate circuit. Take $m=\lceil\sqrt q\rceil$, hardwire the baby steps $g^i$ and the multipliers $g^{-mj}$, compute all $h g^{-mj}$, and sort both lists together with their type and index tags. Equal values of opposite types yield $`\log_g h=i+mj\pmod q`$. A bitonic sorting network uses $O(m\log^2m)$ comparators on these short words. One exponentiation then gives the target bit on any pair. [Batcher, *Sorting networks and their applications*](https://doi.org/10.1145/1468075.1468121).

In particular, when $s\ge N^{2/3+\varepsilon}$ with fixed $`\varepsilon\gt 0`$, the support requirement above gives $\sqrt q\mathrm{polylog}q=o(s)$, as $q$ is polynomial in $N$. Predicting the designated bit on the entire group is then already feasible within the proposed security budget. This calculation applies to the stated transfer using two independent random inputs and reciprocal advantage $1/s$. A reduction that embeds a challenge differently would require its own analysis.

<a id="writers-ilangooracleremoval"></a>

### 3.15  Removing the oracle from the bounded-frequency Set Cover records

Ilango's reduction writes a total scalar truth table and measures its circuit size using gates for the same random oracle that helped sample its records. We determine the law of the ordinary scalar table after the oracle is forgotten. We also analyze algebraic replacements that lack enough independence for the full output-law argument. The resulting bounds apply to the specific record layout and gate budgets below. They do not give ordinary MCSP hardness.



<a id="writers-ilangooracleremoval--the-oracle-reduction"></a>

#### The oracle reduction


The elements of a Set Cover instance are indexed by $`i\in[n]`$. Exactly $\tau$ distinct sets contain each element. Write $j(i,k)$ for its $`k`$th incident set, $`k\in[\tau]`$, and $N=n\tau$ for the incidence count. Put $Q=2^\lambda$. All set keys $`s_j`$ and messages $`v_i`$ are independent uniform $`\lambda`$-bit strings. The decryption oracle is a function
```math
H:[n]\times[Q]\times[Q]^2\longrightarrow[Q].
```
For each incidence $(i,k)$ the writer samples $`c_{ik}`$ uniformly from the preimages of $`v_i`$ under $`H(i,s_{j(i,k)},\cdot)`$. The table $T$ gives the $`d`$th bit of $`c_{ik}`$ when the branch bit is zero, and the $`d`$th bit of $`v_i`$ when the branch bit is one, returning zero for the message bits beyond $\lambda$. This table of length $4N\lambda$ uniquely recovers all $`c_{ik}`$ and all $`v_i`$. A failure to sample a requested preimage is treated as an abort. A direct finite implementation for $\lambda=O(\log n)$ can enumerate each fiber and draw a uniform element using independent randomized choices.

The source promise has a cover of size at most $2n/\tau$ in YES and has no cover of size at most $n/3$ in NO. The published YES circuit stores the incident ciphertexts, the selected keys and routing information, then calls $H$ once on a selected incident tuple to produce the message. Lemma 27 gives an oracle-circuit NO lower bound of $`(2N\lambda+n\lambda/8)/\log_2(2N\lambda+n\lambda/8)`$. With $\tau$ fixed and $\lambda$ a sufficiently large constant times $`\log_2 n`$ up to power-of-two rounding, the additive gap has order $n\lambda/\log n$. In the uniform relativized construction, a separate long-input region of the random oracle supplies the writer's random coins. Lemma 30's adversary is limited both in the number and the length of its queries. The long-input region is invisible to this adversary. These details distinguish deterministic access to a random oracle from deterministic computation in the ordinary model. See [Ilango, Theorem 6, Sections 4, 6 and 7](https://eccc.weizmann.ac.il/report/2023/165/revision/1/download/).



<a id="writers-ilangooracleremoval--the-ordinary-table-law"></a>

#### The ordinary table law



**Theorem 1.** 
Fix any incidence system. With a fully random $H$ independent of the keys and messages, the law of $T$, including abort as a possible output, is within
```math
\frac{n\binom{\tau}{2}}{Q}
  +N(1-1/Q)^{Q^2}
```
in total variation of the following common distribution. Sample $n$ independent uniform messages and $N$ independent uniform $`2\lambda`$-bit records, all mutually independent, then apply the same public scalar layout. This comparison distribution depends only on $n,\tau,\lambda$.



**Proof.** 
Except with probability $n\binom{\tau}{2}/Q$, all $\tau$ keys at each individual element are distinct. Reusing a key at different elements leaves their oracle domains disjoint. Condition on any such key draw and any messages. The $N$ oracle slices on the required tags are independent. Each target fiber is empty with probability $(1-1/Q)^{Q^2}$. Conditioned on its being nonempty, a uniformly sampled member of the fiber is uniform on all $Q^2$ possible inputs by permutation symmetry on that domain. Across slices these choices are independent. The probabilities of nonempty fibers are independent of the message values. Coupling with fresh uniform records proves the stated comparison.
 ∎


In particular, any source-independent ordinary gate cutoff assigns asymptotically the same acceptance probability to YES and NO instances of the same displayed parameters. The joint law with the oracle remains sensitive to the incidence system. Theorem 1 concerns its marginal on the scalar output.


**Theorem 2.** 
Fix $1\le r\le N$ designated incidences. Conditional on the source instance, let $H$ have jointly uniform independent vector answers at every set of at most $\max(r,2)$ distinct oracle inputs, independently of the keys and messages. Its distribution may depend on the public instance. The joint law of the $r$ selected records and *all* $n$ messages, including a whole-writer abort, is within
```math
\epsilon_r=\frac{n\binom{\tau}{2}}Q
      +\frac{N-r}Q+\frac r2\sqrt{\frac{1-1/Q}{Q}}
```
of the uniform distribution on $(n+2r)\lambda$ bits. A truncated rejection sampler incurs its additional timeout probability.



**Proof.** 
Condition on keys whose incident tags are distinct at every element and fix all messages. In one tag's input domain let $`X_l`$ be the number of cells with its target value. Pairwise independence gives $`\mathbb E X_l=Q`$ and $`\mathrm{Var}(X_l)=Q(1-1/Q)`$. The probability that any of the $N-r$ unexamined fibers is empty is at most $(N-r)/Q$ by Chebyshev's inequality and a union bound. It now suffices to analyze the writer restricted to the selected fibers, treating an empty one as an abort.

Let $\mathsf P$ first sample $H$ from its given law and then sample a uniform $`c_l`$ in each nonempty selected fiber, independently conditional on $H$, aborting if necessary. Let $\mathsf D$ first sample $r$ independent uniform cells $`c_l`$ and then draw $H$ from its conditional law given that these $r$ cells have the prescribed target values. All the tagged cells are distinct, so $`r`$-wise independence gives the conditioning event probability $Q^{-r}$ for every fixed tuple. For valid pairs $(H,c)$ the density ratio is
```math
\frac{\mathsf D(H,c)}{\mathsf P(H,c)}
            =\prod_{l=1}^r X_l/Q.
```
The total overlap between the laws, counting abort separately, is therefore $`\mathbb E_H\min(1,\prod_l X_l/Q)`$. A zero-size fiber contributes zero to this expression. Since
```math
1-\min(1,\textstyle\prod_l x_l)\le \sum_l(1-x_l)_+
\quad (x_l\ge0),
```
the total variation is at most $`\sum_l \mathbb E(1-X_l/Q)_+`$. The mean of each $`X_l/Q`$ is one, so this is half its mean absolute deviation, bounded by half its standard deviation. Projecting to the $`c_l`$ cannot increase total variation, and their law under $\mathsf D$ is uniform. Finally average over the fair messages and restore the key-collision term. No independence after conditioning on the writer's full sequence of rejection queries was used.
 ∎



**Corollary 3.** 
If a collection of ordinary circuits realizes at most $2^A$ distinct tables, the probability it realizes the full output of the writer of Theorem 2 is at most
```math
2^{A-(n+2r)\lambda}+\epsilon_r .
```
For $r=N$ and $Q\gg N^2$, every source instance therefore gives an ordinary hard table with high probability at any cap for which the circuit count is $2^{(2N+n)\lambda-\omega(1)}$ or smaller.



**Proof.** 
Project the tables realized by the circuits onto the selected records and all messages, taking one public copy of each message. The projected collection still contains at most $2^A$ strings. Apply Theorem 2. For a scalar table on $q$ address bits the count of functions computed by at most $s$ ordinary full-binary gates has logarithm at most
```math
(s+1)\log_2(q+s+2)+O(s+\log(s+2)).
```
Indeed, discard unreachable gates and traverse the output gate's fan-in graph depth first, expanding a node only on its first visit. The resulting full binary tree has at most $s$ internal nodes, each with one of sixteen functions, and at most $s+1$ leaves, each a primary input, constant, or backward reference. Summing these descriptions proves the bound.
 ∎


The ordinary lower bound thus already holds on YES at the published scale. For large fixed $\tau$, the leading coefficient there is about $2\tau+2/\tau$ times $n\lambda/\log n$, plus the routing term of order $n$ which can be made a small fraction of $n\lambda/\log n$ by increasing the constant in $\lambda$. The independent data have coefficient $2\tau+1$. A full globally available decryption subcircuit can itself be costly. At $r$ predetermined inputs its $r\lambda$ output bits are uniform under $`r`$-wise independence, so the same ordinary counting argument applied to the scalar bit-selector for the oracle charges a typical global implementation about $r\lambda/\log(r\lambda)$ gates when the parameters grow polynomially and input length is logarithmic. This last charge need not apply to a circuit that computes decryption only on a cover's actual incident inputs.


**A single random oracle at all lengths.**

With the original fully random oracle, the conclusion can be made simultaneous for all set systems. For each $n$, Ilango's shared random tape supplies the set keys first, before the messages or rejection samples. Every system uses a prefix of at most $\tau n$ such $`\lambda`$-bit words. The probability some two of those $\tau n$ words agree is at most $\binom{\tau n}2/Q$. For each fixed system, conditional just on distinctness of *its own* keys, Theorem 1's proof gives probability at most $2^{A-(2N+n)\lambda}$ for a successful output in any fixed family of size $2^A$. Its abort probability from an empty fiber is at most $N(1-1/Q)^{Q^2}$. Union bound these two probabilities over at most $(\tau n)^{\tau n+1}$ systems, and charge the global collision event just once. For $`T_0`$ independent candidate-cell trials per incidence, a direct finite-domain timeout bound per system is $`N(e^{-Q/8}+e^{-T_0/(2Q)})`$. Each fiber size has binomial mean $Q$ and falls below $Q/2$ with probability at most $e^{-Q/8}$. Above that size, each fresh trial conditional on the oracle succeeds with probability at least $1/(2Q)$. Taking $`T_0=Q^2`$ suffices. The empty-fiber probability $(1-1/Q)^{Q^2}$ is an unconditional floor for timeouts, so the independence of candidate-cell trials before fixing the oracle cannot give arbitrarily small bounds for repeated trials. If $A\le(2N+n)\lambda-\eta n\lambda$ for a fixed $`\eta\gt 0`$ and $`\lambda\ge\gamma\log_2 n`$ with $\gamma$ sufficiently large relative to $\tau,\eta$, the resulting probabilities are summable over powers of two. By Borel--Cantelli, almost every single random oracle gives ordinary tables above the specified circuit cap on all sufficiently large set systems simultaneously. This includes the original YES inputs at the published YES gate budget by the preceding counting estimate and a sufficiently large choice of $\gamma$. The proof only conditions on the common key prefix for charging collisions, and does not assume that each instance's subsequent message words remain independent after that common prefix is fixed.


**Corollary 4.** 
Suppose the incident keys are distinct at each element and independent of $H$ and the uniform messages. This includes globally injective sampled keys when $Q$ is large enough, or conditioning the original key draw on incident distinctness. Let $H$ have order of independence at least $\max(r,2h)$, for an integer $h\ge1$. The probability that the writer succeeds and its ordinary table belongs to a family of at most $2^A$ tables is at most
```math
2^{A-(n+2r)\lambda+r}+
N(h+1)(4h^2/Q)^h .
```
When $r=N$, $h$ is proportional to $n$, $Q\ge n^{2+\epsilon}$, and $A\le (2N+n)\lambda-\Omega(n\lambda)$, this is $2^{-\Omega(n\log n)}$ for fixed $`\tau,\epsilon\gt 0`$. Selecting one of $D$ trials multiplies the bound by at most $D$ when each trial satisfies the hypotheses conditional on the search history. In the original independent-key model one must additionally charge successful selection from a trial with colliding incident keys.



**Proof.** 
For one tagged fiber let $`X=\sum_{j=1}^{Q^2}Y_j`$, with $`Y_j`$ the target-hit indicator for cell $j$ and $u=1/Q$. In the $`2h`$th centered moment, terms with an index occurring exactly once vanish. Every other term has some $1\le a\le h$ distinct indices, and absolute expectation at most $u^a$ since $`\mathbb E|Y_j-u|^b\le \mathbb E|Y_j-u|^2\le u`$ for $b\ge2$. Their total contribution is at most
```math
\sum_{a=1}^h\binom{Q^2}a a^{2h}u^a
       \le(h+1)h^{2h}Q^h .
```
This uses only $`2h`$-wise independence. Markov's inequality and a union bound give the stated second term for any fiber size below $Q/2$. On the remaining event the law of the successful selected records is at most $2^r$ times the planted law from the proof of Theorem 2. This follows directly from the density ratio there. Under that comparison law the projection to all messages and the selected ciphertexts is uniform. Apply the circuit-family bound and add the fiber failure term. The trial-selection statement is a union bound using the stipulated per-trial conditional guarantee.
 ∎




<a id="writers-ilangooracleremoval--ordinary-inversion-of-bounded-degree-plane-fibers"></a>

#### Ordinary inversion of bounded-degree plane fibers


Identify $`[Q]`$ with $`F=\mathbb F_{2^\lambda}`$. The following constructive lemma supplies the forward record circuit required by Section 8 of the Revision 5 monograph for a class of ordinary replacements.


**Theorem 5.** 
For fixed tag and message, let $P(A,B)=H(i,s,A,B)-v$ be a nonzero bivariate polynomial of total degree at most $d$, where $1\le d\lt Q$. Every pair $(a,b)\in F^2$ with $P(a,b)=0$ has a code of length $`\lambda+1+\lceil\log_2 d\rceil`$. An ordinary deterministic decoder recovers the pair in time polynomial in $d,\lambda$ when given the polynomial coefficients and the code. If the coefficients instead arise from a shared evaluator for $H$ of ordinary cost $g$, the coefficients can be obtained with $(d+1)^2$ evaluator copies and $\mathrm{poly}(d,\lambda)$ additional gates. These claims hold for any distribution on valid pairs and permit adversarially chosen valid records.



**Proof.** 
Write $`P(A,B)=\sum_j p_j(A)B^j`$ and choose the first nonzero polynomial $`p_j(A)`$ in a fixed order. For an $a$ with $P(a,B)\ne0$, encode one flag, $a$, and the rank of $b$ in the sorted list of at most $d$ roots of $P(a,B)$. For an $a$ with $P(a,B)=0$ as a polynomial, $a$ is a root of the chosen nonzero $`p_j`$. Encode the other flag, $b$, and the rank of $a$ in the root list of $`p_j`$. This covers both cases, including repeated roots. A grid of $d+1$ fixed field points in each variable suffices for coefficient interpolation because $d\lt Q$. The grid has $(d+1)^2$ points.

For clarity, deterministic field root extraction here only requires polynomial complexity. For a nonzero univariate polynomial $p$, compute $\gcd(p,X^Q-X)$ using modular squaring $\lambda$ times. Because $X^Q-X$ has exactly the field elements as simple roots, this produces the product of the distinct linear factors of $p$. For a binary basis $`\beta_1,\ldots,\beta_\lambda`$ of $F$, split this product and its remaining factors by taking $\gcd$ with $`\mathrm{Tr}_{F/\mathbb F_2}(\beta_jX)`$ modulo each factor. Compute traces by successive modular squaring and addition. The trace pairing of a finite field is nondegenerate, so two distinct roots differ in at least one of these binary tests. At most $d$ nonconstant factors remain at any step. After $\lambda$ steps they are all linear. Sort their roots in a fixed binary order. Schoolbook field arithmetic and polynomial division give a deterministic polynomial bound. Unrolling this algorithm, with degree and time bounds fixed and with multiplexers for branches, gives an ordinary fan-in-two circuit of polynomial size.
 ∎


This code is within one bit of worst-case optimal length. The polynomial $`\prod_{a\in S}(A-a)`$ for $|S|=d$ has $dQ$ distinct roots in $F^2$.


**Application to a standard limited-independence generator.**

Use $`E=\mathbb F_{Q^4}`$ with a fixed basis over $F$. Embed $i$ injectively in $F$ when $n\le Q$. Encode $(i,s,a,b)$ as their linear combination on that $`F`$-basis and apply a univariate $R$ over $E$ of degree at most $k-1$ with $k$ independent uniform coefficients. Use a nonzero $`F`$-linear projection $E\to F$ for the answer. This gives $`k`$-wise independent $`F`$-valued answers by interpolation on distinct encoded inputs. At each fixed tag its decryption is a bivariate $`F`$-polynomial of total degree at most $k-1$. The projection can be applied coefficient by coefficient. For any fixed tag, the probability that this polynomial is constant as a function is at most $Q^{-(k-1)}$ for $k\le Q^2$, by testing $k$ specified distinct inputs. A union bound over the $N$ used tags applies when the keys are independent of $R$. The case $k=1$ is globally constant and is excluded from the fiber assertion.

On the legal NO family consisting of disjoint $`K_{\tau,\tau}`$ blocks, elements are vertices and sets are edges. There are $n$ messages, $\tau n/2$ keys and $\tau n$ incidence records. A perfect matching and the two-element set size give cover minimum $n/2$. Natural binary block labels compute the incident set number with $O(\log n+\tau)$ gates. Store the messages, keys and the codes from Theorem 5 via ordinary Lupanov bit-slice lookup, using the same scalar storage accounting as monograph Section 8. Each lookup has a power-of-two domain of order $n$ and all three log denominators are $`(1+o(1))\log_2 n`$ at fixed $\tau$. Recover the record using its message, key and code, then select the requested branch and bit. The ordinary size is at most
```math
(1+o(1))\frac{n}{\log_2 n}
\left[(1+3\tau/2)\lambda+\tau(1+\lceil\log_2 d\rceil)\right]
+g_{\rm fiber}+O(\lambda+\tau+\log n),
```
where $`g_{\rm fiber}`$ includes obtaining the tag-dependent coefficients and decoding one record. Thus for the displayed polynomial generator with $2\le k=\mathrm{polylog}(n)$ and $\lambda=\Theta(\log n)$, $`g_{\rm fiber}=\mathrm{polylog}(n)`$ and $\log d=o(\lambda)$. With high probability all used tag fibers are nonconstant when $k\ge2$ and $Q\gg N$. Every successful table then has an ordinary circuit below the published YES compiler's record-storage term $(2\tau+o(1))n\lambda/\log n$ for fixed $`\tau\gt 2`$. This conclusion also holds if the writer adversarially chooses particular solutions in the nonzero fibers. A different generator can violate the algebraic premise. A cutoff below the published construction's storage charge requires a new YES upper bound.


**An arbitrary binary packing for orders two and three.**

There is an additional conclusion for $H(X)=\pi(aX+L(X)+b)$ over any binary extension field $E$. Here $\pi$ is a surjective binary-linear map to $`\mathbb F_2^\lambda`$, the tag and the $2\lambda$ ciphertext bits have a fixed injective binary-linear packing, $a$ is uniform in $E$, and $L$ is an independent binary-linear map. In particular $`L(X)=a_2X^2`$ is allowed for a degree-two interpolation polynomial. Conditional on $L$, the restriction of the ciphertext derivative to its $`2\lambda`$-dimensional coordinate subspace has full output rank except with probability less than $2^{-\lambda}$. Indeed, for any nonzero output linear test $\ell$, the functionals $X\mapsto \ell(\pi(aX))$ as $a$ varies run bijectively over all binary linear functionals of $E$. The map from $a$ to these functionals is linear and has trivial kernel because multiplication by nonzero $a$ is surjective and $\ell\pi$ is nonzero. The chance that the restriction cancels the fixed $\ell\pi L$ on the whole ciphertext subspace is $2^{-2\lambda}$. Union bound over the $2^\lambda-1$ nonzero tests. On the full-rank event, every valid record has an ordinary recoverable code of exactly $\lambda$ bits by storing its free coordinates in a linear system with $\lambda$ pivots. This conclusion needs no subfield packing.


**Scope of the two calculations.**

Sampling a different limited-independence family for each public instance preserves Theorem 2 under its stated conditional independence. Correlating the oracle with sampled keys or messages, changing the preimage sampling law, or fixing a rare exceptional oracle seed is outside that theorem. Theorem 5 uses algebraic structure and applies to fixed seeds whenever its nonzero-fiber and cost hypotheses hold. Neither bound covers all intermediate values of $k$ or every possible implementation. A deterministic reduction still needs a specified ordinary YES circuit and a NO lower bound at a common cutoff for every input.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 3](page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 4 of 7 · [Page 5 →](page-5.md)

<!-- navigation:end -->
