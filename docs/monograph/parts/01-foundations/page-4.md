<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 3](page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 4 of 5 · [Page 5 →](page-5.md)

# Part 1. Background: the earlier monograph and the formal circuit model

<!-- navigation:end -->

<a id="rev5--theorem-9-10-public-compression-gives-a-deterministic-test-for-the-source-promise"></a>

###### Theorem 9.10. Public compression gives a deterministic test for the source promise

For a table $T$, measure its correlation with the secret using a uniform record seed $z$ and an independent uniform valid plaintext $v$ for each $j$.

```math
r_j=\mathbb E_{z,\,v\in\mathcal V_j}
      (-1)^{T(j,z,E_{j,z}(p_j(z)+v))+\ell_j(v)},\qquad
\bar r=\nu^{-1}\sum_j |r_j|. \tag{9.12}
```

Suppose that on each sufficiently large YES instance the following properties hold **on the same draw with probability at least $`2/3`$** over the independent keys and any additional writer coins.

1. For each $j,z$, the map $`E_{j,z}`$ bijects the actual valid ciphertexts $`p_j(z)+\mathcal V_j`$ onto the entire compact alphabet $`Y_{j,z}`$.
2. The polynomial-time writer emits one total table $T$ with $C(T)\le h$ and $\bar r\ge\rho$ for some fixed $`\rho\gt 0`$.

Then $\mathrm P=\mathrm{NP}$. The implication uses the YES guarantee alone. The absolute values permit a reversal of the prediction polarity for each formula. Ordinary 51% agreement on the valid YES records gives $\bar r\ge0.02$. Conversely, if $\mathrm P=\mathrm{NP}$, there is a choice of public linear maps and a polynomial-time writer with exact agreement on every compact record, a small YES circuit and bounded-error NO soundness at the same cap. The existential converse concerns the choice of map as well as the writer. Public-compression note, §§1–6

**Proof. Public weights for the source terms.** For a fixed $j$, abbreviate $`G=G_j`$, $`V=\mathcal V_j`$ and $`\chi(v)=(-1)^{\ell_j(v)}`$. For each $z$ and compact address $y$, form the following quantities from uniform $v\in V$ and an auxiliary uniform pad $p\in G$.

```math
b_y(p)=\Pr_v[E_{j,z}(p+v)=y],\qquad
a_y(p)=\mathbb E_v[\chi(v)\mathbf1_{\{E_{j,z}(p+v)=y\}}],\qquad
\pi_y=\mathbb E_p b_y(p).
```

Use the normalized Walsh coefficient $`\widehat a_y(\alpha)=\mathbb E_p a_y(p)(-1)^{\alpha\cdot p}`$ and omit addresses with $`\pi_y=0`$. The two weights are

```math
m_j(\alpha)=\mathbb E_z\sum_y\frac{\widehat a_y(\alpha)^2}{\pi_y},
\qquad K_j=\mathbb E_{z,p}\sum_y\frac{b_y(p)^2}{\pi_y}.
\tag{9.13}
```

Cauchy–Schwarz gives $`K_j\ge1`$. Parseval and $`|a_y|\le b_y`$ give $`\sum_\alpha m_j(\alpha)\le K_j`$. A shift $`v_0\in V`$ multiplies $`a_y`$ by $`\chi(v_0)`$, so any $\alpha$ of positive mass agrees with $`\ell_j`$ on $V$. Such a parity contains every leaf of at least one DNF term. Indeed, if $`t_i`$ is the incidence vector of term $i$ on its distinct leaf coordinates, the valid-space equations are the differences $`t_i+t_1`$ and the padding equations. Each extension of the secret lies in $`t_1+V^\perp`$ and hence uses an odd number of whole terms on the active coordinates. Distinct leaf occurrences prevent cancellation even when two terms use the same party.

Assign $`m_j(\alpha)/K_j`$ to the first whole term in this support, identifying each leaf with its party. The result is a public weighted list of $`D_0`$-party terms with mass at most one per formula. Enumerating $z,p,v,y,\alpha$ and using exact rational arithmetic takes polynomial time because there are a fixed number of words of logarithmic length. The list depends only on the public rule and the source.

**How circuit size constrains those weights.** Compose a small table circuit with the public algorithm $`c\mapsto E_{j,z}(c)`$. Conditional on $I$, its program description stores the circuit once and a fixed interpreter. Lemma 9.1 gives one set $B$ of weight at most $W$ simultaneously for all formulas. Two plaintexts agreeing on $B$ have seed-averaged sign predictions within $4/g$ of each other, by (9.1).

The same good-key event also permits a public test of $z$ and the $`L_j`$ pad bits to replace the real pad by a uniform pad with acceptance error at most $1/g$. Here the test has a fixed algorithm and $O(\log |I|)$ bits of local parameters. If its error exceeded $1/g$, the hybrid in Lemma 9.1 would predict one amplified key bit with advantage greater than $`1/(2gL_j)\ge1/(2g\Delta^2)`$. The small intersection tables and the test parameters would then describe that raw key in $`o(\lambda w_v)`$ bits conditional on $I$, contradicting joint incompressibility. This argument is simultaneous over the possible parameter strings. A dyadic score in $`[0,1]`$ of logarithmic precision is an average of Boolean threshold tests and obeys the same estimate. [Hirahara, Lemmas 6.6, 8.1 and 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)

Let $U$ be the coordinate subspace supported outside the parties in $B$ for formula $j$, and set $`\mathcal P_U f(p)=\mathbb E_{u\in U}f(p+u)`$. Shifting the plaintext in (9.12) by $u\in U$ while keeping its original sign $\chi(v)$ changes the average by at most $4/g$. Grouping the shifted average by $y$ bounds its absolute value by the mean of $`F(z,p)=\sum_y|\mathcal P_Ua_y(p)|`$ at the real pads. This public score is at most one and is an integer multiple of $1/(|U||V|)$. Its only extra parameter is the local bitmask for $U$. Replacing the real pads therefore costs at most another $1/g$. Weighted Cauchy–Schwarz and Parseval now give

```math
(|r_j|-5/g)_+^2
\le (\mathbb E_{z,p}F(z,p))^2
\le \mathbb E_{z,p}\sum_y\frac{|\mathcal P_Ua_y(p)|^2}{\pi_y}
= \sum_{\alpha:\,\mathrm{parties}(\alpha)\subseteq B}m_j(\alpha),
\tag{9.14}
```

where $`x_+=\max(x,0)`$. Averaging shifts over $U$ removes every parity using an outside coordinate, which explains the last equality. Thus $B$ contains terms of total public mass at least $a\nu$, with $`a=(\bar r-5/g)_+^2/\bar K`$ and $`\bar K=\nu^{-1}\sum_j K_j`$. The average bound follows by Cauchy–Schwarz after division by $`K_j`$. Bijections on every translate have $`K_j=1`$.

**Bijections on the actual translates.** Write $`u_y=1/|Y_{j,z}|`$ for the uniform compact-address probability. The distance between the compact valid-address distribution and uniform on the sampled pads is

```math
\bar\delta_{\rm real}=\mathbb E_{j,z}\delta(z,p_j(z)),\qquad
\delta(z,p)=\tfrac12\sum_y|b_y(p)-u_y|.
```

Build a second public list using $`a'_y(p)=a_y(p)\min(1,u_y/b_y(p))`$, with value zero on an empty fiber. The factor depends only on the translate, so $`a'_y`$ has the same Fourier support restriction. The squared Fourier weights formed with denominator $`u_y`$ have total mass at most one, since $`|a'_y|\le u_y`$. At each $z,p$ the lost absolute mass is at most $`\sum_y(b_y(p)-u_y)_+=\delta(z,p)`$. In the uniform-pad expectation in (9.14), a shift by $u$ preserves uniformity. The clipping error is therefore at most $`\mathbb E_{z,p}\delta(z,p)`$. This dyadic public score differs from its real-pad mean by at most $1/g$. Applying (9.14) to the clipped weights and averaging over $j$ gives mass at least $a'\nu$ inside $B$, where

```math
a'=(\bar r-\bar\delta_{\rm real}-6/g)_+^2. \tag{9.15}
```

The sampled bijections in the theorem have $`\bar\delta_{\rm real}=0`$ however the maps act on other translates.

**A deterministic source algorithm.** Consider either public list. Suppose a set of weight at most $W$ contains mass $x\nu$ for $`x\gt 0`$. Let $`d_v`$ be the incident term mass at party $v$. Keep parties with $`d_v/w_v\ge x\nu/(2W)`$. Removing the others from the unknown set loses at most $x\nu/2$ of its mass. All kept parties together weigh at most $`2D_0W/x`$, since $`\sum_v d_v\le D_0\nu`$.

Pack the kept parties in a fixed order into bins of capacity $`W/D_0`$, closing a bin when the next party would exceed capacity. Each party weighs at most $`\nu\le W/(2D_0)`$ for $g\ge2$. Each closed bin is more than half full, so there are at most $`1+4D_0^2/x`$ bins. A term meets at most $`D_0`$ bins. Enumerating all unions of $`D_0`$ bins, or all bins when fewer exist, finds a set of weight at most $W$ satisfying a fraction at least

```math
c_{D_0}x^{D_0+1},\qquad c_{D_0}=\frac1{2(1+4D_0^2)^{D_0}}. \tag{9.16}
```

Indeed, the surviving mass is at least $x\nu/2$, every surviving term occurs in an enumerated union, and each formula contributes at most unit mass. The algorithm tries every threshold among the $`d_v/w_v`$ values, including the full set, so it does not require $x$. The number of unions is polynomial for fixed $`D_0`$. Accept when a candidate weighs at most $W$ and satisfies more than $1/g$ of the original formulas.

Every NO input rejects for every candidate. On every sufficiently large YES input the writer’s success event overlaps the good-key event. Equation (9.15) then supplies a fixed positive lower bound on $x$, so (9.16) exceeds $1/g$. The list and deterministic test use the source and the public maps alone. The resulting deterministic polynomial-time decision procedure for the NP-hard source yields $\mathrm P=\mathrm{NP}$.

**Converse.** If $\mathrm P=\mathrm{NP}$, find a satisfying set of weight at most $\theta$ on YES and select one of its terms in each formula. Use the parity of the selected term as the first compact ciphertext coordinate. Retain all active leaves except one per term as the remaining coordinates. On valid plaintexts the first bit recovers the secret, which determines each omitted leaf from the retained leaves of its term. The map is linear and bijective on every translate. For any compact address the correct label is its first bit XORed with the selected term’s pad parity. On YES, the published selected-term witness circuit with all ciphertext inputs fixed to zero computes this pad parity. One XOR and the format logic give the full table at the stated cap. The writer can fill every row from the keys. On NO choose any term of each nonempty formula. On good keys a small exact table there would give the forbidden candidate in (9.16). This proves bounded-error NO soundness, with the earlier direct treatment of empty predicates and finite small inputs.

For general public maps, either quantitative test suffices. A fixed positive lower bound on $`\bar r-\bar\delta_{\rm real}`$ gives the same deterministic conclusion. With exact labels, this difference equals the mean overlap of the compact valid-address distribution with uniform. Also, if $\bar r$ stays bounded below on successful YES outputs, then $`\bar K=o(g^{1/(D_0+1)})`$ uniformly on large YES instances would make (9.16) exceed $1/g$ by (9.14). A polynomially enumerable list of public encodings is covered even when the writer uses the keys to choose the index. The deterministic algorithm tries all maps, and the hybrid accommodates their logarithmic index length. A rule specified by the full random keys requires a separate analysis. Quantitative bounds and scope

<a id="rev5--private-pad"></a>


<a id="rev5--private-pad-compression"></a>

##### Private-pad compression

What changes if the writer sees the actual pad of the record it is numbering? A compact address can then carry the secret in one of its own bits. A small circuit for the resulting table may reveal nothing about which parties satisfy the source formulas. The following calculation identifies the part of the public data that can still be used to recover a certificate.

Fix a source instance $I$ with $\nu$ monotone DNF formulas. A set $S$ of parties has weight $w(S)$ and satisfies a fraction $p(S)$ of the formulas. On YES some set of weight at most $\theta$ satisfies every formula. On NO every set of weight at most $W=g\theta$ satisfies at most a $1/g$ fraction. Thus the two checks $w(S)\le W$ and $`p(S)\gt 1/g`$ give a certificate for the reduced instance. Both can be checked directly from $I$. [Hirahara, Definition 5.1 and Theorem 5.2](https://eccc.weizmann.ac.il/report/2022/119/download/)

A public rule $R$ specifies an efficiently evaluable map $`E_{I,j,z}(p,c)`$ for formula $j$, public record seed $z$, current pad $p$ and ciphertext $c$. The keys are sampled as in Chapter 9. For this local rule their influence on the address is through the current pad. At a bijective pad, a compact address $y$ identifies a unique valid plaintext $v$ with $c=p+v$. Write $`F_{j,z,y}(p)=(-1)^{\ell_j(v)}`$ for its secret sign. For auxiliary pads with a nonbijective map, choose the first valid preimage in a fixed order and sign $+1$ on empty fibers. This convention makes $F$ publicly evaluable for every trial pad. The record seed, pad and compact address have logarithmic length in the explicit source size.

With $`\widehat F(\alpha)=\mathbb E_p[F(p)(-1)^{\alpha\cdot p}]`$ at a uniform auxiliary pad, put

```math
\mu(j,\alpha)=\frac{1}{\nu}\mathbb E_{z,y}\widehat F_{j,z,y}(\alpha)^2,
\qquad
m(S)=\sum_{j,\alpha\,:\,A(j,\alpha)\subseteq S}\mu(j,\alpha). \tag{9.17}
```

Here $z$ and the compact address $y$ for that $j,z$ are uniform, and $A(j,\alpha)$ contains the parties owning the coordinates used by $\alpha$. Parseval gives total mass one and mass $1/\nu$ per formula. A support is **authorized** if its parties contain an entire accepting term of its own formula. Write $a$ for the total mass of authorized supports. All these quantities can be computed in polynomial time by enumeration. To compute $a$, check each support against the listed terms and sum its weight when it contains a term. This uses only the public rule and the input. Private-pad note, §§1–2


<a id="rev5--lemma-9-11-concentration-on-a-small-set-of-parties"></a>

###### Lemma 9.11. Concentration on a small set of parties

Use the gate cap chosen by the chapter’s description bound charging two wire indices per gate. Suppose that, on a given YES input, with probability at least $2/3$ over the construction’s draw, every actual local packing is bijective and one circuit within the cap computes the entire emitted table with its exact compact labels. For every sufficiently large such input there exists a single set $B$, common to all formulas, with

```math
w(B)\le 3W/10,\qquad m(B)\ge (1-3/g)^2\ge 1-6/g. \tag{9.18}
```

**Proof.** In a depth-first description of a live circuit with $u$ binary gates, each gate expands once. The resulting tree has $u+1$ leaves naming primary inputs, constants or references. The shape and gate labels cost $O(u)$ additional bits. At the stated cap this gives description length at most $(1/4+o(1))\lambda W$, where party $v$ has $`\lambda w_v`$ raw key bits. The key hybrid of Lemma 9.1 gives a single set of parties compressible given this description. On the simultaneous good-key event, this set has weight at most $3W/10$ for large inputs.

Let $`\Pi_B`$ average over pad bits outside $B$, and let $`r_j`$ be the circuit’s sign correlation with the exact compact label on real pads, averaged over $z,y$ for formula $j$. Replacing the pad bits outside $B$ by uniform bits costs at most $2/g$ for a sign score. After the replacement, absolute correlation is bounded by the mean of $`|\Pi_B F|`$ at the retained bits. This last score lies in $`[0,1]`$ and needs only the local mask of $B$. The public pad hybrid replaces the retained bits at further cost at most $1/g$. Cauchy–Schwarz now gives $`(|r_j|-3/g)_+^2\le\mathbb E_{z,y,p}|\Pi_B F_{j,z,y}(p)|^2`$, with $`x_+=\max(x,0)`$. A successful exact draw has $`r_j=1`$ for every $j$ and overlaps the good-key event of probability $1-o(1)$. Averaging over $j$ and applying Parseval gives (9.18). The resulting statement about the public weights holds for the fixed rule and input. Private-pad note, §2, including the description and hybrid bounds · [Hirahara, Lemmas 6.6, 8.1 and 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)

For a positive rational $\kappa$ define the public cut value

```math
\Phi_\kappa(S)=1-m(S)+\frac{\kappa}{gW}w(S),\qquad
D_\kappa=\min_S\Phi_\kappa(S). \tag{9.19}
```

Build a directed network with an edge of capacity $\mu(j,\alpha)$ from the source to each support node, edges of capacity two from that node to its parties, and an edge of capacity $`\kappa w_v/(gW)`$ from each party $v$ to the sink. A cut costing at most one is available. A minimum cut therefore crosses no capacity-two edge. For a fixed set $S$ of source-side parties it pays for exactly the support mass outside $S$ and the weight of $S$ at the stated rate. The network has polynomially many edges and rational capacities with polynomial-length encodings. Its minimum cut computes a minimizing $S$ in (9.19), including for instances with empty supports.

The private-pad note uses $\kappa=40$ for a **prediction** bound. Equation (9.18) gives $`D_{40}\le18/g`$ on qualifying YES inputs. On any input that passes this numerical test, a minimizing set weighs at most $9W/20$ and captures mass at least $1-18/g$. A program can store this set’s keys within the chapter’s $`B_0=\lambda W/2`$ description budget. Predicting the sign of the conditional mean gives agreement at least $1-9/g$ on uniform pads and at least $1-10/g$ on real pads on the good-key event. Thus, if $\mathrm P\ne\mathrm{NP}$ and the YES hypothesis holds universally, infinitely many NO inputs pass the numerical test, and those inputs admit the short predictor on all but an $o(1)$ probability of key draws. A lower bound for ordinary exact MCSP still has to address the gate cost of computing every row. Private-pad note, §§3–4

<a id="rev5--cut-certificate"></a>


<a id="rev5--proposition-9-12-converting-captured-mass-into-a-verified-certificate"></a>

###### Proposition 9.12. Converting captured mass into a verified certificate

For every set $S$ one has

```math
p(S)\ \ge\ m(S)-(1-a). \tag{9.20}
```

Indeed, at most $1-a$ of the captured mass is unauthorized. Each captured authorized support certifies that its own formula is satisfied by $S$, and each satisfied formula can contribute at most $1/\nu$ mass. This proves the inequality even if several different supports certify the same formula.

Take $\kappa=10$, and let $`S_*`$ minimize (9.19). **If $`a\gt 10/g`$ and $`D_{10}\le9/g`$, then $`S_*`$ is a passing certificate.** Both summands of $`\Phi_{10}`$ are nonnegative, so $`w(S_*)\le0.9W`$ and $`m(S_*)\ge1-9/g`$. Equation (9.20) gives $`p(S_*)\ge a-9/g\gt 1/g`$. Verify its actual weight and coverage on the source formulas. The NO promise excludes false acceptance on every run. Under Lemma 9.11 the second inequality holds automatically because $`\Phi_{10}(B)\le6/g+(10/g)(3/10)=9/g`$. Thus $`a\gt 10/g`$ alone suffices on the YES inputs covered by that lemma. The two public inequalities are sufficient for this cut. Direct verification can succeed on additional inputs. [Finite example](page-5.md#rev5--private-pad-checks)

**An admissible packing with success probability zero.** Choose linear coordinates $`J_j`$ on the valid plaintext space whose first coordinate is the secret. Set $`E_{I,j,z}(p,c)=J_j(c+p)`$ on valid ciphertexts, extending $`J_j`$ to the ambient space for other inputs. The true compact label is now the first address bit for every key. For fixed $y$ the sign is constant across pads, so all Fourier mass lies on the empty support. Hence $a=0$, $m(S)=1$ for every $S$, and positive party weights force $`S_*=\varnothing`$. It satisfies none of the nonempty terms even on YES. Drawing the keys again leaves the returned set unchanged. This example disproves a success bound based solely on bijective packing and cheap exact YES labels for this cut. Private-pad note, §6

**Other hypotheses on a writer.** If the local rule also sees a common key-dependent advice string of length at most $`(1-\eta)\min_v\lambda w_v`$ for fixed $`\eta\gt 0`$, the private-pad note gives a conditional randomized result. Exact small YES labels and a NO upper bound of $1/2+C/g$ on every $`B_0`$-bit predictor’s agreement for fixed $C$, each holding with probability at least $2/3$, yield $\mathrm{NP}=\mathrm{RP}$. For an unrestricted efficient writer, the note proves a separate implication from a growing gap in the *conditional, time-unbounded description length* of the emitted string. If on YES this length is at most $`b_{\rm lo}`$ with probability at least $2/3$ and on NO exceeds $`b_{\rm hi}`$ with probability at least $2/3$, with polynomially bounded and polynomial-time computable thresholds and $`b_{\rm hi}-b_{\rm lo}\to\infty`$, hashing gives $\mathrm{NP}\subseteq\mathrm{SZK}$ for this NP-hard source. Both conclusions require the stated NO hypothesis. Private-pad note, §§7–8 · [Sahai and Vadhan, Statistical Difference](https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf)

<a id="rev5--packing-sampler"></a>


<a id="rev5--sampling-a-packing-on-each-satisfiable-formula"></a>

##### Sampling a packing on each satisfiable formula

Let $N$ now denote the **encoded length of the input SAT formula** $F$, and let $I(F)$ be its polynomial-size source instance. Use the reduction’s directly decided branches immediately. Also solve bounded-size reduced instances by enumeration, fixing the constant cutoff large enough that all remaining source instances have $`g\gt 10`$. A directly resolved YES counts as success with probability one, including when a long SAT formula maps to a small instance. For inputs reaching the packing step, a uniform polynomial-time sampler may use $I(F)$ and fresh coins to output a public description of a local rule $R$ in the preceding model. All computations of (9.17)–(9.19), including evaluation of the sampled rule, have a common polynomial time bound. For a fixed input and rule the quantities $`a_R`$ and $`D_{10,R}`$ are public. They can be tested before sampling any encryption keys or constructing a compact table. Lemma 9.11 provides one way to prove the cut inequality.


<a id="rev5--theorem-9-13-a-universal-packing-sampler-exists-if-and-only-if-np-rp"></a>

###### Theorem 9.13. A universal packing sampler exists if and only if NP = RP

The sampler target is that there be a fixed constant $`c\gt 0`$ such that for **every sufficiently large satisfiable formula** $F$ of length $N$ reaching the packing step,

```math
\Pr_{R}\!\left[a_R\gt 10/g\ \text{and}\ D_{10,R}\le9/g\right]\ \ge\ N^{-c}. \tag{9.21}
```

**From the sampler to SAT.** Draw $R$, compute a minimizing set for $`D_{10,R}`$ and accept if its actual weight is at most $W$ and its actual coverage exceeds $1/g$. Proposition 9.12 gives success on every draw counted in (9.21). No unsatisfiable input has a passing set. With $r=\lceil(\ln 2)N^c\rceil$ independent trials, the YES failure probability is at most $(1-N^{-c})^r\le e^{-rN^{-c}}\le1/2$. Handle the finite small inputs directly. SAT is therefore in $\mathrm{RP}$. SAT is NP-complete and $\mathrm{RP}\subseteq\mathrm{NP}$, giving equality.

**From a SAT search algorithm to the sampler.** Assume $\mathrm{NP}=\mathrm{RP}$. On a YES input, recover a set $B$ of weight at most $\theta$ satisfying every formula with probability at least $2/3$. This follows by fixing membership bits successively, querying the NP predicate asking whether the prefix extends to such a set, amplifying each answer so that the total error probability is at most $1/3$, and verifying the result. For every $j$, choose an accepting term in $B$ and let $`t_j`$ be the incidence vector of its leaf coordinates. On a successful search use the rule

```math
E_{I,j,z}(p,c)=J_j(c+p)+e_1\langle t_j,p\rangle
```

over $`\mathbb F_2`$, where $`J_j`$ is the coordinate system above and $`e_1`$ flips its first output bit. At each pad this permutes the compact addresses of the valid plaintexts. The true sign at fixed $y$ is $`(-1)^{y_1}(-1)^{\langle t_j,p\rangle}`$. All its Fourier mass is therefore on the chosen authorized term. This gives $`a_R=m(B)=1`$ and $`D_{10,R}\le10w(B)/(gW)\le10/g^2`$. Both thresholds in (9.21) hold for $`g\gt 10`$. If the witness search fails verification, emit the first-address-bit packing. The rule description and the sampler have polynomial size and running time. This proves the converse. [Selected-term reconstruction at this cap](page-3.md#rev5--public-compression)

The unresolved direction for an unconditional SAT algorithm is the construction of a sampler satisfying (9.21) from the input alone. The converse obtains its packing *after* assuming the ability to recover a witness. A single deterministic polynomial-time rule meeting the two thresholds on every large YES input would give the stronger conclusion $\mathrm P=\mathrm{NP}$. An RP algorithm from (9.21) would decide SAT. Levin’s question asks for a deterministic many-one reduction to ordinary MCSP that is sound against unrestricted circuits on NO.

<a id="rev5--sat-certificate-search"></a>


<a id="rev5--searching-directly-for-lists-of-proof-symbols"></a>

##### Searching directly for lists of proof symbols

There is also a route that uses the source constraints before any packing. In the proof system underlying the reduction, each formula corresponds to a constraint querying $`D_0`$ distinct positions. At each position $x$, let $`d_x`$ be its number of incident constraints and $`L_x`$ a list of selected proof symbols. A constraint is covered when one of its listed local answers is contained in the product of those lists. Selecting a party means including one position-symbol pair, at cost $`d_x`$. Thus the same two checks are $`\sum_x d_x|L_x|\le W=g\theta`$, with $`\theta=\sum_x d_x=\nu D_0`$, and coverage strictly greater than $1/g$. The companion develops propagation, conditional expectation and tests for short lists of local answers. Certificate-search note, §§1–6


<a id="rev5--proposition-9-14-what-a-short-sequence-of-local-choices-would-imply"></a>

###### Proposition 9.14. What a short sequence of local choices would imply

Put $M=|I(F)|\le N^{O(1)}$. Let $K\ge2$ be the maximum number of listed local answers, floored at two. Consider the specified search in which all information passed to a deterministic polynomial-time branch check is a sequence of at most $`t\le C\log_2 M/\log_2 K`$ constraint indices and their local answers, for fixed $C$. If **even one** branch passes on every satisfiable formula, SAT has a deterministic $`2^{O((\log N)^2)}`$-time algorithm.

**Proof.** Enumerate the at most $`\sum_{i=0}^t(\nu K)^i\le(1+\nu K)^t`$ transcripts for $t\ge1$, and verify each branch. At $t=0$ there is a single branch. Since $M$ is polynomial in $N$, the count is $2^{O((\log N)^2/\log K)}$. Verification excludes every NO instance. The same enumeration applies if each branch also computes a deterministic minimum cut. For any fixed indices, independent uniform local guesses match a specified global proof on those indices with probability at least $K^{-t}$. A passing branch also needs the lists on the remaining positions to meet the weight and coverage bounds.

Under the deterministic Exponential Time Hypothesis (ETH), infinitely many sparse satisfiable 3-CNFs therefore have **no** passing transcript for this search. With $v$ variables, the sparse formulas have encoded length $O(v\log v)$, making the enumeration take $2^{o(v)}$ time. Finitely many exceptional variable counts could be handled by exhaustive search, contrary to the sparse consequence of ETH. This applies to the fixed transcript procedure on actual reduction outputs. A sampler using a further random tape to choose its packing has a different enumeration bound. Certificate success bound, §§1–2 · [Impagliazzo, Paturi and Zane, sparsification and Corollary 2](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf)


<a id="rev5--proposition-9-15-an-inverse-polynomial-guarantee-on-an-identifiable-class"></a>

###### Proposition 9.15. An inverse-polynomial guarantee on an identifiable class

Let $k=\lfloor\nu/g\rfloor+1$. For a set $H$ of positions whose labels will be fixed, define

```math
U(H)=\sum_{x\in H} d_x+\frac{k}{\nu}\sum_{x\notin H}d_x^2. \tag{9.22}
```

Suppose some $H$ with $`|H|\le b\le C\log_2 N/\log_2 K`$ satisfies $U(H)\le W$. On every satisfiable input meeting this condition, the following algorithm finds a passing certificate deterministically in polynomial time. A single trial guessing the local answers with fair bits succeeds with probability at least $N^{-2C}$.

1. Select up to $b$ positions with the largest positive savings $`(k/\nu)d_x^2-d_x`$. This minimizes $U(H)$. Choose an incident constraint for each selected position and discard duplicate choices.
2. Enumerate one local answer for each chosen constraint. Discard a branch if its labels on $H$ are inconsistent or some constraint has no tuple compatible with them. The branch matching a global proof survives both checks.
3. For each constraint $j$ let $`w_j=\sum_{x\in j\setminus H}d_x`$, summing over its queried positions outside $H$. Take the $k$ constraints of lowest residual cost. Choose a compatible tuple on each and form the union of their symbols with the fixed labels. Verify weight and coverage.

The $k$ chosen constraints give coverage $`k/\nu\gt 1/g`$. Each fixed position costs at most $`d_x`$. Outside $H$, charging every occurrence separately bounds the union cost above. The $k$ least residual costs sum to at most $`(k/\nu)\sum_j w_j=(k/\nu)\sum_{x\notin H}d_x^2`$. This proves (9.22) suffices. There are at most $K^b\le N^C$ branches. Alternatively, use $`\lceil\log_2 K\rceil`$ independent fair bits per chosen constraint, rejecting unused codes. The chance of selecting a fixed globally consistent branch is at least $`2^{-b\lceil\log_2 K\rceil}\ge N^{-2C}`$. Here the cost proof establishes that this branch really passes. The degree condition has been proved for a subclass of inputs. Its universal validity on the actual reduction outputs is open. Certificate success bound, §3, including a 256-constraint example

Perfect completeness alone guarantees a global satisfying proof. It imposes little control on how independently generated local lists overlap. The companion exhibits a modified verifier with matching private tags on which independent uniform list trimming has exponentially small success after every allowed short sequence. Coordinating the tags repairs that example. A universal success result for the actual SAT reduction would have to use additional structure of its local predicates or a different search. Certificate success bound, §4

<a id="rev5--private-pad-blocks"></a>


<a id="rev5--recovering-the-secret-from-all-compact-labels-at-a-formula-and-seed"></a>

##### Recovering the secret from all compact labels at a formula and seed

Keep the weighted DNF promise, independent amplified keys and gate cap of Lemma 9.11. The following decoder sees all compact labels sharing a formula and seed. On NO, every party set of weight at most $W$ satisfies at most a $1/g$ fraction of the $\nu$ formulas. For formula $j$, a valid plaintext $v$ is uniform on the binary subspace $`V_j`$ and carries the fair secret $`\ell_j(v)`$. For each public seed $z$, write $`b_{j,z}(p)`$ for the **entire vector of compact labels** specified at trial pad $p$. Use the public first-preimage convention of (9.17) on nonbijective trial pads. More generally any publicly computable vector is allowed. There are polynomially many vectors to evaluate because the seeds and pads have logarithmic length, and each vector has polynomially many entries.

Define $`A_{\rm loc}`$ as the best probability of guessing $`\ell_j(v)`$ from $`(j,z,c,b_{j,z}(p))`$, where $j$ and its record seed $z$ are uniform, the pad $p$ is independently uniform in its ambient space, and $c=p+v$. This is an ideal-pad quantity. It can be computed exactly by enumerating $p,v$ and taking the majority secret for each observation.

**Theorem.** Fix a uniform, public local rule. On every sufficiently large YES input, suppose that with probability at least $2/3$ a single circuit within the cap of Lemma 9.11 reproduces every entry of the prescribed vector for every formula and seed at their actual pads on the same draw. For a bijective packing this is the usual exact whole-table circuit guarantee. If

```math
A_{\rm loc}\gt \frac12+\frac{63}{10g}
```

on every such YES input, then $\mathrm P=\mathrm{NP}$. The hypotheses concern YES inputs alone.

**Proof.** For a party set $S$, let $`p_S`$ be the pad coordinates it owns. Define

```math
m_{\rm block}(S)=\mathbb E_{j,z,p_S}\sum_t
       \Pr[b_{j,z}(p)=t\mid j,z,p_S]^2 .
```

This is the probability that two independent completions of the same retained pad bits give identical vectors. For fixed $j,z,t$, put $`f_t(p)=\mathbf 1[b_{j,z}(p)=t]`$. Conditional averaging removes Walsh characters that use a coordinate outside $S$. By Parseval, $`m_{\rm block}(S)`$ is the sum over characters supported on parties in $S$ of the public weights $`\nu^{-1}\mathbb E_z\sum_t|\widehat f_t(\alpha)|^2`$ for each $(j,\alpha)$. The weights sum to one, since each pad produces exactly one vector. Only the vector patterns actually attained at trial pads need be enumerated.

The key hybrid in the proof of Lemma 9.11 applies to Boolean tests before the secret-sharing privacy step. On its simultaneous good-key event, a circuit description at this cap has a common set $B$ of weight at most $3W/10$. For a test using that description, replacing the real pad outside $B$ by uniform coordinates costs at most $1/g$ in acceptance probability. For a public test with a local party mask, replacing the retained pad bits by uniform ones costs at most $1/g$. The same bound applies to dyadic scores in $`[0,1]`$ by averaging threshold tests. [Hirahara, proof of Lemma 8.3, Eq. (12)](https://eccc.weizmann.ac.il/report/2022/119/download/)

For large inputs the good-key event has probability $1-o(1)$, so it intersects the successful exact YES draws. Fix a draw in the intersection. Test whether the trial vector equals the vector obtained by running the small circuit at **all** addresses for $j,z$. The test stores the circuit description once. It reads only the current pad bits. Its real acceptance probability is one. After randomizing outside $B$, its acceptance for fixed $`j,z,p_B`$ is at most the conditional probability of the most likely vector given those data. The latter maximum is a publicly computable dyadic score once the local mask of $B$ is supplied. The two hybrid bounds therefore give a mean modal probability of at least $1-2/g$ on uniform pads. The sum of squares of the conditional probabilities is at least the square of their maximum. Jensen's inequality gives $`m_{\rm block}(B)\ge(1-2/g)^2\ge1-4/g`$ for large inputs.

Compute a set $S$ minimizing $`1-m_{\rm block}(S)+6w(S)/(gW)`$. The network of Eq. (9.19) applies directly to the vector weights above. Each support node receives its Fourier weight from the source, sends edges of capacity two to the parties it uses, and each party sends its normalized weight penalty to the sink. A minimum cut costs at most one. Substitution of $B$ bounds its value on YES by $29/(5g)$. Consequently $w(S)\le29W/30$ and $`1-m_{\rm block}(S)\le29/(5g)`$.

Replace the true vector in the optimal decoder by its conditional mode given $`j,z,p_S`$. Its error from this substitution is at most $`1-m_{\rm block}(S)`$, since a distribution's largest atom is at least the sum of its squared atom probabilities. The ciphertext $c$ is uniform and independent of $v$. With $c$ known, observing $`p_S`$ is equivalent to observing $`v_S`$. On a formula unauthorized for $S$, these shares have the same distribution for both secrets. Writing $p(S)$ for the fraction of formulas satisfied by $S$, we obtain

```math
A_{\rm loc}\le\frac12+\frac{p(S)}2+1-m_{\rm block}(S).
```

The strict hypothesis implies $`p(S)\gt 1/g`$. Accept exactly when the computed set passes the actual weight and satisfaction checks. Every sufficiently large YES input passes, and the NO promise excludes every false acceptance. The checks and the cut are deterministic polynomial-time computations on public data. This proves the theorem.

**Example.** Use a single accepting term with two parties. Write $v=(a,b)$, let the secret be $a\oplus b$, and index pad bits by $`p_0,p_1`$. Pack a valid record into $`(h,t)=(a,a\oplus b\oplus p_a)`$. At any fixed pad this is bijective. At address $(h,t)$, the label is $`t\oplus p_h`$. The ciphertext and one fixed label leave the other pad bit fair, giving success exactly $1/2$. The complete vector reveals both pad bits, so the ciphertext and the vector recover the secret exactly. Each individual label's pad spectrum is supported on a single unauthorized party.

The theorem constrains rules that retain a locally recoverable relation to the original secret. If the ideal vectors lose this relation, the exact circuit complexity of the emitted table remains a separate question. Fixed-perturbation and cutoff results, §4

<a id="rev5--completion-roadmap"></a>


<a id="rev5--what-a-total-table-construction-must-prove"></a>

##### What a total-table construction must prove

On the original addresses, agreement above $`A_*(g)`$ on a small YES table already gives the one-sided test in Corollary 9.9. Corollary 9.7 treats the separate case in which that agreement is required only on NO. On publicly compressed addresses, even weak YES agreement can give a deterministic test. For the same encrypted-record source and cap, (9.14) and (9.15) specify when enough term mass can be recovered. A locally pad-dependent packing can have $a=0$ even with exact cheap labels. Proposition 9.12 gives a certificate when its two public cut inequalities hold. The whole-vector test also yields a deterministic certificate when the compact labels and original ciphertext give ideal-pad recovery above $1/2+63/(10g)$ under the exact small-circuit YES hypothesis. A total-table reduction still needs a whole-table YES circuit and an unrestricted NO lower bound at a common cutoff. [Whole-vector test](#rev5--private-pad-blocks)

| Order | Deliverable | Test |
|---|---|---|
| 1 | Specify the source, row encoding, sampling distribution and computable cutoff $h$. | State which inputs the map uses and how valid records populate its addresses. For a public map of the Chapter 9 records, evaluate $\bar K$ or the overlap with uniform in (9.15). |
| 2 | Construct the YES circuit for the full table. | Prove its size on every address, including invalid codes and padding. At this cap a public fixed slice giving weak agreement above $`A_*(g)`$ on the original records already yields Corollary 9.9. |
| 3 | Establish NO soundness at the same cutoff. | Prove $`C(T)\gt h`$ against unrestricted binary circuits. A changed sampler or record layout needs its own proof of any claimed correlation gap. |
| 4 | Prove a randomized many-one reduction. | Write one polynomial-length truth table and one cutoff in polynomial time, with bounded error on every source input. |
| 5 | Prove a deterministic many-one reduction. | Supply soundness on every NO input and YES completeness with a deterministic polynomial-time writer. Account for the cost of any computation replacing the random keys. |

For the original records, Proposition 9.8 gives an explicit decoder when the key-generation seed is short. If a deterministic writer uses a new gate lower bound, the relevant quantity is the ordinary circuit cost of computing the table. [Short key seeds](page-3.md#rev5--short-key-seeds)


<a id="rev5--when-to-revisit-the-alternatives"></a>

##### When to revisit the alternatives

| Route | Existing result | Theorem that would change its standing |
|---|---|---|
| Public compression of encrypted shares | A bijection on the sampled valid ciphertexts and a small YES table with fixed positive prediction advantage together imply $\mathrm P=\mathrm{NP}$. | A changed encoding with a whole-table YES circuit and an ordinary NO lower bound, accounting for its dependence on the keys and the bounds (9.14)–(9.16). |
| Local private-pad compression | Exact small YES labels force a cheap public cut. The whole-vector test also covers information distributed across several compact addresses. | For SAT search, construct a sampler satisfying (9.21) on every YES. For ordinary MCSP, prove NO circuit hardness at the same cap and account for ideal-pad decoding from all compact labels. |
| Direct SAT certificate search | Proposition 9.15 gives a polynomial-time verified search under an explicit degree condition. Proposition 9.14 gives a deterministic enumeration bound for the short-transcript procedure. | Establish coverage and weight on every YES input for a specified uniform procedure, including inputs outside the known degree condition. |
| Polynomial–Hadamard graphs | The paired tables admit a fixed low-cost correction at each order. The control-bit variant has an exact cutoff iff $\mathrm P=\mathrm{NP}$. | For the original writer, find a polynomial-time label-dependent cutoff with a one-gate separation, or rule it out. Computing the signed change in minimum size on the paired instances would turn any such cutoff into a SAT algorithm. |
| Polynomial masks of fixed degree | Consecutive block labels give an affine-mask circuit of size $r^{2+o(1)}$ and higher-degree circuits with exponents $2/3$, $9/11$ and $7/8$ at degrees two through four. | Find a writer or cutoff that survives these NO circuits. Any restriction of the source domain needs its own hardness proof. |
| Ilango’s records | A total-table oracle reduction and a NO test for cheap ordinary forward replacements | A fully charged ordinary YES implementation and a NO argument that survives removal of the oracle |
| Hirahara–Ilango | Conditional ordinary-MCSP hardness under deterministic quasipolynomial-time nonadaptive reductions. For arbitrary query lists a selector can cost nearly the sum of individual budgets. | Construct a polynomial-size query set that hits a hard query on every NO, prove the actual YES query lists share an affordable joint computation, and discharge the assumptions. |
| Exact synthesis | The cubic pair has common size in $`[25,84]`$. The eight-data-input De Morgan multiplexer has size in $`[18,21]`$. | Close either finite interval using the corresponding gate model. A result for an NP-hard family would additionally need uniform constructions and bounds at unbounded sizes. |

Hirahara and Ilango use three assumptions concerning subexponentially secure noninteractive witness-indistinguishable proofs for SAT, an almost-everywhere nondeterministic circuit lower bound for coNP, and a near-Shannon circuit lower bound for $\mathrm{P}^{\mathrm{NP}}/\mathrm{poly}$. Their reduction permits multiple nonadaptive queries. The random-oracle theorem has another resource model. Hirahara’s partial-MCSP theorem still supplies a source with an unconditional NO guarantee. Theorem 9.6 identifies the exact YES-completion step that would require solving an NP-hard promise with one-sided randomized error. [Hirahara and Ilango](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf) · [Ilango](https://eccc.weizmann.ac.il/report/2023/165/revision/1/download/)

<a id="rev5--verification"></a>


<a id="rev5--10-verification-record-and-open-questions"></a>

#### 10. Verification record and open questions


<a id="rev5--what-was-checked-for-this-edition"></a>

##### What was checked for this edition

The 84-gate cubic witness can be checked on every input of both tables. The 344,511-gate witness is covered on all inputs by the polynomial identity in Chapter 4 and was also sampled at the addresses below. The encrypted-record checks exercise the predictor, the coupling and the public Fourier weights on a finite model. Lemma 9.4 uses list decoding and joint key incompressibility. The deterministic implication in Theorem 9.10 also uses the public-test hybrid and the term-mass recovery bound. The four-party experiment below checks the private-pad cut and the certificate inequalities on fully enumerated finite examples.

| Check | Scope | Outcome |
|---|---|---|
| Explicit quadratic NO circuit at 64 vertices | Counted the specified binary gates and compared 2,250 chosen addresses, including invalid seeds, with a separate evaluator | 344,511 gates against a 345,770 cutoff. Every sampled row agreed, including 606 positive rows. The identity covers all $2^{57}$ addresses. |
| Whole-interval quadratic method | 212 seeds and parameter choices at orders 256, 1,024, 4,096, 16,384 and 65,536, covering 91,232 index decisions | The retained sets and their weighted binary-field sums agreed with direct evaluation. |
| Quadratic congruences | 8,640 comparisons over all moduli from 1 to 192 | Expanding the reported classes gave each root once. |
| Higher-degree roots and block selection | 46,620 prime-power tests at degrees one through four. Another 640 selectors examined 25,238 positions. | The modular root sets agreed exactly. The block algorithm retained the correct 3,616 positions. |
| Two NO graphs at 48 vertices | Per graph, 221,184 one-hot field comparisons, 760 packed Boolean rows, including 112 invalid rows, and 34,992 flag checks | The $`K_4`$ copies and the diamond necklace used 448,244 and 448,262 gates respectively at a common 449,429 cutoff. Both agreed throughout. |
| Port signatures and square-root padding | Exhaustive port-boundary optima and padded examples of orders 3,976 and 4,096, covering 24,216 coefficients and seven field points per graph | The signatures were $(3,3,3,2)$ and $(5,5,5,4)$. The two examples had covers 2,052 and 2,112 against budgets 2,051 and 2,112 respectively. |
| Anonymous circuit descriptions | Compared with labelled enumeration of three-essential-variable functions at gate caps two and three | Both methods gave the same sets of 114 and 194 functions respectively. |
| Original cubic tables | Evaluated the 84-gate, 45-nonlinear-gate witness on both 16,384-row tables. Replayed the v43 terminal-pair and first-gate checks. | Zero mismatches in 32,768 comparisons. The v43 tests excluded two terminal pairs and 246 of 364 nonlinear first-gate signatures per table at 25 gates. The later folds and selector extend the latter count below. |
| Paired square-root graphs and their correction | Used a pair of 384-vertex cubic cores with independence numbers 162 and 161, then 50 positive and 103 neutral blocks and double subdivision. Compared all 19,224 coefficients at final order 6,408. | At the common excess threshold 80, the two excesses are 80 and 81. Exactly the coefficients of $X^0,X^3,X^6,X^9$ differ, with XOR values $7,7,3,3$. |
| Nonlinear first-gate folds and selector checks | Tested the 118 nonlinear signatures left by the 246 earlier exclusions, transferring the bounds by the known wire swap and replaying the exclusions on the other table. | The deeper fold excludes 20, the selector excludes 12 and they share 11. Their union adds 21 exclusions, for 267 of 364 per table. |
| Four-data multiplexer and its five-input cofactor, De Morgan basis | Replayed the companion’s verifier. It checked the witnesses on 64 and 32 input assignments and enumerated 180, 7,200 and 238,140 live wirings of sizes four through six with all gate polarities. | Both witnesses agreed on every input. There were zero cofactor matches at those sizes. The five-input conjunction positive control passed. |
| Continued-fraction affine compiler against direct modular evaluation | 18,084 cases, 1,149,176 index comparisons | Exact agreement |
| End-to-end affine graph evaluator on connected 48-, 64- and 80-vertex necklaces | 3,300 addresses including 357 invalid seeds | Both evaluators gave the same field value throughout, with 616 positive Boolean rows |
| Translated integer lattices and lifted modular inequalities at degrees 2, 3 and 4 | 506 blocks, 1,645 index comparisons | Exact agreement, including multiplicities |
| Flipping a single leaf of the copied binary equality constraint | 512 valid plaintexts, 8,192 flips | Every flipped plaintext was invalid for both secrets |
| XOR/XNOR first gate in a hypothetical 25-gate circuit | 182 directed choices on each complete 14-input table | Sheared-table lower bound 25 in 132 directions and 24 in 50. On 66 unordered pairs both primary inputs must have another consumer. |
| Both parity restrictions on every unordered pair | 182 restrictions on each 14-input table. Each restricted table uses the first-branch and depth-two derivative tests. | The larger certified bound was 24 on one pair, 23 on 59, 22 on 26 and 21 on five. The excluded pair was $(12,13)$ on both tables. |
| Four-seed mean profiles for $A\lor(B\land C)$ | All $5^8=390{,}625$ profiles on three plaintext bits. Mark at a change strictly above $1/4$. | All 625 exact profiles marked an authorized set. Among 8,925 profiles with an unauthorized marked set, the greatest agreement was $3/4$. |
| Single-bit predictor identity (9.7) | All 4,096 choices of a pad-bit function and two response functions on four seeds | Every predictor’s success matched $1/2$ plus half the absolute mean difference. |
| Public compression of $A\lor(B\land C)$ onto four addresses | All 576 pairs of bijections on the two translates, with 4,608 shift identities and 4,608 party-subset projections | Only $A$ and $B\oplus C$ carried Fourier mass. The mass on $A$ was $0,1/2,1$ on 96, 384 and 96 maps respectively. |
| Arbitrary maps of the same three input bits to one bit | All 256 maps, including constant maps, over 2,048 map/party-subset pairs | Exact rational checks verified the projected Fourier mass, its Cauchy–Schwarz bound, and the total-variation clipping bound used in (9.15). |
| Private-pad packings for $(A\land B)\lor(C\land D)$ | 2,048 record evaluations and 2,048 Walsh coefficients. For 256 mixtures, compared a flow computation with 4,096 subset costs. | All 112 packings meeting Proposition 9.12’s sufficient inequalities returned a verified certificate. Direct verification passed on 207 packings in total. |
| Degree-one lift and progression membership | 318,024 parameter tuples and 1,141,244 index-membership comparisons | Every computed progression union agreed with direct modular evaluation. |

The earlier local rewrite search around the 84-gate witness, the general grouped-marker theorem and the one-bit approximation guarantee have different evidence. The rewrite counts in Chapter 7 are the companion's reported finite search. The latter two results use mathematical arguments. The one-bit upper bound inherits the published cubic Max Cut analysis, including its numerical optimization. The higher-degree mask bounds use lattice reduction, congruences and circuit simulation. The linear-denominator improvement also fixes factoring tapes that work for every integer in the required range. The bound concerns existence of exact circuits on the specified labellings. Running their arithmetic on finitely many inputs checks the implementation of the identities. v43 report · 64-vertex gate checker · Quadratic and label companion · Sketch and cubic benchmark companion

The copied-DNF experiment checks that changing one active leaf makes the example invalid for either secret. The four-seed census tests the share-bit extraction on the original type of address. Their asymptotic counterparts use Lemmas 9.1 and 9.4. The affine-mask membership comparisons test the arithmetic identity, while the upper bounds in §4.5 also use the bit complexity of the arithmetic routines. Completion note, §§5, 7 and 8

<a id="rev5--benchmark-replay"></a>


<a id="rev5--reproducing-the-affine-first-gate-checks"></a>

##### Reproducing the affine first-gate checks

Extract the benchmark archive and run the following Python code in the directory containing the two truth tables and the certificate module. It checks each orientation separately and then pairs the two orientations for each unordered input pair. Benchmark archive

```python
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

from terminal_certificate import full_support, partition_savings, possible_final


def shear(f, n, i, j):
    all_bits = (1 << (1 << n)) - 1
    stride = 1 << i
    x_i_zero = all_bits // ((1 << stride) + 1)
    flipped = ((f & x_i_zero) << stride) | ((f >> stride) & x_i_zero)
    x_j_zero = all_bits // ((1 << (1 << j)) + 1)
    return (f & x_j_zero) | (flipped & ~x_j_zero)


for name in ("nine", "ten"):
    rows = Path(name + "_cover_cubic_table.txt").read_text().strip()
    f = int(rows[::-1], 2)
    bounds = {}
    for i, j in permutations(range(14), 2):
        t = shear(f, 14, i, j)
        assert full_support(t, 14)
        savings, _ = partition_savings(t, 14)
        floor = max(13, 26 - savings)
        bounds[i, j] = floor + int(not possible_final(t, 14, floor, 1))
    both = sum(min(bounds[i, j], bounds[j, i]) >= 25
               for i, j in combinations(range(14), 2))
    assert Counter(bounds.values()) == {25: 132, 24: 50} and both == 66
    print(name, both)
```

The following replay uses the same certificate module. It imposes both possible parities on every input pair and reproduces the distribution in (7.1).

```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from terminal_certificate import cofactor, full_support, partition_savings, possible_final


def diagonal_table(f, i, j, parity):
    """Impose x_i = x_j XOR parity and delete input i, where i < j."""
    low, high = (cofactor(f, i, bit) for bit in (0, 1))
    if parity:
        low, high = high, low
    all_rows = (1 << (1 << 13)) - 1
    stride = 1 << (j - 1)             # j moves down one place after deleting i
    j_zero = all_rows // ((1 << stride) + 1)
    return (low & j_zero) | (high & (all_rows ^ j_zero))


def certified_floor(t, arity):
    for i in reversed(range(arity)):
        low, high = (cofactor(t, i, bit) for bit in (0, 1))
        if low == high:
            t, arity = low, arity - 1
    savings, _ = partition_savings(t, arity)
    cap = max(arity - 1, 2 * arity - 2 - savings)
    while not possible_final(t, arity, cap, 2):
        cap += 1
    return cap


for name in ("nine", "ten"):
    rows = Path(name + "_cover_cubic_table.txt").read_text().strip()
    f = int(rows[::-1], 2)
    mode = diagonal_table(f, 12, 13, 0)
    assert full_support(mode, 13) and partition_savings(mode, 13)[0] == 1
    assert [len(possible_final(mode, 13, 23, d)) for d in (0, 1, 2)] == [4, 2, 0]
    floors = {
        (i, j): max(certified_floor(diagonal_table(f, i, j, c), 13) for c in (0, 1))
        for i, j in combinations(range(14), 2)
    }
    assert Counter(floors.values()) == {24: 1, 23: 59, 22: 26, 21: 5}
    assert [pair for pair, floor in floors.items() if floor >= 24] == [(12, 13)]
```

<a id="rev5--nonlinear-fold-replay"></a>

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 3](page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 4 of 5 · [Page 5 →](page-5.md)

<!-- navigation:end -->
