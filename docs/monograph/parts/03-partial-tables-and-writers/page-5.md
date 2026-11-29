<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 4](page-4.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 5 of 7 · [Page 6 →](page-6.md)

# Part 3. Partial tables, total writers and unrestricted sharing

<!-- navigation:end -->

<a id="writers-scalarpayloads"></a>

### 3.16  Indexing hard payloads with a single circuit

Write $C$ for unrestricted fan-in-two Boolean circuit complexity with free constants and negations. Multi-output circuits can name any computed wire and give each output its own polarity. The following results compare that model with a scalar table $`F(a,u)=f_a(u)`$.


<a id="writers-scalarpayloads--an-exact-scalar-cost"></a>

#### An exact scalar cost

Let $h$ have $d$ payload bits. Appending a fresh bit $z$ and replacing an essential bit $`u_i`$ by $`u_i\oplus z`$ increases $C(h)$ by exactly one. The upper bound inserts one XOR before the original circuit. For the lower bound, setting $z=0$ recovers $h$. Since $z$ is essential, and the zero cofactor is nonconstant, a gate must read $z$. Upon fixing it, that gate is constant or unary. Absorbing its value or polarity into subsequent gates removes it. Existing payload coordinates stay essential whenever they were essential before the substitution, by restricting the newest tag to zero.

After $r$ substitutions of this kind the increase is exactly $r$, even when some chosen coordinates repeat. In particular, if every input of $h$ is essential, the selector of its $N=2^d$ translates satisfies

```math
C\big((t,u)\mapsto h(u\oplus t)\big)=C(h)+d .
```

This is an unrestricted lower and upper bound for the scalar circuit. The Lean proof includes a more general gate-elimination statement for either nonconstant cofactor of an essential last input.


<a id="writers-scalarpayloads--an-exponential-number-of-distinct-functions-with-one-short-selector"></a>

#### An exponential number of distinct functions with one short selector

Partition the first $2\lfloor d/2\rfloor$ coordinates into pairs. A tag selects a swap within each chosen pair and then an arbitrary translation of the $d$ bits. These operations form a group of $M=2^{d+\lfloor d/2\rfloor}$ different signed coordinate permutations. All functions $`f_a=h\circ a`$ have exactly $C(h)$ gates because each transform and its inverse are signed projections. Their canonical scalar selector uses at most

```math
C(h)+d+4\lfloor d/2\rfloor
```

gates. A controlled swap of bits $b,c$ uses four gates. Compute $v=(b\oplus c)\land s$ once, then output $b\oplus v,c\oplus v$. Apply the translations with one XOR per bit and run $h$ once.

These functions can have simultaneously hard pairwise differences. Take $h$ uniformly random. For two different transformations $a,b$, the map $h\mapsto h\circ a\oplus h\circ b$ is linear over truth-table bits. Its kernel consists of functions constant on the cycles of $b\circ a^{-1}$, so its rank is $N$ minus the cycle count. A nonidentity signed coordinate permutation in this group fixes at most $N/2$ words. Either it flips a fixed coordinate, giving no fixed points, or at least one genuine coordinate permutation imposes a nontrivial affine equality. Thus the cycle count is at most $3N/4$, and the difference is uniform on a space of at least $N/4$ bits of dimension.

At $s=\lfloor N/(64d)\rfloor$, the standard gate-list count is at most $2^{N/8}$ for sufficiently large $d$. The probability that any of the fewer than $M^2$ pairwise differences costs at most $s$ is therefore at most $2^{3d-N/8}$. The probability that $h$ itself costs at most $s$ is at most $2^{-7N/8}$. On the joint good event, every individual function and every pairwise difference costs more than $s$. In particular no two outputs agree even up to polarity. Each of the $M$ outputs must then be a different gate wire, so their joint complexity is at least $M$.

The elementary upper bound $C(h)=O(Nd)$ follows from its explicit DNF. The joint-to-canonical-scalar cost ratio is therefore at least $\Omega(\sqrt N/d)$, while the complete selector has $MN\le N^{5/2}$ rows. This family keeps both the indexing width and the payload width logarithmic in its explicit length.


<a id="writers-scalarpayloads--a-lower-bound-for-unrestricted-scalar-circuits-after-relabeling"></a>

#### A lower bound for unrestricted scalar circuits after relabeling

Fix any $M$ distinct functions, with $M$ a power of two. Every permutation of their binary index gives a different scalar table. For $`Q=d+\log_2 M`$ input bits, at most

```math
B(Q,s)=(s+1)\,2(Q+s+1)\,[16(Q+s)^2]^s
```

of the $M!$ indexings can have scalar complexity at most $s$. This conclusion counts all unrestricted circuits. The joint multi-output complexity is exactly the same for every one of those indexings, since permutation merely changes the chosen output wires. For a uniformly random indexing and sufficiently small fixed $`c\gt 0`$,

```math
\Pr[C(F)\le cM]\le 2^{-\Omega(M\log M)} .
```

Indeed, $`\log_2(M!)\ge(M/2)\log_2(M/2)`$ while $`\log_2 B(Q,cM)\le(2c+o(1))M\log_2 M`$ in the signed-permutation family above. The explicitly canonical ordering and the overwhelming majority of random orderings thus have a polynomial scalar complexity gap with identical joint minima and identical lists of component functions. This gap distinguishes a promise on their indexings. Set Cover does not distinguish these indexings.

A fully explicit small example uses $d=4$ and $`h(u)=u_0\land(u_2\lor(u_1\land u_3))`$. It has 3 gates, and every input is essential. The 64 signed-pair transformations above yield 64 distinct functions, each of weight five among 16 data addresses. They are all nontrivial and no complementary pair occurs. The joint minimum is at least 64, and the canonical scalar selector uses at most 15 gates. The exact integer inequality $100000B(10,20)\lt 151\cdot64!$ shows that fewer than $`0.151\%`$ of the orderings permit a scalar circuit of at most 20 gates.


<a id="writers-scalarpayloads--application-to-the-masked-set-cover-trace"></a>

#### Application to the masked Set Cover trace

Consider the distinct-payload version of the masked trace. For the element address $j$ of width $p\le d$, let $e(j)$ pad its address by zeros and put $`h_j(u)=h(u\oplus e(j))`$. Use a power-of-two universe to avoid duplicate element codes. As before, $B(a,j,u)$ selects a named trace wire, and an added control $c$ requests $`h_j(u)`$ on its one branch. The preceding counting argument with translations alone gives a common $h$ for which every $`h_j`$ and every $`h_j\oplus h_k`$ costs more than the universe size, by choosing $N=\Theta(n\log n)$ with a sufficiently large constant. For translations a nonzero difference has rank exactly $N/2$. The joint cost increment from the masked-trace identity is $\tau-1$, where $\tau$ is minimum cover size.

The scalar increment still obeys

```math
0\le C(B^+)-C(B)\le |a|+3p .
```

Choose any nonempty set, any $`j_0`$ in it, and its final gate address $`a_0`$. At those fixed addresses $`B(a_0,j_0,v)=h(v\oplus e(j_0))`$. On the one branch, route the gate and element addresses to $`a_0,j_0`$, and use $`u'=u\oplus e(j)\oplus e(j_0)`$. On the zero branch pass every bit through. Conditional clamping of the gate and element addresses costs $|a|+p$ gates. Each of the $p$ affected data bits costs two gates, one controlled signed $`j`$-bit and one XOR into $u$. A single copy of an optimal circuit for $B$ handles both branches. Restricting $c$ to zero gives the lower inequality. This applies to arbitrary gate numbering and an arbitrary incidence relation. For singleton sets the difference between the joint increment $n-1$ and the scalar bound is linear. Distinct payloads and hard pairwise differences therefore do not ensure that the scalar mode pays for a cover.


<a id="writers-scalarpayloads--a-sufficient-condition-for-a-scalar-lower-bound"></a>

#### A sufficient condition for a scalar lower bound

One way to certify a lower bound on a selector is to design common probe addresses. If a public signed projection $\sigma$ exposes a marker $`g_i(x)=f_i(\sigma(x))`$ on every component, then for every assignment $i=\pi(a)$,

```math
C\big((a,u)\mapsto f_{\pi(a)}(u)\big)
\ \ge\ C\big((a,x)\mapsto g_{\pi(a)}(x)\big).
```

This holds for unrestricted circuits by substituting $\sigma$ in the payload wires at zero gate cost. For example, reserve a marker branch exposing a requested bit of a routing label $i$, and use a separate branch for the hard payload. The scalar input accessing that marker computes the indexed routing bit. The random-order theorem gives an actual unrestricted lower bound when the labeling itself carries enough independent information. The corresponding positive reduction from Set Cover would require a witness-independent construction of the markers whose scalar cost is low on YES and high on NO. None of the group-action examples gives this implication.

The evaluation-function reduction of Ilango, Loff and Oliveira names gate outputs simultaneously. Their definition allows arbitrary binary output length written explicitly, and the known hard construction has exponentially many output coordinates in the arity. A Boolean selector instead accepts the coordinate as additional input bits. The results above quantify two ways its cost depends on how those coordinates are addressed. [Ilango, Loff and Oliveira, CCC 2020, §4](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2020.22) · [Huang, Ilango and Ren, STOC 2023, discussion of Theorem 1.4](https://eccc.weizmann.ac.il/report/2023/046/download/) · [Lu, Mazor, Oliveira and Pass, §4.2](https://eccc.weizmann.ac.il/report/2024/146/download/)


<a id="writers-scalarpayloads--verification"></a>

#### Verification

The Lean 4.36.0 modules `XorSelector.lean` and `ScalarIndex.lean` check against the round-two project, including its signed-projection circuit compiler. They formalize the exact XOR substitution law, the generic charged cofactor, joint invariance, distinct-output floor, scalar indexing count, and marker lower bound. The random signed-permutation rank analysis and its masked-trace application above are paper arguments. The script `check_scalar_index.py` verifies the 64-output example with exact integers and exhausts 30,720 differential truth tables for the three-data-bit group.

<a id="writers-rowchoice"></a>

### 3.17  Ordinary circuit lower bounds for legal row choices

A Set Cover instance can specify a polynomial-size family of total scalar tables implicitly by listing the allowed bit strings in each row. A small cover gives at least one cheap scalar table. On a NO instance, a counting argument rules out every cheap scalar circuit for every allowed table, even with errors in each row. The missing requirement for ordinary MCSP is to write one table with the YES guarantee.


<a id="writers-rowchoice--the-reduction-with-random-labels"></a>

#### The reduction with random labels

Take a coverable universe of $n\ge1$ elements and $m\ge1$ sets $`S_i`$, with $1\le k\le n$. Use the promise $\tau\le k$ or $\tau\ge1024k$, where $\tau$ is minimum cover size. Such a fixed gap is NP-hard on sufficiently large instances by the logarithmic Set Cover inapproximability theorem. Finitely many small source lengths can be decided directly. [Dinur and Steurer, STOC 2014](https://www.dsteurer.org/paper/productgames.pdf)

Let $`p=\lceil\log_2 n\rceil`$. Choose $L=2^d$ to be the smallest power of two at least $(n+m+2)^2$. Independently draw $m$ uniform $`L`$-bit labels $`\ell_i`$, one for each set. Treat each label as a Boolean truth table on $d$ bits. An allowed scalar table $T(j,u)$, with $p+d$ inputs, must give at element $j$ one entire label of an incident set. A weakened condition allows Hamming distance at most $L/8$ from that label, separately for each original element. Spare element codes may repeat the first element. All records, legal-row lists, and any selected scalar table have polynomial explicit length.

**YES upper bound.** Choose a cover of size at most $k$. Assign each element to one selected incident set. All $2^p$ primary-address minterms of $j$ can be computed with fewer than $2\cdot2^p$ gates by sharing the binary prefix tree. Form the selected classes by ORing their minterms, at most $2^p$ more gates. Compute the at most $k$ selected payload functions on the same $d$ inputs. One final masked OR uses at most $2k$ gates.

For sufficiently large $d$, every $`d`$-input function costs at most $20L/d$ gates. To see this, take $`a=\lfloor\log_2 d\rfloor-1`$ low address bits and precompute every Boolean function on them. At each dimension, combine previously computed functions in all pairs by a three-gate selector on its new bit. The number of gates at this stage is $O(2^{2^a})=O(\sqrt L)$. Generate the minterms of the remaining $d-a$ bits with at most $2\cdot2^{d-a}$ gates, then combine each high minterm with its precomputed low function and OR the results in at most $2\cdot2^{d-a}$ gates. Since $`2^a\gt d/4`$, the total is at most $16L/d+O(\sqrt L)$. Thus an exactly legal YES table exists within the cutoff

```math
s=24 k\lceil L/d\rceil
```

for every dictionary draw and all sufficiently large input lengths.


<a id="writers-rowchoice--an-unrestricted-no-lower-bound"></a>

#### An unrestricted NO lower bound

For any fixed scalar truth table $T$, define the candidate sets

```math
H_T=\{\,i:\exists j\in S_i,\ d_H(T(j,\cdot),\ell_i)\le L/8\,\}.
```

Every per-row approximately legal $T$ makes $`H_T`$ a cover. The candidate sets can be computed directly from the table and the dictionary. Write $`V=\sum_{a=0}^{\lfloor L/8\rfloor}\binom La`$. For fixed $T$, event $`i\in H_T`$ depends only on $`\ell_i`$, and its probability is at most $nV/2^L$. Thus for every positive $t$,

```math
\Pr\big[\exists T:\ C(T)\le s,\ |H_T|\ge t\big]
\ \le\ B(p+d,s)\binom mt\left(nV/2^L\right)^t,
```

where $`B(Q,s)=(s+1)2(Q+s+1)[16(Q+s)^2]^s`$. The inequality holds for unrestricted binary circuits even when their descriptions depend on the realized dictionary. The union bound ranges over all candidate circuits before sampling. It neither assumes distinct labels nor conditions on their being distinct. Setting $V=1$ treats exact matching.

For $t=1024k$, the right-hand side is exponentially small. For large $d$, $s\le25kL/d$, and $p+d+s\le2^{2d}$, since $k\le n\le\sqrt L$. It follows that $`\log_2 B(p+d,s)\le110kL`$. The binomial theorem with weight $1/4$ gives $V\le 4^{L/8}(5/4)^L\le2^{0.6L}$, using $(5/4)^{20}\lt 2^7$. Since $`\log_2 n+\log_2 m=o(L)`$, the complete bound is at most $2^{-250kL}$ for sufficiently large inputs. If $`t\gt m`$, the event is empty.

Every NO instance requires at least $t$ sets to cover its universe. On the complement of the event above, **every** approximately legal scalar table has $`C(T)\gt s`$. This gives an unconditional randomized polynomial-time many-one reduction to minimization over explicitly listed row choices. The input describes a relation between the element and its admissible payloads. A gate-minimizing witness for it is an ordinary single-output circuit on the element address and the payload bit address. In the multi-valued formulation discussed by Huang, Ilango and Ren, a circuit instead outputs a valid word for each input. [Huang, Ilango and Ren, STOC 2023, §2.3](https://hanlin-ren.github.io/files/pdf/stoc23_NP-hardness-of-meta-complexity.pdf)


<a id="writers-rowchoice--what-would-complete-the-ordinary-query"></a>

#### What would complete the ordinary query

Suppose a polynomial-time randomized writer, given the source instance and labels drawn as above, emits a per-row approximately legal table of cost at most $s$ with probability at least $2/3$ on every YES instance. Collate all indices in $`H_T`$ and accept the source if they form a cover of size less than $1024k$. Both checks take polynomial time using the explicit incidence list and output bits. NO instances never pass. On YES, the accounting bound above holds simultaneously for all cheap tables, so the check passes with probability at least $2/3-2^{-250kL}$ for sufficiently large inputs. Thus such a writer implies $\mathrm{NP}=\mathrm{RP}$.

Conversely, under $\mathrm{NP}=\mathrm{RP}$ one can find a size-$`k`$ cover on YES instances by search-to-decision with amplification and direct verification. Fill each row from that cover. On failed searches select an arbitrary incident label per row, which is possible on every coverable input. This gives the specified writer and makes the reduction output one ordinary table. The equivalence concerns this construction with its per-row matching requirement.


<a id="writers-rowchoice--verification"></a>

#### Verification

The Lean 4.36.0 module `RowChoice.lean` proves the product counting inequality for independent dictionary positions, allowing a different accepted subset of the label alphabet for every set and scalar circuit. Its `any_cheap_matches` theorem takes a union over the repository's complete finite list of ordinary MCSP YES functions. Taking the alphabet to be the $`L`$-bit words and the local acceptance bound to be $nV$ gives the displayed count. The theorem `legal_implies_cover_floor` verifies that matching sets cover every element of a legal table. The explicit upper circuit and asymptotic parameter estimates are paper proofs. Running `python check_row_choice.py` exhausts 40,960 dictionary/circuit pairs on an overlapping set system. For two disjoint singleton sets and four-bit labels, exactly 8 of the 256 dictionaries admit a zero-gate scalar table, meeting the singleton-specific counting bound.

<a id="writers-lengthadvice"></a>

### 3.18  One dictionary for every incidence pattern

Use the notation of `RowChoice.md`: there are n elements, m sets, an L-bit label per set, a budget s = 24k ceil(L/d) where d = log₂ L, and the cover promise uses t = 1024k. Write V for the size of a radius-floor(L/8) Hamming ball. All statements about the displayed constants hold for sufficiently large parameters, as in the base argument.


<a id="writers-lengthadvice--a-common-length-dependent-choice"></a>

#### A common length-dependent choice

For each fixed scalar Boolean table T, put

    H*(T) = { i : some original element row T(j,·) is within L/8 of label i }.

This definition ignores incidence. Each event for an i depends only on label i and has probability at most nV/2^L. If the labels form a t-wise independent uniform family, every specified t distinct events have the same joint upper bound as for fully independent labels. A union bound over t-element subsets and circuits therefore gives

    Pr[there exists T with C(T) ≤ s and |H*(T)| ≥ t]
       ≤ B(ceil(log₂ n)+d,s) binom(m,t) (nV/2^L)^t ≤ 2^(−250kL).

For t>m the event is empty. Any dictionary outside this event is good for *every* incidence relation on these labeled elements and sets, at the same n,m,k. Indeed, the incident matching indices of any approximately legal table cover all elements and lie inside H*(T). On NO their number is at least t, which is impossible at the cutoff. On YES the earlier circuit upper bound holds for every dictionary. No union over incidence matrices or orderings is needed.

One can sample using min(t,m)L independent bits. For t≤m, identify an L-bit label with an element of the field of 2^L elements, give the m indices distinct field elements, and evaluate a random polynomial of degree at most t−1 on them. Vandermonde interpolation gives the required independence. For t>m sample the labels directly. Construct the field deterministically in time polynomial in L as follows. Its degree L is a power of two. Start with F₂ and a=1 of absolute trace one. In F of characteristic two the image of z↦z²+z consists exactly of the trace-zero elements: the image has codimension one and lies in the kernel of the nonzero trace. Thus Y²+Y+a defines a quadratic extension. The other root is Y+1, so the relative trace of aY is a. The new element aY has absolute trace one. Iterate log₂ L times using pairs of previous field elements to represent coefficients. A constant number of lower-level arithmetic operations per multiplication gives polynomial bit complexity. Writing the dictionary or its per-element lists takes polynomial time in the explicit source size.


<a id="writers-lengthadvice--what-a-deterministic-dictionary-writer-would-prove"></a>

#### What a deterministic dictionary writer would prove

Let n=m=2^r and k=m/1024 for integer r≥10. Give every element its own singleton set. The minimum cover size is m=t, so this is a promised NO instance whose exact legal table is unique. Its bits are precisely the m stacked words of the dictionary. With the least power of two L≥(n+m+2)², one has L=2^(2r+3) for all r≥2. There are q=3r+3 input bits in the stacked truth table D_r. Any successful dictionary for this NO instance satisfies

    C(D_r) > 24k ceil(L/d) ≥ (24/1024) · 2^q/q.

Here d=2r+3 and d≤q. This argument even permits the writer to select the dictionary after inspecting the singleton incidence relation. It only uses the NO lower bound on the exact legal table.

If a single deterministic polynomial-time writer attained that guarantee for every sufficiently large singleton instance, its dictionaries would define a language in E = DTIME(2^O(q)) with circuit complexity Ω(2^q/q) at **every sufficiently large input length**. On input length Q, use the largest q=3r+3≤Q, generate the corresponding singleton instance and its dictionary, ignore the last Q−q≤2 bits, and read the addressed bit. The generator and lookup take 2^O(Q) time. Restricting those last input wires to constants gives back D_r with no additional gates. Padding loses at most a factor four in the claimed lower-bound scale.

Thus existence of a good dictionary per length already follows by counting, while a deterministic polynomial-time dictionary constructor with this NO guarantee would give an explicit near-Shannon circuit lower bound in E. The implication is specific to the stacked-label encoding and to the promise including these singletons. A reduction restricted to the image of a particular NP-hardness construction need not handle the singleton family. This consequence does not give a method to choose an admissible cheap YES table, which is a separate requirement for ordinary MCSP.

Under the stronger uniform hit bound |H*(T)|<1024k for *every* C(T)≤s, set k=m/2048 for r≥11. For each such predictor T, more than half of the m dictionary rows differ from their own predicted row on more than L/8 positions: any row that is close would put its own index in H*(T). Hence T errs on more than 1/16 of the uniformly random stacked-table inputs. The exceptional rows can depend on the predictor. The same generator gives an E language with this average-case lower bound at size Ω(2^Q/Q) on every large length. To carry the error bound across padding, fix the extra wires to an assignment with at most the original circuit's average error. This implication uses the universal hit property on YES and NO lengths as a property of the dictionary. The singleton NO bound alone only gives the preceding worst-case implication.

<a id="writers-compressedobservation"></a>

### 3.19  What a short observation can preserve in an implicit MCSP reduction

Let a polynomial-time algorithm on a source instance x of length N sample records (X,B), with B a bit. A fixed setup may be chosen before the records are sampled. On each trial take fresh independent records at that setup. A short observation Z consists of q bits, with m = 2^q possible values. Write p[z,b] for their joint probabilities with the label, w[z] = p[z,0] − p[z,1], and

    Δ = (1/2) Σ_z |w[z]|.

The best unrestricted rule predicting B from Z has success probability 1/2 + Δ. No assumption of balanced labels, uniform addresses, or unique labels is needed.


<a id="writers-compressedobservation--a-sufficient-polynomial-time-writer"></a>

#### A sufficient polynomial-time writer

Choose a gate budget a, an integer u ≥ 0, a probability threshold p₀, a gap δ > 0, and a cell margin μ > 0. They may depend computably on x. Assume q ≥ 1, m, a, 1/δ and 1/μ are polynomially bounded in N. Use K = a + qu. Suppose the following hold on the source promise.

- On YES, there is an a-gate function f on Z. Except on at most u addresses z, the signed probability margin p[z,f(z)] − p[z,1−f(z)] is at least μ. Also the best unrestricted rule has success at least p₀ + 3δ.
- On NO, every K-gate function on Z has prediction success at most p₀.

Then there is a randomized polynomial-time many-one reduction to ordinary, explicit, single-output MCSP. Fix a failure probability α < 1/2, for instance 1/12. Draw

    t = O( μ^(−2) log(2m/α) + δ^(−2)(m + log(1/α)) )

independent records. At each address set T(z) to the empirically more frequent label, breaking ties in favor of zero. If its empirical agreement is at most p₀ + δ, output a fixed NO instance, such as two-input XOR at gate budget zero. Otherwise output the full table T and cutoff K.

For all 2^m predictors, simultaneously, empirical agreement differs from true agreement by less than δ/2 except with probability α/2, by Hoeffding and a union bound. The majority table maximizes empirical agreement. A YES sample passes the threshold. A second union bound applied to the bounded random variable that is +1 for a correct f-label at z, −1 for an incorrect one at z, and zero otherwise, ensures that every cell of margin at least μ takes the correct sign, with failure probability at most α/2. Thus T differs from f on at most u rows. Each row equality costs at most q−1 binary AND gates on signed literals, and one XOR flips f at that row. Therefore C(T) ≤ a+qu. For a NO sample passing the threshold, if T had cost at most K, its empirical success could not exceed p₀ + δ/2. This contradiction gives the required NO answer. The proof permits intrinsically ambiguous NO observations and entirely unseen YES addresses within the u exceptional cells. The special case of noiseless nonexceptional cells of mass at least μ needs only O(μ^(−1) log(2m/α)) samples for this cell-recovery step.

With random setup the theorem holds conditional on a good setup. For example, good-setup probability at least 3/4 on each side and conditional success at least 11/12 give unconditional success at least 11/16. If the probabilities are enumerable exactly in polynomial time at the chosen parameters and the hypotheses hold on every setup of a deterministic writer, use the true majority and true best agreement, with the same threshold. This gives a uniform deterministic polynomial-time single-query compiler. Its use for SAT requires an actual source satisfying the two conditions at K.


<a id="writers-compressedobservation--when-the-observation-is-a-cheap-function-of-the-original-input"></a>

#### When the observation is a cheap function of the original input

Suppose Z = S(X) with an ordinary circuit of total size A for all q outputs. A private setup can be hardwired into this circuit. A per-record random S is also allowed when fixing its independent fresh coins gives this size bound. Any classifier with g ordinary gates on Z can then be used on X at cost A+g. A NO guarantee against all size-H circuits on X transfers to classifiers of size at most H−A. We now quantify the *unrestricted* information that can remain in Z. In the statements below U(d) is any uniform upper bound on the minimum size of every d-input Boolean function, with U(0)=0. The full binary basis admits U(d)=O(2^d/d) for d ≥ 1.

Split z=(i,j) into d prefix bits and r=q−d suffix bits. For any weights as above, a classifier of the form P(i) XOR R(j) has advantage at least

    (1 / (2√3)) Σ_i (Σ_j w[i,j]^2)^(1/2)
       ≥ (Δ / √3) · 2^(−r/2).

It can be realized in U(d) + O(r²) + 1 gates. This is the weighted noisy-label form of square-root anticoncentration used in approximation versions of Shannon's theorem. Kumar proves the corresponding optimal circuit-size bound for deterministic labels under *any* input distribution, with a linear rather than quadratic additive term using the Alon–Cohen–Regev generator. The noisy version also follows by applying the deterministic-label theorem to the sign of w under the distribution proportional to |w|. [Kumar, Theorems 4–7](https://eccc.weizmann.ac.il/report/2025/163/download/)

For a direct proof, choose a uniform quadratic polynomial R over the r input bits, including its constant and linear coefficients. Its signs on distinct points are four-wise independent. Among at most four points, a chosen point can be isolated by a degree-two polynomial. Partition its at most three rivals into groups of at most two. For each group an affine form vanishes on that group and equals one at the chosen point, since an affine line over the binary field consists of just its two points. Multiply the two forms. The evaluation map on the chosen distinct points therefore has full rank. For signed sum $`V_i=\sum_j w[i,j](-1)^{R(j)}`$, the second and fourth moments satisfy E[V_i²] = ||w_i||₂² and E[V_i⁴] ≤ 3||w_i||₂⁴. Hölder gives E|V_i| ≥ ||w_i||₂/√3. Fix one R that achieves the summed bound, choose the sign P(i) optimally in each block, and divide by two to convert correlation into advantage. Cauchy–Schwarz gives the second inequality. An explicit quadratic uses at most binom(r,2) ANDs and binom(r,2)+r XORs, with free output polarity. For d=q the direct majority classifier gives the exact advantage Δ at size U(q).

The small witness can also be constructed from a given weighted histogram in time polynomial in m and the bit length of rational counts. Over GF(2^r) enumerate all degree-at-most-three univariate polynomials and take one binary output coordinate for R. These 2^(4r) choices give four-wise independence by interpolation. Ordinary evaluation on a fixed seed costs O(r²) gates by fixed-coefficient linear transforms, squaring and field multiplication. Find an irreducible degree-r polynomial by testing up to 2^r candidates. For each seed, compute the signs P from the histogram and keep the largest score. The case r=0 is immediate. The resulting circuit may use a constructive Lupanov lookup for P or a direct multiplexer with its explicit gate charge. The independent test file verifies the moment inequality, all binary quadratic sign evaluations on three bits, the optimized sign and the classifier agreement.

In particular, if NO success on X is at most 1/2+ε for every size-H circuit, whenever A+U(d)+O(r²)+1 ≤ H one has

    Δ_NO ≤ √3 · 2^((q−d)/2) ε.

The estimate remains valid for random observations by fixing their coins *after* fixing the classifier, since agreement of the composition is averaged over these coins. The weights are those of the joint law including the random observation. If a YES observation preserves some advantage δ_Y separated from the displayed NO upper bound by at least 1/poly(N), the source is in BPP when m is polynomial. Estimate 1/2+Δ to within less than half this separation using the empirical histogram and the same 2^m-rule uniform-convergence bound as above. The algorithm requires no witness or small-circuit search. With random setup, for example, a success event of probability 3/4 on each side can be combined with sufficiently accurate conditional estimates. On an NP-hard source reached by an everywhere-promised reduction from SAT, the conclusion implies NP=RP by amplified SAT self-reduction and final witness verification.

This makes the allowable table-length tradeoff explicit. In the regime H−A ≫ q², choose the largest d ≤ q for which the displayed synthesis fits. If d<q, a choice of 2^d of order (H−A)log(H−A) fits for sufficiently large parameters. Avoiding the histogram decision at constant relative slack then requires m at least of order

    (H−A) log(H−A) · (δ_Y/ε)².

This statement concerns a small-gate lift and a separation certified by predicting the *same* bit. At d=q, all compact predictors lift and the exact upper bound is Δ_NO ≤ ε. For nearly uniform weights the square-root tradeoff is sharp up to constants in the usual gate range. A uniformly random deterministic label table on m points has Δ=1/2. For any fixed classifier its probability of advantage ≥ε is at most exp(−2ε²m). There are at most 2^O(h log(h+q+2)) classifiers of size h. A union bound supplies tables with no such h-gate predictor when ε²m exceeds that description count in logarithmic units. The construction here uses these labels only as a tightness example.


<a id="writers-compressedobservation--applying-the-test-to-the-implicit-to-explicit-route"></a>

#### Applying the test to the implicit-to-explicit route

Goldberg, Juvekar and Kabanets conditionally reduce SAT to Gap-ImpMCSP, in which a sampler produces (X,f(X)) with full support and NO predictions are hard up to an arbitrarily chosen subexponential size, with subexponentially small advantage allowed in the theorem. Fix parameters dominating every polynomial in the source length (using the honest size relation in their reduction). If a polynomial-size circuit converts X to q=O(log N) bits, *every* possible compact predictor then lifts on NO, since its entire truth table has only polynomial length. Its Bayes advantage on NO is correspondingly tiny. Thus any such cheaply computable observation that retains an inverse-polynomial label advantage on every YES, even for an unbounded compact decoder, would give SAT in BPP and NP=RP. This conclusion applies to a proposed compression of the samples. It does not require that the implicit source's full table be computable in polynomial time. [Goldberg, Juvekar and Kabanets, Definition 26 and Theorem 40](https://eccc.weizmann.ac.il/report/2026/091/download/)

A stronger one-sided test applies when YES observations are perfectly consistent. Suppose the NO optimal error is at least e>0. Decompose the joint law as a mixture of mass 2e* of (z, fair independent bit), and a residual nonnegative measure, where e* = Σ_z min(p[z,0],p[z,1]) ≥ e and z in that mixture is sampled proportionally to min(p[z,0],p[z,1]). Among O(√m/e) fresh records there are, with constant probability, more than 2√m samples from the balanced component. Within those samples a repeated address occurs with constant probability. The probability of all distinct among t draws from an arbitrary law Q on m points is t! times the t-th elementary symmetric polynomial in Q, maximized at the uniform law. Pairwise averaging probabilities increases this polynomial, proving the claim. At the first repetition the two independent bits disagree with probability 1/2. A constant number of batches yields rejection probability at least 2/3 on NO. On perfectly consistent YES a contradiction is impossible. A uniform hidden random truth table versus independent labels at uniform addresses shows that Ω(√m) samples can be necessary for this consistency-only test. With valid setups on every YES, this gives coRP for the source and, for SAT, NP=coNP=RP=coRP. If a YES setup is allowed to fail, the earlier bounded-error conclusion applies.

Hirahara's 2022 partial source has a specified finite gate or description budget. A polynomial-size compact alphabet need not fit in that budget. The preceding bound gives a numerical test for a proposed observation in that setting. It does not rule out an encoding that changes the target bit, a map that needs inaccessible per-record randomness to lift, or an explicit writer whose NO proof uses direct circuit lower bounds. The hypotheses on such a writer must still be established. [Hirahara, Theorems 1.2 and 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/)

<a id="writers-plaindescriptions"></a>

### 3.20  A statistical test for a proposed counting proof

Consider an arbitrary uniform randomized polynomial-time writer on x. It emits a public tag t and a total table T. The tag specifies the arity and gate cutoff, and can include other public metadata used by the construction. Let b=b(x,t) be a polynomial-time computable integer such that at most 2^b different tables at this tag meet the cutoff. For example one may count signed-output binary gate lists. The theorem uses *unbounded plain* conditional program length C_U(T | x,t) for a fixed universal machine. It does not require the gate-size test itself to be fast.

Suppose on every YES input at least 2/3 of the outputs meet their gate cutoff. Suppose on every NO input, with probability at least 2/3, C_U(T | x,t) exceeds b+24+c, where the fixed compiler constant c below depends on the writer and the choice of universal machine. Then the source promise problem belongs to statistical zero knowledge (SZK). In particular this type of counting proof for a SAT reduction would imply NP ⊆ SZK. The conclusion applies with constant failure probability on both sides and allows different arities and cutoffs on different coins.

For each tag of positive probability order the possible tables by decreasing conditional probability, breaking ties lexicographically. An unbounded program given x and t can enumerate all coin strings of the clocked writer, tabulate their frequencies for this tag, and output the table at a supplied rank. Each of the first 2^(b+24) tables therefore has a description of length at most b+24+c. Here the rank is a fixed-width field whose length is computable from x,t. The average mass of this top list on a NO input is at most 1/3, where the average is over the tag. Every individual atom outside the list has mass at most 2^(−b−24) conditional on its tag.

Build two polynomial-size samplers. In each, sample the writer's tag and an independent random binary matrix h with b+8 rows and one column per table bit. The first sampler emits (t,h,hT). The second emits (t,h,U), with U uniform on b+8 bits. Encode the fields with the same fixed padding in both samplers. On YES, conditional on t and h, the images of the cheap tables occupy at most a 2^(−8) fraction of the last field. Averaging their actual mass gives total variation distance at least 2/3−1/256.

On NO, fix t and let β_t be the mass of the top list. Remove that mass temporarily. The light subdistribution p has mass w=1−β_t and sum of squares at most w·2^(−b−24). For any two different table strings their collision probability under h is 2^(−b−8). Consequently the expected squared Euclidean distance between the hashed light subdistribution and w times the uniform law is at most Σ p_i². Cauchy–Schwarz and Jensen bound its expected total variation distance by (1/2)√(2^(b+8)Σ p_i²) ≤ 1/512. Restoring the removed mass contributes at most β_t. The full distance, averaged over tags and public hash seeds, is at most 1/3+1/512.

These bounds give statistical-distance instances with far threshold 13/20 and close threshold 7/20. The square of the far threshold exceeds the close threshold, so the Sahai–Vadhan polarization and completeness theorem puts the source in SZK. A polynomial-time many-one reduction from SAT into the source gives the stated containment. [Sahai and Vadhan, A Complete Problem for Statistical Zero Knowledge](https://people.seas.harvard.edu/~salil/research/complete-abs.html)

The distinction between unbounded descriptions and ordinary circuits is essential here. A NO table can have high circuit complexity while its rank under the writer's distribution is small. A deterministic writer in particular gives a constant-length unbounded algorithm for T conditional on x. A time-bounded hard key, such as that used by Hirahara and Ilango, is compatible with a short unbounded description. A partial table has a further source of entropy in its domain of specified entries, even when one small circuit completes it. The counting hypotheses above concern the entire *total* output at its actual tag.

The connection between Kolmogorov randomness and statistical zero knowledge has an extensive literature. Allender, Hirahara and Tirumala characterize NISZK using honest randomized reductions to a promise about Kolmogorov-random strings. Goldberg and Kabanets derive consequences for reductions to exact unbounded Kolmogorov complexity with small error. The argument here spells out the finite hash calculation for a conditional-description rationale for an MCSP writer. [Allender, Hirahara and Tirumala, ITCS 2023](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2023.3) · [Goldberg and Kabanets, APPROX/RANDOM 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2024.51)

<a id="writers-positiveciphertexts"></a>

### 3.21  One ordinary MCSP query from sampled short ciphertexts

Fix an NP language $L$. On an input $z$ of length $n$, a polynomial-time encryption sampler produces an $`m=O(\log n)`$-bit ciphertext for a chosen message bit, using any polynomial number of random bits. Write $N=2^m$ and sample the message $B$ uniformly. On YES inputs a witness gives a circuit $`D_w`$ of size at most $s$ that decrypts every honest ciphertext. On NO inputs assume the absolute difference between any size-$`S`$ circuit's acceptance probabilities on encryptions of 1 and 0 is at most $\epsilon\lt 1$. These are concrete security bounds at a prescribed size, including arbitrary nonuniform circuits with this particular $z$ hardwired. All numerical parameters and the final cutoff are polynomial-time computable.

Goldberg and Kabanets define this encryption model in Definition 39. Their Theorem 7 and Lemma 58 concern distributional MCSP. The encryption coins there may have polynomial length even when ciphertexts are short. In general, enumerating the support of a single-bit polynomial-time sampler can decide SAT. The sampler emits 1 exactly when its random tape satisfies the given formula. The sample-based construction below works directly with long tapes. [Goldberg and Kabanets, *Witness Encryption and NP-Hardness of Learning*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2025.34).


<a id="writers-positiveciphertexts--one-sided-coverage-and-exact-gates"></a>

#### One-sided coverage and exact gates

Let $`A_z(c)`$ be a fixed polynomial-time computable filler bit. It may constantly equal zero. On each YES input suppose one witness has the following property. Among ciphertext addresses $c$ with $`D_w(c)\ne A_z(c)`$, all but at most $u$ have probability at least $\theta$ under the fair-message ciphertext marginal. Nothing is required of the other addresses. In particular the ciphertext support can omit many rows. Let

```math
S\ge s+c_0 u(m+1)
```

for an absolute constant $`c_0`$ covering address comparisons, combining matches, and one output toggle. For $u=0$, take $S\ge s$.

**Randomized many-one reduction.** Draw $t$ independent fair-message labeled encryptions. If the same ciphertext receives conflicting labels, output the fixed ordinary NO pair (two-input AND, cutoff zero). Otherwise write an $`N`$-bit truth table with the sampled labels at observed addresses and $`A_z`$ elsewhere. Output this table at cutoff $S$.

At a YES input no sample conflicts. With failure probability at most $N\exp(-\theta t)$ every heavy address is observed. The witness circuit consequently differs from the published table at at most $u$ positions. A circuit hardwires those addresses and toggles the output exactly there, so the output is an ordinary YES instance. The address list can be computed from the witness and the published table by enumeration when a witness compiler for $`D_w`$ is given. The printed table itself contains no source witness.

On a NO input, a fixed size-$`S`$ circuit predicts the sampled bit with probability at most $p=(1+\epsilon)/2\lt 1$. Indeed its success is one half plus one half its signed distinguishing difference. For a fixed binary basis an upper bound on the number of size-at-most-$`S`$ scalar circuits on $m$ inputs is

```math
Q=2(S+1)(m+S+2)\,[16(m+S+2)^2]^S .
```

This counts gate types, predecessors, and a signed output. Every circuit for the published table fits all sampled labels. A union bound gives NO failure probability at most $Qp^t$, independently of the filler and of the NO support. It suffices to take

```math
t\ge\max\!\left\{\frac{\ln(N/\eta)}{\theta},\frac{\ln(Q/\eta)}{-\ln p}\right\}
```

for failure probability at most $\eta$ per input. This is polynomial when $\theta^{-1}$, $(1-\epsilon)^{-1}$, and $\log(1/\eta)$ are polynomially bounded. The same proof covers any polynomial-time sampler of labeled points with perfect YES classification and the stated NO prediction bound, including samplers whose distribution depends on a prior successful reduction event.

With $`A_z=0`$, the coverage condition applies only to the witness's positive output set. Full uniform combined ciphertext marginals on YES suffice with $u=0,\theta=1/N$. A length-preserving injective map $(B,R)\mapsto c$ on YES with uniform $`m-1`$-bit coins $R$ has this property. A full-support marginal with exponentially small atoms does not by itself give the stated sample count.

**Deterministic variants.** If each sampler uses $O(\log n)$ coins, enumerate every labeled encryption. All support points are then supplied. One only needs at most $u$ disagreements with the filler *off support*, without a numerical density condition. On an unambiguous NO instance any circuit consistent with all honest encryptions has distinguishing difference 1, contradicting security. A collision maps to the same fixed NO pair. The variable ordinary MCSP threshold makes this fixed branch work without an independent circuit lower bound for an explicit fallback family. Immediate rejection on contradictory samples is already present in Hirahara's partial-MCSP construction. [Hirahara, Theorem 8.5, footnote 23](https://eccc.weizmann.ac.il/report/2022/119/download/).

With long coins, choose $\eta\lt 2^{-n-1}$ in the sampled construction. One polynomial-length sequence of random tapes works for every input of length $n$, by union bound. This gives a deterministic reduction with polynomial length advice. A log-seed, polynomial-time pseudorandom generator fooling the encryption/label tests below by less than $\min(\theta,(1-\epsilon)/2)$ gives a uniform deterministic reduction. Enumerate its seeds as joint message/encryption tapes. The test for a single heavy ciphertext retains positive probability, and the disagreement test for each candidate size-$`S`$ classifier on each NO instance also retains positive probability. These are polynomial-size circuits after fixing the input and, as appropriate, a ciphertext or classifier. A language in E of exponential circuit complexity at every sufficiently large length gives such generators after polynomial parameter rescaling. Finitely many exceptional input lengths can be hardwired. [Impagliazzo and Wigderson, *P = BPP if E requires exponential circuits*](https://doi.org/10.1145/258533.258590).


<a id="writers-positiveciphertexts--coverage-by-signed-orbits"></a>

#### Coverage by signed orbits

The coverage condition can be imposed on whole orbits even when some individual addresses are never sampled. Use the signed action of the companion note. Include polynomially many generators whose action on an address and sign can be evaluated in polynomial time. Assume every group element has a size-$`a`$ circuit for its action. On each YES input the witness circuit should give equivariant labels on every orientable orbit, with the honest sampled label there. Suppose no honest sample belongs to an odd-stabilizer orbit on YES. Among orientable orbits, all but a collection covering at most $u$ addresses have total honest sampling probability at least $\theta$. These assumptions concern only YES inputs.

During writing, propagate each sample across its orbit using generator edges and the signs. If this yields a contradiction, including a sample in an odd-stabilizer orbit, output the fixed NO pair. Otherwise preserve the determined orientations and put zero throughout the remaining orbits. This is polynomial time on an explicit $`N`$-address set. Every ordinary circuit for the result still fits the original samples, so the previous unrestricted NO bound $Qp^t$ is identical.

On YES, the signed-action theorem supplies an AND of at most $`r=\max(1,\lceil\log_2(N+1)\rceil)`$ evaluations. It gives the witness's orientation on every orientable orbit and zero on every odd-stabilizer orbit. With probability at least $1-N\exp(-\theta t)$ all heavy orientable orbits are sampled. The constructed circuit and the printed table can disagree only in the exceptional $u$ addresses. Thus the requisite security cutoff is $`S\ge r(s+a+1)+r-1+c_0u(m+1)`$, or the smaller shared-header budget from the companion theorem. To derandomize as above, a PRG must also fool membership tests for the heavy *orbits*. Since $N$ is polynomial, one can always hardwire an arbitrary orbit's characteristic table into a polynomial-size test. Deterministic support enumeration with short coins only requires that the never-sampled orientable orbits occupy at most $u$ addresses.

The original WE and partial-MCSP results supply neither this signed action nor one-sided filler agreement automatically. For example, the fixed-header affine witness decoder in the published linear-sharing construction is positive at exactly half of that fiber's holes. This is a conditional one-table reduction and a quantitative description of the property a positive SAT construction must implement.

<a id="writers-signedorbitcompletion"></a>

### 3.22  Turning a partial table into one ordinary table by signed group actions

Let $`X=\{0,1\}^m`$, so $N=2^m$. An explicit partial table $`p:X\to\{0,1,*\}`$ has optimum $`C_*(p)`$, the smallest unrestricted fan-in-two Boolean circuit agreeing at every specified address. The writer outputs the ordinary table

```math
T(x)=\mathbf 1[p(x)=1].
```

Its NO implication is exact. Every circuit for $T$ is a completion of $p$, so $`C(T)\ge C_*(p)`$. The question is how an existential YES witness for $p$ can compute the particular value zero on *every* hole. The following gives a sufficient condition with a computable gate budget. The writer needs neither the witness nor the group elements selected in its proof.


<a id="writers-signedorbitcompletion--a-logarithmic-number-of-transforms-suffices"></a>

#### A logarithmic number of transforms suffices

Let a finite group $G$ act on $X$, and let $`\chi:G\to\mathbb F_2`$ be a homomorphism. Assume the specified domain $D$ is invariant and

```math
p(gx)=p(x)\oplus\chi(g)\qquad(x\in D,\ g\in G).
```

For every hole $x$, suppose its stabilizer contains some $h$ with $\chi(h)=1$. Assume each individual permutation $x\mapsto gx$ and its fixed sign can be applied with at most $a$ ordinary gates. Descriptions of these permutations may be hardwired in a YES circuit. Short descriptions for the *generators* alone do not guarantee this size bound for arbitrary elements. Let $H=N-|D|$ and $`r=\max\{1,\lceil\log_2(H+1)\rceil\}`$.

**Theorem.** Any size-$`s`$ completion of $p$ gives a circuit for $T$ of size at most $r(s+a+1)+r-1$, counting a possible output complement for each copy. In particular a partial promise with this action and a size-$`s`$ completion on YES, and NO optimum larger than this displayed bound, reduces deterministically in polynomial time to ordinary MCSP whenever $s,a$ and the partial truth table are supplied or polynomial-time computable. The group may exist only on YES inputs and may depend on a chosen source witness. The zero-filling writer needs no description of it. The deterministic writer incurs any randomness already used to obtain its partial instance from an earlier reduction.

To prove the theorem fix a completion $C$. At a hole $x$, choose an odd stabilizer element $h$. The maps $g$ and $gh$ have identical images of $x$ and opposite signs. Right multiplication by $h$ is a bijection, so the bit $C(gx)\oplus\chi(g)$ is fair for uniform $g$, even if $C$ is constant on the orbit. Independent $`g_1,\ldots,g_r`$ leave at most $H2^{-r}\lt 1$ expected holes at which all signed bits are 1. Some list leaves none. At specified addresses each signed bit equals $p(x)$. Their AND therefore computes precisely $T$. This is an unrestricted gate bound in both directions.

If the transforms fix a header $z$ and the YES circuit factors as $C(z,u)=V(z,u,K(z))$, the first stage $K$ is evaluated once. With gate counts $`s_K,s_V`$, the upper bound improves to

```math
s_K+r(s_V+a+1)+r-1.
```

This matters for encrypted shares where computing the witness's selected key values is the dominant cost. Both the ordinary and shared upper bounds use existential hardwiring of the list. Computing that list is unnecessary for the many-one reduction. When $G$ has polynomial size, a witness-producing algorithm can enumerate its elements and greedily halve the remaining holes using the given circuit $C$.

More generally, suppose some distribution on cheap signed transforms preserves every specified bit after its sign correction, and each hole gives a signed zero with probability at least $`\delta\gt 0`$ for the chosen YES completion. With $r$ draws, some list leaves at most $H(1-\delta)^r$ positive holes. Hardwire exactly these exceptional addresses and turn them off with $O((m+1) H(1-\delta)^r)$ additional gates. Choosing $H(1-\delta)^r\lt 1$ yields zero exceptions. The unsigned case allows each transform to preserve only the positive specified rows if the identity evaluation is included in the AND to handle specified zeros.

**Cheap generators suffice when their signed walks mix.** Give the generators and their inverses a symmetric probability law. On each hole orbit $O$ suppose the operator

```math
(P_\chi f)(x)=\mathbb E_s[(-1)^{\chi(s)} f(sx)]
```

has $`\ell_2(O)`$-operator norm at most $1-\kappa$, with $0\lt \kappa\le1$. For the sign function $f=(-1)^C$, the bias of the corrected answer after an independent $`j`$-step walk is $`P_\chi^j f(x)`$. In counting-measure norm its absolute value is at most $\sqrt{|O|}(1-\kappa)^j$. Choose $j=\lceil\ln(2\sqrt N)/\kappa\rceil$. The corrected bit is then zero with probability at least $1/4$ at every hole. The preceding theorem uses $O(\log N)$ words of length $j$, evaluated by composing cheap generators. If one generator costs $`a_0`$ gates, a word costs at most $`ja_0`$, plus its fixed sign. This only assumes an explicit gap for the signed walk on the hole components. An odd cycle alone does not imply a constant gap.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 4](page-4.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 5 of 7 · [Page 6 →](page-6.md)

<!-- navigation:end -->
