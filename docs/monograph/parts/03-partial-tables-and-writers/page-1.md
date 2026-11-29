<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← A conditional reduction to one ordinary MCSP instance, page 4](../02-conditional-reduction/page-4.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 7 · [Page 2 →](page-2.md)

<!-- navigation:end -->

<a id="writers"></a>

# Part 3. Partial tables, total writers and unrestricted sharing

A reduction can lose its witness when the writer fills a hole, publishes a key or represents an oracle as ordinary gates. The sections below identify which completions preserve the optimum and which allow cheaper circuits.

- [The exact cost of one read from a total parity table](#writers-one-read-set-cover)
- [Four entries suffice to expose a cover](#writers-partial-vertex-cover-tables)
- [An obstruction to putting the one-read side table on a tag bit](#writers-tagged-incidence-tables)
- [The circuit cost of independent, locally decodable truth-table sections](#writers-layered-tables)
- [One ordinary MCSP query from locally certified partial labels](page-2.md#writers-proofindexedtables)
- [The ordinary gate cost of certifying a fraction of a masked graph domain](page-2.md#writers-graphcarerank)
- [Why honest-row certificates lose the secret-sharing hardness gap](page-2.md#writers-maskedsharecertificates)
- [Recovering a small assignment from the values of a total table](page-2.md#writers-hybridassignmentextraction)
- [The minimum full-basis gate count over all completions of a masked-share table](page-2.md#writers-sharppartialoptimum)
- [One ordinary MCSP query for a multiplicative entropy gap](page-3.md#writers-canonicalcolumns)
- [How much hidden wiring can a common table carry?](page-3.md#writers-witnesslocalsyntax)
- [Signed-projection repairs for partial MCSP](page-3.md#writers-partialrepair)
- [Independent key layers for total verifier tables](page-3.md#writers-commonheaderencodings)
- [Proof-free tables indexed by privately sampled records](page-4.md#writers-privateheaders)
- [Removing the oracle from the bounded-frequency Set Cover records](page-4.md#writers-ilangooracleremoval)
- [Indexing hard payloads with a single circuit](page-5.md#writers-scalarpayloads)
- [Ordinary circuit lower bounds for legal row choices](page-5.md#writers-rowchoice)
- [One dictionary for every incidence pattern](page-5.md#writers-lengthadvice)
- [What a short observation can preserve in an implicit MCSP reduction](page-5.md#writers-compressedobservation)
- [A statistical test for a proposed counting proof](page-5.md#writers-plaindescriptions)
- [One ordinary MCSP query from sampled short ciphertexts](page-5.md#writers-positiveciphertexts)
- [Turning a partial table into one ordinary table by signed group actions](page-5.md#writers-signedorbitcompletion)
- [What a scalar cutoff can recover from a filled partial table](page-6.md#writers-fillercollision)
- [A selector swap preserves total circuit size and separates partial optima](page-6.md#writers-selectorweights)
- [A gap 3-CNF with small circuits for context-dependent local witnesses](page-6.md#writers-localcnf)
- [Expander-walk tests can require many witnesses that are cheap to select](page-6.md#writers-localpolynomialwitnesses)
- [Recovering the hidden permutation from a completed Ilango table](page-6.md#writers-ilangocompletion)
- [The exact cost of a shared-OR repair of the BPIS permutation circuit](page-6.md#writers-ilangorepair)
- [Deterministic list decoding up to the density of Ilango's zero rows](page-7.md#writers-ilangolistdecoding)
- [Exact AND-gated extensions of a total scalar truth table](page-7.md#writers-simpleextensions)
- [All AND-gated simple extensions of independent equality triples](page-7.md#writers-tripleclassification)
- [Which witness can a total linear-query table hide?](page-7.md#writers-shared-linear-wires)

<a id="writers-one-read-set-cover"></a>

### 3.1  The exact cost of one read from a total parity table

Let $`S_1,\ldots,S_m`$ cover a nonempty finite universe $U$ of size $u$, with $m\ge1$. Let $\tau$ be its minimum set-cover size. Take $L\ge1$. Draw independent fair bits $`X_{v,t}`$ and $`Y_{j,t}`$ for all $`v\in U,\ 1\le j\le m,\ 1\le t\le L`$. Print two complete scalar Boolean tables

```math
F(v,t)=X_{v,t},\qquad D((w,j),z)=X_{w,z}\oplus Y_{j,z}\quad(w\in S_j).
```

Use an explicit list of incidences to index the rows of $D$. Out-of-range addresses in either table give zero. A one-read decoder receives a target address, may read one bit from *any* address of $D$, and returns a bit. Its address can be computed by any deterministic rule. It can change the sign of the reply, ignore it, or give a different rule for each target row. For the information bound, give all of that computation for free. A fixed decoder has no key-dependent information except the one reply. A $`b`$-bit advice procedure may select any of $2^b$ fixed decoders after seeing all the keys. The set system and index conventions are public throughout.

**Theorem.** The maximum probability over fixed one-read decoders of computing the *entire* random $F$ correctly is exactly $2^{-L\tau}$. The least worst-case advice length permitting exact recovery on every key is $L\tau$. Both hold even when queries can use another element, set, or layer $z\ne t$. From any given one-read routing one can compute a cover in each layer whose total size is at most the rank of its success equations.


<a id="writers-one-read-set-cover--the-rank-identity-and-the-cover"></a>

#### The rank identity and the cover

Write $`P=U\times[L]`$ and $`J=[m]\times[L]`$. For a fixed target $p$, any Boolean function of the single answer is a constant or the answer plus a fixed bit. A constant row gives an equation $`x_p=b_p`$. Every other row gives

```math
x_p+x_{q(p)}+y_{a(p)}=b_p ,
```

where $q(p)=(w,z)$, $a(p)=(j,z)$ and $`w\in S_j`$. All equations are over the binary field. A fixed out-of-range read has constant answer. Form the directed graph $p\to q(p)$ for nonconstant rows and leave constant rows with no outgoing edge. Let $\mathcal C$ be its directed cycles, including loops. For a cycle $C$, let $`v_C=\sum_{p\in C}e_{a(p)}`$ in the set-label coordinates. The rank of the full coefficient matrix is

```math
R=|P|-|\mathcal C|+\mathrm{rank}\{v_C:C\in\mathcal C\}.
```

To see this, project the row combination with coefficients $`\lambda_p`$ onto the $x$ columns. It vanishes precisely when $`\lambda_q=\sum_{p\to q}\lambda_p`$ for every $q$. Repeatedly remove vertices of indegree zero, whose coefficients must vanish. In a component ending in a constant row this removes the whole component. The surviving vertices are disjoint directed cycles and the coefficients are constant along each one. Thus the projection kernel on the row-coefficient domain has the cycles' indicators as a basis. Its image in the remaining columns is exactly the span of the $`v_C`$. Rank-nullity gives the formula.

Now select all the set labels on each cycle. The label on $p\to q$ covers the target at $q$ in its own layer, so these labels cover the cycle vertices. If a cycle of length $d$ introduces $d$ new labels, all are distinct and fresh, and its vector has a nonzero coordinate outside the union of all earlier labels. Such vectors are linearly independent, even when the other cycle vectors are included in the rank count. Every other cycle contributes at most $d-1$ new labels. For each vertex outside all cycles add an arbitrary incident set in its own layer. The number of distinct selected labels is at most $R$. The resulting cover in every layer has size at least $\tau$, hence $R\ge L\tau$. Cycles may cross arbitrarily many layers.

An affine system of rank $R$ is either inconsistent or holds with probability $2^{-R}$ on uniform keys. A fixed optimal cover attains the bound. For each element choose one covering set $j$ in it and query its own incidence in the requested layer, returning the unmodified answer. All targets are correct precisely when the used $`Y_{j,t}`$ vanish. An inclusion-minimal optimal cover uses every selected set in any such assignment. Giving its $L\tau$ mask bits as advice instead makes every answer correct for every key. Conversely $2^b$ possible decoders succeed in total with probability at most $2^{b-L\tau}$. This proves the theorem. A private randomized decoder has the same upper bound for simultaneous success on a random key, by fixing its tapes (one tape per address is allowed). The rank proof also gives an exact direct sum for different covering systems in different layers, by summing their optimum sizes.


<a id="writers-one-read-set-cover--zero-reads-and-two-reads"></a>

#### Zero reads and two reads

Add one public element $`v_0`$ to every set, preserving $\tau$. Assume at least one original element and at least one set. A two-read decoder selects any incident $j$ and computes

```math
X_{v_0,t}\oplus D((v_0,j),t)\oplus D((v,j),t)=X_{v,t}.
```

The two addresses are nonadaptive. Advice of $L$ bits suffices. Conditional on the entire side table, simultaneously flipping every key bit in a fixed layer preserves $D$ and flips every target bit in that layer. Conversely the incidence graph including the anchor is connected, so these flips are its entire kernel. Each $D$ has $2^L$ equiprobable distinct targets. Even unlimited adaptive reads require $L$ advice bits for worst-case exact recovery. With zero reads the target has $uL$ independent bits and needs exactly that much advice. Thus the three exact costs are $uL,L\tau,L$, with $u$ now including the anchor.


<a id="writers-one-read-set-cover--a-randomized-reduction-with-two-total-input-tables"></a>

#### A randomized reduction with two total input tables

Consider explicit inputs $(F,D,s)$. Ask whether a scalar full binary-basis circuit with at most $s$ ordinary gates may compute $F$ using at most one additional lookup gate for $D$. Constants, fanout and the output polarity are free. All address wires of the lookup may depend on the target input. This problem is in NP. A circuit can be evaluated on the entire printed input, and a direct lookup construction bounds any needed certificate by a polynomial in that length. Ilango proved randomized hardness of MOCSP in a related wire-counted model allowing any number of supplied-oracle gates, using a random partition and a set-cover lift. The assertion here concerns one read, incidence parities, and the exact change at two reads. [Ilango, Theorem 3.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol151-itcs2020/LIPIcs.ITCS.2020.34/LIPIcs.ITCS.2020.34.pdf#page=14)

Use the NP-hard promise $\tau\le a$ versus $`\tau\gt 4a`$, for $1\le a\le u$. The constant gap follows from Dinur and Steurer's Set Cover theorem. Introduce the anchor and take $`h=\max(2,u,m,\#\mathrm{incidences})`$, $`\ell=100\lceil\log_2(h+1)\rceil,\ L=2^\ell`$. The tables have polynomial length in the source encoding, despite the large fixed degree. Use the known cutoff $`s=\lfloor1.05\,aL/\ell\rfloor`$. [Dinur and Steurer](https://www.dsteurer.org/paper/productgames.pdf)

On YES choose a set from the cover for each element. Each selected mask word admits a circuit of at most $(1+o(1))L/\ell$ gates on its $`\ell`$-bit address. The routing from an element to its incidence, selecting its mask word, and handling unused addresses costs $O(h\log(h+1))$ further gates. For example precompute one minterm per valid element, gather the assigned minterms for each cover set, and use these indicators for the mask and edge-address bits. Thus every key works for sufficiently large $h$. The lookup bound follows directly by splitting off $`j=\lceil2\log_2\ell\rceil`$ low bits, precomputing all high and low minterms, grouping low minterms into blocks of size $`b=\ell-\lceil4\log_2\ell\rceil`$, and computing all subset disjunctions in each block. Each high minterm selects at most $\lceil2^j/b\rceil$ such wires. Combining costs $L/b+O(L/\ell^2)$, and subset preparation costs $O((2^j/b+1)2^b)=o(L/\ell)$.

For a circuit count, temporarily treat the answer of the lookup as one extra primary input. The output and the $d=O(\log(hL))$ address wires form $d+1$ fixed ordered roots of one ordinary circuit forest with $g\le s$ shared live binary gates. Visit each root depth-first, expanding each gate on its first discovery only. There are $g+d+1$ leaves with names drawn from the $q+g+O(1)$ primary wires, constants and gates ($`q=\ell+\lceil\log_2 u\rceil`$). Preorder shape tags and gate types take $O(g+d)$ bits. References to uncompleted gates or circular lookup addresses may be discarded. Summing over $g\le s$ gives

```math
\log_2 \#\mathrm{circuits}\ \le (s+d+1)\lceil\log_2(q+s+O(1))\rceil+O(s+d+\log(s+1)).
```

Uniformly for $1\le a\le h$, the right hand side is below $`1.10\,aL`$ at large sizes, since $`\log_2 a\le\ell/100`$. On a NO input the probability that any such circuit works is at most $2^{1.10aL-\tau L}\lt 2^{-2.90aL}$. Fixed finite exceptions can be decided directly. This is a perfect-YES randomized polynomial-time many-one reduction to the single-read problem with fully specified target and side tables. An erroneous-target variant follows by multiplying the probability bound by $`\sum_{i=0}^b {uL\choose i}`$ for up to $b$ errors on valid target rows, since each candidate error vector only changes the signs of the equations. With two reads and the same cutoff, even a NO input has a small circuit for every key at large sizes. One anchor lookup plus the polynomial routing and two oracle addresses fit the budget, including the case $a=1$.


<a id="writers-one-read-set-cover--trying-to-remove-the-side-table"></a>

#### Trying to remove the side table

The target $F$ alone is uniform for every set system of the same universe size. Consider the natural full scalar table $H$ which selects $F$ or $D$ with a tag bit, padding both address spaces with invalid zeros. Fix an incidence instance with an anchor. Write $B=(u+m)L$. The map from the raw keys to $H$ is injective because the $`F`$-rows give every $X$, and any incident row recovers its $Y$. Thus $H$ is uniform on exactly $2^B$ words. In contrast, $D$ is uniform on exactly $2^{B-L}$ words by the component calculation.

In fact these entropy counts give the ordinary *leading gate cost* of this proposed combination. Uniformly over incidence patterns as $h\to\infty$, except with probability tending to zero,

```math
\mathrm{CC}(H)=(1+o(1))B/\log_2 B,\qquad
\mathrm{CC}(D)=(1+o(1))(B-L)/\log_2(B-L).
```

For the lower bound use the same depth-first count with one output, no lookup and $O(\log B)$ address bits. For example for any fixed $`\epsilon\gt 0`$ at most $2^{(1-\epsilon+o(1))B}$ words have size at most $`(1-\epsilon)B/\log_2 B`$; the same estimate holds with $B-L$. For the upper bound route an address to one $X$ word and one $Y$ word, return $X$, their XOR, or zero. Routing costs $O(h\log(h+1))$. A contiguous memory of $M$ bits on a non-power-of-two domain can be read using $`(1+o(1))M/\log_2 M`$ gates. Split its valid indices into aligned blocks of decreasing powers of two according to the binary expansion of $M$. Blocks shorter than $M/(\log M)^3$ have combined length below $2M/(\log M)^3$ and may use linear-size multiplexers. On the other blocks the preceding lookup bound applies uniformly and their address lengths are $`\log_2 M-O(\log\log M)`$. Use prefix selection to choose a block. For two memories of total length $B$, the same argument (or dropping a memory smaller than $B/(\log B)^3$ into the linear-size remainder) gives leading term $`B/\log_2 B`$. For $D$, normalize each word by XOR with the anchor word, omit the now-zero anchor, and store $B-L$ bits. These bounds use the full binary basis. They rule out a first-order constant relative gate gap in this tagged writer for comparable $B$. Exact and lower-order comparisons require different arguments.

A uniform deterministic key rule that preserves the NO guarantee of this particular reduction, even on the following simple NO family at the given cutoff, would already give an explicit near-Shannon ordinary circuit lower bound. Take $u=2^r$ elements including the anchor and one set consisting of the anchor and each other individual element. Here $`\tau=u-1,\ m=u-1,\ h=2(u-1)`$. Set $a=\lfloor(u-1)/5\rfloor$. For large $r$, $\ell=100(r+1)$. Any ordinary circuit for $F$ is a valid zero-read candidate, so the deterministic target must require more than $s=\Omega(2^q/q)$ gates at arity $q=r+\ell=101r+100$. A polynomial-time key writer yields a $`2^{O(q)}`$-time bit evaluator. On intermediate arities add ignored bits to the preceding target; gaps are at most 101, so the lower bound keeps a positive constant. This consequence assumes a writer actually emits separating keys on these NO inputs. An arbitrary reduction can of course decide these easy singleton systems directly. The proof leaves deterministic reductions to ordinary MCSP open.

**Replay.** Run $`\mathtt{python\ one\_read\_cover.py}`$. It computes ranks by binary Gaussian elimination, independently constructs the covers, enumerates complete routing spaces, and checks all raw keys in three two-read examples. The code and finite comparisons supplement the proofs above.

<a id="writers-partial-vertex-cover-tables"></a>

### 3.2  Four entries suffice to expose a cover

This note gives an explicit graph family of partial Boolean tables and a characterization of its efficiently constructible completions. For this family a randomized reduction from SAT can retain one scalar circuit as its witness. Choosing a cheap total completion with noticeable probability on every YES input would itself give a randomized one-sided algorithm for SAT. This last implication assumes nothing about the writer's success on NO inputs. All circuit costs below count unrestricted fan-in-two Boolean gates, with fanout, constants and output polarity as in the MCSP project.


<a id="writers-partial-vertex-cover-tables--the-partial-table"></a>

#### The partial table

Use an explicit nonempty undirected graph with an ordered list of edges and a fixed ordering of the two distinct endpoints of each edge. Write m for its edge count, v for its vertex count and τ for its minimum vertex cover size. The source promise separates τ ≤ a from τ > 5a/4. Dinur and Safra prove NP-hardness for a larger gap, which implies this promise by choosing thresholds with slack and rounding on sufficiently large instances. Trivial a=0, a>v and empty graphs can be decided outright. [Dinur and Safra](https://annals.math.princeton.edu/2005/162-1/p08)

Let h=max(2,v+m), p=ceil(log₂ m), M=2^p, ℓ=100 ceil(log₂(h+1)), and L=2^ℓ. Pad the edge list to M positions by repeating the first edge. Draw an independent uniform L-bit word Kᵥ for each vertex. Table addresses consist of an edge position e, a common ℓ-bit address r and two bits c=(c₀,c₁). For the displayed endpoints (u,v) put x=(Kᵤ(r),Kᵥ(r)). Set

    F(e,r,x)      = 0
    F(e,r,x ⊕ 11) = 1

and leave the other two entries unspecified. The writer takes time polynomial in the graph size and writes all N=4ML symbols. The polynomial degree is large. Each four-entry square has one prescribed zero, one prescribed one, and two holes. The argument requires independent words across vertices and independent positions within words. Reusing the same r at the two endpoints is intentional.


<a id="writers-partial-vertex-cover-tables--exactly-which-keys-a-total-table-permits"></a>

#### Exactly which keys a total table permits

For any candidate total table T, look at its four Boolean values t(c) in one square. The endpoint bit pairs compatible with t are exactly

    S(t) = { c in {0,1}² : t(c)=0 and t(c ⊕ 11)=1 }.

Each of the two antipodal pairs contributes at most one point. If both contribute, the two contributed points agree on exactly one coordinate. Thus S(t) is empty, a singleton, or the two points fixing one coordinate. In the last two cases S(t) is precisely the set of assignments satisfying its forced literals. This uses the square's two-dimensionality.

For fixed r, collect the forced vertex literals from every edge. If any square is empty or two requirements on a vertex conflict, T is compatible with no keys. Otherwise let Wᵣ(T) consist of all vertices that have a forced literal. Each Wᵣ(T) is a vertex cover. Across the graph and all positions, the exact set of compatible key arrays is the coordinate subcube defined by those literals. Consequently

    Pr[T completes F(K)] = 2^(−Σᵣ |Wᵣ(T)|)

in the consistent case, and zero otherwise. This identity also gives an algorithm: read the four bits, collect the literals and return a smallest Wᵣ. It runs in time polynomial in the length of T and needs only the public graph and T. It applies to arbitrary completions, including choices depending on every random key.


<a id="writers-partial-vertex-cover-tables--yes-circuit-and-the-count-of-small-circuits"></a>

#### YES circuit and the count of small circuits

A cover S of size at most a assigns each edge to a covered endpoint. Choosing the first endpoint gives the completion c₀ ⊕ Kᵤ(r). Choosing the second gives c₁ ⊕ Kᵥ(r). Each expression equals zero at x and one at its complement. For each chosen vertex build one lookup on r, shared by all edges assigned to it. Compute all edge-address minterms in O(M) gates using the binary prefix tree. For each selected vertex OR its assigned minterms. Their total length is M. Gate its lookup by the resulting indicator and OR these outputs. The edge selector for choosing c₀ versus c₁ likewise costs O(M). The resulting size is at most a U(ℓ)+O(M+a), where U(ℓ) ≤ (1+o(1))L/ℓ for a completely arbitrary lookup. For a fixed small YES or NO output use a single edge, one address bit r, and both endpoint words K(r)=r. Both variants have minimum exactly one. Cutoffs one and zero therefore supply the two answers on directly decided branches.

For completeness, split off j=ceil(2 log₂ ℓ) low bits. Form all high and low minterms in O(2^j+2^(ℓ−j)) gates. Divide the 2^j low minterms into groups of size at most b=ℓ−ceil(4 log₂ ℓ). In each group precompute its at most 2^b subset disjunctions using one OR for each nonempty subset beyond the singletons. For every high assignment OR together at most ceil(2^j/b) such wires, AND with its high minterm and OR the results over the high assignments. The leading cost is at most 2^ℓ/b. The subset tables cost O((2^j/b+1)2^b)=O(L/ℓ³). The extra contribution from rounding and combining high assignments is O(L/ℓ²). This proves the asserted leading constant. The construction is used at sufficiently large ℓ where 0<j<ℓ and b>0.

Let q=p+ℓ+2. A bound on the number of q-input tables of size at most s is

    B(q,s) = 2(s+1)64^s(q+s+2)^(s+1).

For a live circuit with g gates, expand its output in depth-first order. Expand each gate only on first discovery, and name that gate by discovery order at every later visit. The result is an ordered binary tree with g internal nodes and g+1 leaves. Its shape has at most 4^g possibilities. There are sixteen operations at each internal node. Each leaf names a primary input, a constant, or a previously encountered gate. Output polarity contributes two possibilities. Unreachable gates can be discarded. Summing over g≤s gives the bound, including constant and literal outputs.

Set s=floor(21aL/(20ℓ)). The lookup construction fits this bound on every sufficiently large YES input for all key draws. As a≤h, log₂(a)≤ℓ/100. Uniformly for 1≤a≤v, log₂ B(q,s) ≤ (1.05·1.01+o(1))aL < 1.10aL. Indeed s+q+2≤O(aL) and 6s+O(log(s+q+2))=o(aL). All finitely many smaller graphs can be solved directly. An implementation can alternatively check explicit lookup and count inequalities before taking the asymptotic branch.


<a id="writers-partial-vertex-cover-tables--randomized-hardness-and-the-cost-of-a-total-completion"></a>

#### Randomized hardness and the cost of a total completion

For every NO graph every Wᵣ of every consistent total table has size greater than 5a/4. Summing the exact probability over all small circuits bounds the probability that any of them is consistent by B(q,s)·2^(−Lτ), at most 2^(−0.15aL) for sufficiently large h. Thus the partial table and its cutoff are a single polynomial-time randomized many-one query with perfect YES completeness and exponentially small NO error. The probability is over keys. The lower bound on the minimum covers every circuit on a successful NO draw.

More generally the probability of the existence of a size-≤s completion with minᵣ |Wᵣ| > 6a/5 is at most B(q,s)·2^(−6aL/5) ≤ 2^(−0.10aL) on any graph. Suppose a uniform polynomial-time procedure, given the graph and even the full keys if desired, emits a compatible total table of size at most s with inverse-polynomial probability on every YES input. It can choose any two bits in every square and use fresh random coins. Compute its Wᵣ and verify a returned vertex cover has size at most floor(6a/5). Any NO graph fails that verification. On YES the probability of a passing cover is at least the writer's success probability minus 2^(−0.10aL). Polynomial repetition gives an RP algorithm for the NP-hard promise, hence NP=RP. The procedure extracts the cover from the table alone. The same argument applies to polynomial lists by testing all their tables and using the same existence bound.

Conversely, if NP=RP, standard SAT search recovers and verifies a size-≤a cover on a YES input with probability at least 2/3. The endpoint construction then prints a cheap valid completion, for every key draw on that successful search. A fallback selecting the first endpoint everywhere always gives a valid table. Thus, for this family, the existence of the stated completion procedure is equivalent to NP=RP. This equivalence pertains to completion at this cutoff for these random partial instances. A different writer that changes prescribed entries, combines instances, or uses a different cutoff is a separate possibility.


<a id="writers-partial-vertex-cover-tables--one-public-range-avoidance-instance-for-every-graph-of-a-size"></a>

#### One public range-avoidance instance for every graph of a size

For each size bound h, one can construct a single ordinary Boolean circuit Gₕ taking hL−1 bits and outputting hL bits, in time polynomial in hL. Every string outside its range is a matrix of h vertex keys that works simultaneously for all graphs with v+m≤h and all 1≤a≤v, with ℓ fixed by h. For sufficiently large h, every small completion on such escaping keys reveals a cover of size ≤6a/5. In particular no NO graph has a small completion for these keys. One escaping word per h gives polynomial advice. A uniform polynomial-time range-avoidance algorithm for these Gₕ would give a deterministic polynomial-time reduction to the partial problem.

To construct Gₕ, parse a fixed-width header of H=O(h log(h+1)) bits specifying v,m,a and up to h ordered edge pairs, with field widths determined by h. Invalid data give the all-zero output. Compute the cutoff s for that header. Give a standalone fixed description length to a live circuit with exactly s gates:

    D(q,s) = 6s+2 + (s+1) ceil(log₂(q+s+2)).

A live circuit with fewer than s gates can be padded to s by feeding its result into binary projections with a constant second input, leaving the final polarity at the output. The preorder tags of the depth-first tree take 2s+1 bits, the operators 4s bits, and the polarity one bit. Each of the s+1 leaves uses the indicated fixed width for an input, constant or shared gate. The parser rejects invalid shapes or references. This encoding is uniformly evaluable in polynomial time and describes every table of size ≤s.

Read D bits after the header, returning the default if they do not fit. Evaluate the described circuit on every row, compute all its forced literals and put F=Σᵣ |Wᵣ|. Return the default for a conflict or F≤H+D. Otherwise put all forced bits into their positions in the h-by-L key matrix and fill its hL−F free positions from the next payload bits in public order. There are enough because F≥H+D+1. Ignore unused input bits. All loops operate on polynomially many addresses and gates in hL, so the generator itself has a uniform polynomial-time circuit construction by time-to-circuit simulation.

If some key array permits a size-≤s completion with F>H+D, the header, a circuit for that completion, and its free key bits are a preimage under this generator. Therefore for every key array outside the range, all of its size-≤s completions have F≤H+D. Uniformly, H+D≤(1.05·1.01+o(1))aL<1.10aL. The smallest extracted Wᵣ has size at most F/L, yielding the asserted threshold, even simultaneously over all headers. At least half of all hL-bit arrays escape simply by the one-bit stretch.

This is an application of range avoidance to keys for a graph-dependent family. The pinned joshlf/pnp result characterizes avoidance of a different generator whose outputs enumerate small-circuit truth tables. It gives no uniform polynomial-time avoider for the Gₕ above. The new generator targets the step of drawing the keys. Obtaining a single cheap total table on YES still requires choosing a completion. [Upstream range equivalence](https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/AvoidAndIntuitionisticBounds.lean#L865-L879)


<a id="writers-partial-vertex-cover-tables--a-balanced-specification-with-two-free-signs-per-edge"></a>

#### A balanced specification with two free signs per edge

There is also a variant using only pairwise XOR constraints on truth-table outputs. Given one class ID and a displayed sign for each row, a permitted table equals the displayed sign XOR one freely chosen bit for its class. These relative labels give no absolute output bits. For the edge (u,v) define

    A = c₀ ⊕ Kᵤ(r),     B = c₁ ⊕ Kᵥ(r).
    class = (edge position, A ⊕ B),      sign = A.

There are exactly 2M classes, each of size 2L, and exactly L displayed zeros and L displayed ones within each class. Both facts hold for every key array by varying c at each r. Even padded edge positions get separate IDs. Every permitted total truth table is balanced. On an entire edge block the four pairs of class polarities give exactly A, its complement, B, and its complement. Equivalently, this is an affine subspace with disjoint indicator functions as basis, of dimension 2M. Changing one class polarity changes exactly 2L rows.

A cover again gives the YES circuit. Some permitted tables complement a chosen endpoint and need not extend the preceding partial table, so soundness needs its own argument. Any fixed output table that can occur reveals its selected endpoint on each edge, by toggling c₀ at r=0 with c₁ held fixed. Setting c=00 gives the entire chosen word up to complement. Denote the resulting set of selected vertices by U. Its elements form a vertex cover. A fixed T compatible with any key array of this model therefore has probability at most 2^(−(L−1)|U|) under the uniform keys, since on each selected vertex at most two words work. This bound already includes all choices of class polarities. Sum over circuits as before. The resulting restricted relative-label problem is NP-hard under one polynomial-time randomized many-one query with perfect YES completeness. Replacing L by L−1 in the completion-procedure argument gives the same NP=RP equivalence. Every fixed ε>0 allows the table to be padded in its key width, taking ℓ=A₀ ceil(log₂(h+1)) for constant A₀>max(100,1/ε). Then 2M=O(N^ε) while equal class sizes and balance are retained.


<a id="writers-partial-vertex-cover-tables--hamming-error"></a>

#### Hamming error

Let Vol(N,t)=Σ_{i≤t} binom(N,i). A size-≤s circuit has at most Vol(N,t) tables within Hamming distance t. The probability that any such circuit lies within t of any valid completion on a NO graph is at most

    B(q,s) Vol(N,t) 2^(−Lτ)            [partial tables],
    B(q,s) Vol(N,t) 2^(−(L−1)τ)        [relative labels].

For the partial specification, distance to its nearest completion equals the number of errors on the specified rows. This bound applies directly whenever the binomial factor fits the exponent margin. In particular a single flipped row has no asymptotic effect here. This is a robustness result about the circuit lower bound on random NO instances. It supplies no uniform total writer.

Hirahara established randomized hardness for Partial-MCSP with stronger approximation properties using a different argument. The results above isolate a particular two-point prescription, its exact set of compatible keys, and the complexity of selecting a cheap completion. Ordinary total MCSP supplies the verifier with one fully labelled table and one threshold. [Hirahara, Theorem 1.2](https://eccc.weizmann.ac.il/report/2022/119/download/) · [Hirahara and Ilango on ordinary MCSP](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf)

<a id="writers-tagged-incidence-tables"></a>

### 3.3  An obstruction to putting the one-read side table on a tag bit

An anchored Set Cover instance consists of indexed elements and sets, a complete union, and one element in every set. Give each element $u$ and set $v$ independent fair $`L`$-bit words $`X_u,Y_v`$. The scalar table $`H_G(b,j,r)`$ returns the $`r`$-th bit of $`X_u`$ when $b=0$ and $j$ lists $u$. When $b=1$, it returns the $`r`$-th bit of $`X_u\oplus Y_v`$ for the incidence listed at $j$. Both lists begin at zero. Both use the same header width, and invalid entries are zero. Take $L$ a power of two, fixed by the common public graph dimensions and incidence count. Ordinary gate complexity $C$ allows any two-input Boolean operation and unbounded fanout.

**Theorem.** Suppose a deterministic polynomial-time procedure assigns a cutoff $S(G,a)$ to each indexed anchored graph and positive integer $a$. Suppose the following guarantees hold on all sufficiently large promise inputs, for constants $`p_Y\gt p_N`$.

* If $\tau(G)\le a$, then $`\Pr[C(H_G)\le S(G,a)]\ge p_Y`$.
* If $`\tau(G)\gt 4a`$, then $`\Pr[C(H_G)\le S(G,a)+2]\le p_N`$.

Then $\mathrm P=\mathrm{NP}$. This applies to arbitrary graph-dependent cutoffs. The proof uses the marginal distribution on the keys specified above and lets the reduction order the incidence list. The constant two is an additive number of ordinary gates, including at polynomial-size budgets.


<a id="writers-tagged-incidence-tables--two-independent-decisions-in-opposite-orientations"></a>

#### Two independent decisions in opposite orientations

For a bipartite graph $A$, write $\tau(A)$ for the fewest right vertices covering every left vertex. Begin with two SAT instances and reduce them to factor-eight gap Set Cover instances $`(A,a_A),(B,a_B)`$. Use nonempty universes, complete unions, and $`1\le a_i`$ at most the number of sets. Empty sets can be deleted. These source promises follow from the standard gap reduction. Size and thresholds are polynomial. [Dinur and Steurer, *Analytical Approach to Parallel Repetition*, Corollary 1.5](https://www.dsteurer.org/paper/productgames.pdf)

Take $`2a_B`$ disjoint copies of $A$ and $`2a_A`$ disjoint copies of $B$. Their common threshold is $`t=2a_Aa_B\ge2`$. A YES optimum is at most $t$ and a NO optimum exceeds $8t$. To each of the two resulting systems add one fresh left vertex in every set, giving $A^+,B^+$. Each forward optimum is preserved. Each transpose optimum equals one, as the added vertex covers every original set.

Let $`M_0`$ be the disjoint union of $A^+$ and the transpose of $B^+$. Its two directional optima equal the respective scaled original optima plus one. Suppose $`M_0`$ has $`u_0`$ rows, $`v_0`$ columns, and $`E_0`$ edges. Choose a power of two $`N=2^k\ge E_0+u_0+v_0+2`$, taking the least such power unless a fixed finite lower bound is needed. Add a single disjoint component with $`N-u_0`$ rows and $`N-v_0`$ columns. Join a central row to every new column and a central column to every new row. Its $`2N-u_0-v_0-1`$ edges cost exactly one set in each direction. Consequently the square graph $M$ has $N\le E\lt 3N$ edges and

```math
\tau(M)=2a_B\tau(A)+2,\qquad
\tau(M^\top)=2a_A\tau(B)+2 .
```

The component has several indexed sets with identical members. Indexed Set Cover and the parity writer allow these. They receive independent words. For the shared threshold $a=t+2$, a NO optimum exceeds $`8t+2\gt 4(t+2)`$. A YES optimum is at most $a$. This padding also works for exact Set Cover with a common threshold under the corresponding exact promise.


<a id="writers-tagged-incidence-tables--two-orientations-of-one-table-of-edge-parities"></a>

#### Two orientations of one table of edge parities

Give $M$ row set $U$ and column set $V$. Adjoin a row $`t_0`$ incident with all old columns and a column $`s_0`$ incident with all rows, including $`t_0`$. Call the resulting graph $J$. Form two ordinary anchored inputs

```math
G_1=J-s_0,\qquad G_2=(J-t_0)^\top .
```

Both have $N+1$ elements, $N$ sets, and $N+E$ incidences. Their anchors are $`t_0`$ and $`s_0`$. Adding one more universal row preserves both optima. In both raw lists put the $N$ original elements first and the anchor last. In both incidence lists put the anchor's $N$ incident edges first, followed by the same ordered list of interior edges of $M$, transposed as appropriate. Give the two old sides any bijection with $`[N]`$.

Assign all vertices of $J$ independent fair words $`K_w`$, except $`K_{s_0}=0`$. For $`G_1`$ read these keys directly. For $`G_2`$ use $`K'_w=K_w\oplus K_{t_0}`$, so $`K'_{t_0}=0`$. Rebasing again at $`s_0`$ is an inverse. In particular the words used for $`G_2`$ are jointly uniform and independent in its own coordinates. Every raw row is the parity on an edge incident with the grounded vertex, and every incidence row is the parity on its indicated edge in $J$. These parities are unchanged by adding the same word at every vertex.

At indices below $N$, the two raw and incidence lists exchange their roles. At $j=N$, both raw lists give the edge $`s_0t_0`$. All interior incidences and all invalid zeros have the same position. Thus the identity below holds for every key assignment and every row.

```math
H_{G_2}(b,j,r)=H_{G_1}\bigl(b\oplus [j\lt N],\,j,\,r\bigr).
```

The header has $`p=\lceil\log_2(N+E)\rceil\in\{k+1,k+2\}`$ bits. In the first case the new tag is an XNOR of $b$ and the top header bit. In the second case use a NOR of the top two bits followed by XOR with $b$. The map is its own inverse. Substitution into any ordinary circuit gives

```math
\bigl|C(H_{G_1})-C(H_{G_2})\bigr|\le2 .
```

This inequality is pointwise on the coupling and imposes no constraints on the competing circuit.

**The two gates are attained for this ordering.** Take $N=2$, the ordered interior edges $(0,0),(0,1),(1,0)$, and the one-bit words $`(U_0,U_1,V_0,V_1,K_{t_0})=(0,0,1,0,0)`$. With $b$ the most significant input and $`j_0`$ the least, the two output masks in hexadecimal are 1500 and 1401. The first equals $`b\land\neg j_0\land\neg(j_1\land j_2)`$, requiring exactly three gates by essential arity. The second equals $`\neg j_0\land \mathrm{EXACT1}(\neg b,j_1,j_2)`$. Conjoining a signed fresh essential variable adds exactly one gate, by fixing it to make the outer conjunction pass the other argument.

Three-input EXACT1 costs four gates. For the upper bound compute $(x\oplus y\oplus z)\land\neg(xy)$ after choosing $x,y$ as two of the three inputs. The expression is one exactly at Hamming weight one. For the lower bound, an internal shared subcircuit on a pair of private inputs cannot be their sole interface. The three possible pair weights $0,1,2$ give three different responses as the last input varies. This also rules out an ordinary two-gate read-once formula. In a three-gate circuit with three essential inputs exactly one node has two outgoing operand uses, by counting the six input arcs to the three gates. An internal shared node would create such a forbidden interface, or would depend on all inputs and have a removable suffix. If the shared node is a primary, fixing it makes its two distinct consuming gates unary. Each of the two slices still depends on both remaining inputs, hence both come from the *same* surviving binary gate, acting on signed primaries up to output polarity. Their numbers of ones must agree up to complement. The actual slices have two ones and one one, which rules this out. Thus the second mask costs five gates. Repeating the same bit at every payload position preserves this example at every $L$. These particular words carry no claim about their probability on hard instances.


<a id="writers-tagged-incidence-tables--selecting-a-satisfiable-child"></a>

#### Selecting a satisfiable child

Suppose a pair has different SAT answers. If $`S_Y\le S_N`$, the event $`C(H_Y)\le S_Y`$ implies $`C(H_N)\le S_N+2`$ in the coupling. The two marginal probability guarantees rule this out. Hence $`S_Y\gt S_N`$ for every mixed pair. Given a partially assigned formula, apply the construction to its two one-variable restrictions and keep a child with larger cutoff, breaking ties arbitrarily. A satisfiable parent always keeps a satisfiable child. Verify the final assignment. All graph construction, cutoff computation, and comparisons are deterministic and polynomial. No key sampling or access to MCSP is used in this SAT algorithm. A fixed finite lower bound on applying the hypotheses can be met by enlarging the padding component.

The factor-four source guarantee leaves an open two-gate interval at its exact cutoff. A multiplicative gate gap with $S$ tending to infinity on the constructed instances would imply the additive premise. Sampled cutoffs with high success probabilities are covered below. Arbitrary deterministic key generators remain outside this argument. The result also assumes the writer retains the supplied ordering. A writer that first sorts every incidence list changes the input transformation.


<a id="writers-tagged-incidence-tables--equal-minima-for-the-original-tagged-writer-on-exact-set-cover"></a>

#### Equal minima for the original tagged writer on exact Set Cover

Suppose the premise on NO instances holds at $S(G,a)$ for every $`\tau(G)\gt a`$. For this exact source promise, the same deterministic consequence $\mathrm P=\mathrm{NP}$ holds with zero additive gate loss. The raw and incidence lists remain contiguous. The following incidence ordering realizes a signed permutation of primary inputs, which preserves ordinary circuit size exactly.

Start with the square construction above with side $n$ and $e$ interior incidences. Put $`\delta=e-n=n+E_0-u_0-v_0-1`$, which is positive by the choice of $n$. Enlarge the square by a disjoint matching of $N-n$ edges, where $N=2^k$ is the smallest power of two at least $`\max\{n,\delta+2\}`$. Both optima and the common decision threshold increase by $N-n$. The resulting interior edge count is $E=N+\delta$, with $N\lt E\le2N-2$. The amount added is polynomial. This preserves the exact decision in either direction.

In each tagged input put the first $N$ interior incidence rows at indices $`[0,N)`$, the $`N`$ incidences of the anchor at $`[N,2N)`$, and the remaining $`E-N`$ interior rows at $`[2N,N+E)`$. The raw list has its ordinary vertices first and its anchor at $`N`$. Write $`j_k`$ for the $`k`$-th header bit with bit zero least significant. Replace the two primary inputs $`(b,j_k)`$ by $`(1-j_k,1-b)`$, preserving every other bit. This involution interchanges ordinary raw entries and anchor incidences while fixing the anchor's raw entry and every interior incidence. Any raw entry at an address in $`[2N,3N)`$ maps to an invalid incidence address in $`[3N,4N)`$. All remaining unused entries have value zero. These higher addresses occur only when the common header has $`k+2`$ bits.

The key coupling above therefore gives equal optimized sizes on every outcome. This holds under either convention for signed zero-gate literals. The constructed header always has $k+2$ bits. At most $(N+1)+(N+E)=3N+\delta+1\lt 4N$ of the $8N$ possible tag/header pairs are valid. Thus the density of ones in any output is less than one half. Every nonconstant output depends on at least two inputs and must have an output gate. Signs on primary wires can be absorbed into each consuming gate, even in a basis with no free signs. The zero table is fixed. On a mixed pair, $`S_Y\le S_N`$ would imply the YES-small event entails the NO-small event. The cutoff selector again decides SAT in deterministic polynomial time.

There is a structural reason the sparse layout above gives an exact-promise result. Any square $M$ with $N$ rows, $N$ columns, $E\le2N$, and no isolated vertices has a polynomial-time factor-two cover in either orientation. A spanning forest omits $r=E-2N+c\le c$ edges, where $c$ is the number of components. Starting with a minimum cover in $M$, there are at most $r$ rows that lose all their covering edges in the forest. Add a surviving neighbor for each. This proves $\tau(M)\le\tau(\text{forest})\le\tau(M)+r\le2\tau(M)$, since every component needs a set. Minimum Set Cover on a bipartite forest is computed by tree dynamic programming. For a rooted tree store whether a set vertex is selected and, at an element vertex, whether the parent or at least one selected child covers it. The forest cover works in $M$. Removing the extra universal row gives access to the same optimum in $`G_1`$ or $`G_2`$. Thus this sparse subclass itself admits a polynomial-time algorithm for the factor-four promise.

For the alternative encoding that numbers the edges of $J$ in one public order, assigns the measured parity to each edge (raw or incidence in its own chart), and pads with zeros, both scalar outputs are literally equal under rebasing when the input carries this edge ordering. The same argument applies there with zero additive loss. This distinction records how two gates arise in the original two-list format.


<a id="writers-tagged-incidence-tables--when-the-cutoff-also-depends-on-the-random-keys"></a>

#### When the cutoff also depends on the random keys

The paired tables also give a consequence for randomized cutoffs under a quantitative success condition. Suppose the writer computes each cutoff from the graph, the specified keys and fresh independent coins. Write $d=2$ for the factor-four source layout and $d=0$ for the exact-source signed permutation. Suppose on every YES input $`\Pr[C(H_Y)\le S_Y]\ge p_Y`$, and on every NO input $`\Pr[C(H_N)\le S_N+d]\le p_N`$, with $`p_Y-p_N\ge1/2+\zeta`$ for some fixed $`\zeta\gt 0`$. Then $\mathrm{NP}=\mathrm{RP}$. This includes a perfect-completeness writer with NO acceptance at most $1/3$. The paired sampler must be able to evaluate both cutoffs on the matched arrays. This holds in the model just specified.

For a mixed pair, sample the common vertex keys, rebase the second array and evaluate both cutoffs, using independent additional coins if required. With probability at least $`p_Y-p_N`$ the YES member satisfies its upper bound and the NO member exceeds its lower bound simultaneously. On that event $`S_N+d\lt C(H_N)\le C(H_Y)+d\le S_Y+d`$. Thus the larger sampled cutoff selects the satisfiable child with probability at least $1/2+\zeta$. Repeat independently $O(\zeta^{-2}\log(v+2))$ times at each of the $v$ SAT restriction steps. A majority vote fails on any mixed step with conditional probability less than $1/(4(v+1))$ when the constant is large enough. When both children are satisfiable, either choice works. Verify the final assignment. A satisfiable formula succeeds with probability at least $3/4$, and an unsatisfiable one can never produce a verified assignment.

The deterministic-cutoff proof above needed only $`p_Y\gt p_N`$. For sampled cutoffs the weaker condition by itself does not justify a majority vote. Even with both minima identically two, take three equally likely cutoff pairs $`(S_Y,S_N)=(2,1),(2,3),(0,1)`$. For $d=0$ these realize $`p_Y=2/3`$, $`p_N=1/3`$, and the larger cutoff selects YES on only one of the three outcomes. This example concerns what can be deduced from the pairwise bounds alone.

There is also a direct consequence for deterministic choices of keys. Suppose the two indexed instances induce the same public vertex labels on their common enlarged graph $J$, and the writer grounds those labels by XOR with the label of its own omitted vertex. The displayed coupling is then an identity for the actual outputs on every paired instance. An always-correct polynomial-time reduction of that form, with the corresponding gate margin $d$, makes the deterministic cutoff selector a SAT algorithm. This rules out that particular way of derandomizing the labels unless $\mathrm P=\mathrm{NP}$.


<a id="writers-tagged-incidence-tables--finite-checks"></a>

#### Finite checks

The replay is in the verification appendix. The checker obtains both cover numbers by exact combinatorial search on 81 padded input pairs and checks both index conventions. It independently prints both tagged tables from raw keys and compares every binary header, tag and payload bit, including unused addresses. Its exhaustive tests cover 7,232 short key arrays and 197,120 scalar rows for each mapping. It also verifies the four-variable masks in the two-gate example and exhausts all normalized unrestricted three-input circuits through three gates for the EXACT1 lower bound. The proofs give the unbounded statements.

<a id="writers-layered-tables"></a>

### 3.4  The circuit cost of independent, locally decodable truth-table sections

Suppose a writer colors the rows in each layer of a single Boolean truth table by choosing one of several publicly indexed patterns. If the choices are independent and uniform, the logarithm of the number of possible tables predicts their minimum ordinary circuit size to vanishing relative error. This applies even when the patterns and the number of independent bits change from layer to layer. The local decoding cost and the number of layers matter.


<a id="writers-layered-tables--statement"></a>

#### Statement

Fix an instance $x$ of length $h$. Write $L=2^\ell$ for the number of layers and $u$ for the number of rows per layer. A scalar truth-table address is $(i,t)$, with $0\le t\lt L$ and $`0\le i\lt 2^{\lceil\log_2 u\rceil}`$. Extra row indices output zero. In each layer the public data specify a positive integer $`d_t`$ and an **injective** map

```math
D_t:\{0,\ldots,d_t-1\}\longrightarrow\{0,1\}^{u}.
```

The writer selects an index $`z_t`$ and emits $`H(i,t)=D_t(z_t)_i`$. The hypotheses are uniform algorithms computing $`d_t`$ from $(x,t)$ and the indicated bit from $`(x,t,z_t,i)`$ in time polynomial in $h+\ell$, with $u$ and the maximum bit length of $`d_t`$ polynomial in $h+\ell$. The indexed family of sections and its algorithms are fixed before choosing the padding exponent. We permit a fixed, sufficiently large polynomial padding $`\ell=\lceil A\log_2(h+2)\rceil`$. More precisely, group $`K=2^{\lceil 3\log_2\ell\rceil}`$ consecutive layers, for $h$ large enough that $K\le L$. Require a circuit of at most $L^{1/10}$ gates for computing all $K$ alphabet sizes, their product, its ceiling binary logarithm, and the mixed-radix digit decoder of one group. Require also that the maximum group width and the cost of evaluating a decoded bit are at most $L^{1/10}$. These are sufficient conditions for a given writer. Standard binary arithmetic takes polynomial time in the operand lengths. For fixed uniform local algorithms with the stated bounds, a sufficiently large fixed $A$ makes these conditions hold. Padding here is a property of the family being analyzed. Adding fresh layers to a particular reduction would require a separate correctness proof.

Put

```math
E=\log_2\prod_{t=0}^{L-1} d_t,\qquad e=\lfloor E\rfloor,\qquad
s_0=\left\lfloor\frac{e}{\lceil\log_2 e\rceil}\right\rfloor .
```

Assume $E\ge L$. Write $C(H)$ for the minimum number of gates allowed to use any Boolean function of two inputs, with arbitrary fan-out. For all sufficiently large instances, there is a constant $c$ independent of $x$ and its indices such that

```math
C(H)\ \le\ s_0+c\frac{E\log_2\log_2 E}{(\log_2 E)^2}
\quad\text{for every choice of indices}.
```

For uniform, independent indices,

```math
\Pr[C(H)\le s_0]\ \le
2^{-\Omega(E\log_2\log_2 E/\log_2 E)}.
```

The upper and lower bounds concern ordinary single-output circuits evaluating one input address at a time. They require neither a memory gate nor an oracle.


<a id="writers-layered-tables--packing-a-variable-amount-of-information"></a>

#### Packing a variable amount of information

Within each $`K`$-layer group, write its $K$ indices as the mixed-radix digits of one integer below $`D=\prod d_t`$ for that group. Store the integer in $`w=\lceil\log_2 D\rceil`$ bits. A group with $D=1$ uses no bits. Concatenating the integers costs $P$ bits, with

```math
E\ \le P\ \lt E+L/K .
```

To find the start of the requested group, let $G=L/K$ and $`J=2^{\lfloor(\log_2 G)/2\rfloor}`$. Hardwire the cumulative start offset of each block of $J$ groups. A binary multiplexer for this directory uses $O((G/J)\log(P+1))$ gates. Given the high bits of the requested group number, parallel local circuits compute the widths of the $J$ groups in that block. Add the widths of those preceding the requested group to the directory entry. This costs $O(J(L^{1/10}+\log(P+1)))$ gates using fixed-width adders and gates for the index comparisons. Because $E\ge L$ and $\log P=O(\ell)$, the cost is $O(L^{3/5}+L^{1/2}\log P)$, negligible even on the additive scale $E/(\log E)^2$. The circuit reads an offset determined by $x$ and its address. The directory entries may be hardwired separately into a circuit for each $x$.

Let $`p=\lfloor(\log_2 P)/2\rfloor`$, $W=\lceil P/2^p\rceil$, and let $`w_{\max}\le L^{1/10}`$ bound the width of a group. Arrange the stream as $2^p$ words of $W$ bits padded at the end. Give each word the following $`w_{\max}`$ stream bits as well, using zero beyond the stream. This memory has

```math
M=2^p(W+w_{\max})=P+O(\sqrt P(1+w_{\max})).
```

Integer division by $W$ gives the word address and its starting bit within that word. If the requested group has width zero, use its unique pattern directly. Otherwise the offset is less than $P$, and all the group bits are available in one word, even at a word boundary. A barrel shifter and masks on this one word cost $`O((W+w_{\max})\log(P+1))`$ gates. Recover the required mixed-radix digit by division and remainder, then run its public row decoder. These costs and the extra lookahead storage lie below $E/(\log E)^2$ for all large inputs. Variable alphabet sizes therefore cost $o(E/(\log E)^2)$ extra storage or gates apart from the rounding in the groups, which is already at most $L/K$.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← A conditional reduction to one ordinary MCSP instance, page 4](../02-conditional-reduction/page-4.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 1 of 7 · [Page 2 →](page-2.md)

<!-- navigation:end -->
