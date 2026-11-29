<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 5 · [Page 4 →](page-4.md)

# Part 1. Background: the earlier monograph and the formal circuit model

<!-- navigation:end -->

<a id="rev5--7-the-14-input-benchmark"></a>

#### 7. The 14-input benchmark

Two connected 16-vertex cubic graphs have minimum covers of sizes nine and ten. Their four-mode writer produces 14-input tables interchanged by swapping input wires 0 and 6. Thus they have exactly the same unrestricted circuit minimum, and the verified bounds on that common number are **25 through 84 gates**. The lower certificate excludes every circuit with at most 24 gates. It uses the first point where each input’s path branches or reaches the output, together with lower bounds on derivatives to eliminate the equality cases. An explicit circuit with 84 gates, including 45 nonlinear gates, agrees on all 16,384 rows of each table after the prescribed swap. The earlier 84-gate witness used 47 nonlinear gates. The swap already defeats a common cutoff for these two source instances, whatever their exact minimum. v41, §8

The 25-gate checks concern two different features of a circuit. A *terminal pair* consists of inputs whose paths remain unbranched through their merger and on to the output. The companion and v43 overlap on two pairs. Counting each labelled table/pair combination once gives the following ledger, with zero-based coordinates.

| Source of exclusion | Nine-cover table | Ten-cover table |
|---|---|---|
| v41 | $(0,11),(5,6)$ | $(6,11),(0,5)$ |
| v43 and the companion, shared result | $(4,12),(5,12)$ | $(4,12),(5,12)$ |
| Additional companion recursion | $(10,12),(11,12)$ | $(10,12),(11,12)$ |

This excludes six of the seventeen initially compatible pairs per table, or twelve labelled combinations in total. For the shared two pairs, fixing the other inputs produces two-input cofactors whose full-support masks are $1,2,4,14$, indexing the four entries by $x+2y$. Across these masks both coordinates of the exceptional corner change, as does the majority output bit. A transmitting nonlinear side gate has fixed polarity. Each of those three variations therefore forces a distinct XOR-type gate, one on each pre-merger branch and one on the common suffix. The mixed Boolean derivative equals the conjunction of the nonlinear gates’ enabling literals. Replacing the branches, merger and suffix by that conjunction saves at least five gates. The derivative needs at least 21 gates for either pair, forcing at least 26 gates if the pair is terminal. v43, §8

The companion bounds every first derivative by at least 23 gates. Recursing on possible final groups reduces 30 candidates to 22 per table, including the empty group. This leaves room for a 25-gate circuit without any terminal input. Separately, v43 examines a nonlinear first gate whose two operands are distinct primaries. There are $4\binom{14}{2}=364$ signatures up to output negation, determined by the input pair and its two absorbing values. Restrictions at absorbing inputs and lower bounds on the resulting cofactors eliminate 246 signatures on each table. The 118 nonlinear signatures surviving this first test form the starting set for the coordinate folds and selector below. The affine first-gate tests appear separately. First-gate signatures and terminal pairs describe different aspects of the same circuit, so their exclusions cannot be added to count distinct circuits. Companion, §4 · v43, §8

A search around the 45-nonlinear-gate witness tried 12,692 acyclic substitutions deleting one gate in favor of an existing signal, its complement or a constant. It then allowed one surviving gate to use any binary operation on two admissible donor signals. Full-row sensitivity left 70,846 deletion/receiving-gate choices eligible for repair. None yielded the table. An independently designed 83-gate circuit, a deeper rewrite of this witness, and an untested 25-gate configuration all remain possible. An exact minimum would settle this finite synthesis problem. Levin’s question requires separation on an unbounded NP-hard family. Companion, §4 and verification scope

<a id="rev5--nonlinear-folds"></a>


<a id="rev5--coordinate-folds-and-a-selector-for-nonlinear-first-gates"></a>

##### Coordinate folds and a selector for nonlinear first gates

At 25 gates, the combined tests exclude **267 of the 364 nonlinear first-gate signatures on each table**. This leaves 97 nonlinear signatures, along with the affine cases that survive the tests below. The common minimum remains between 25 and 84 gates.

Write $(i,j,a,b)$ for the gate on primary inputs $i\lt j$ whose output at $(a,b)$ differs from the common output at the other three input pairs. Complementing the gate output preserves that exceptional corner. In a hypothetical 25-gate circuit, let $d$ count the distinct direct consumers of this gate. The 25-gate lower bound precludes dead gates, and the output depends on all 14 inputs, so $d\ge 1$.

A **coordinate fold** replaces $(a,b)$ by $(1-a,b)$ and fixes the other three input pairs, on every assignment of the remaining inputs. One binary gate computes the changed $i$ coordinate. Under this substitution the first gate becomes constant. Delete it and its $d$ direct consumers, which have become unary functions or constants. Their negations can be absorbed into the truth functions of later gates. Thus the folded table has a circuit with at most $25-d$ gates. Folding the $j$ coordinate instead gives the same upper bound. If either fold has a certified lower bound of 25, the proposed first gate is impossible.

The **selector** uses a fresh input $u$. At $u=0$ it forces coordinate $i$ to $1-a$ and retains $j$. At $u=1$ it retains $i$ and forces $j$ to $1-b$. Two binary gates implement these coordinate substitutions. The proposed gate again becomes constant on every address, so the resulting 15-input table has a circuit with at most $26-d$ gates. A lower bound of 26 excludes the signature.

| Test on the 118 signatures surviving the absorbing-input test | Excludes the signature | Forces one direct consumer if the signature occurs |
|---|---:|---:|
| Larger bound from the two coordinate folds, depth one | 3 | 85 |
| Larger fold bound, with depth three where the initial bound is at least 24 | 20 | 68 |
| Selector table, depth one | 12 | 82 |

Eleven of the 12 selector exclusions also occur among the 20 deeper fold exclusions. The selector-only case on the nine-cover table is $(5,11,1,1)$. The two tests therefore eliminate $20+12-11=21$ additional signatures, bringing the total to $246+21=267$. The fan-out columns also describe overlapping sets. All 20 deeper fold exclusions and all 12 selector exclusions were replayed on the second table with independently generated rows. Swapping coordinates 0 and 6 carries the results from one table to the other. [Nonlinear first-gate replay](page-4.md#rev5--nonlinear-fold-replay)

<a id="rev5--affine-first"></a>


<a id="rev5--which-primary-inputs-an-affine-first-gate-must-reuse"></a>

##### Which primary inputs an affine first gate must reuse

On each table, **66 of the 91** unordered pairs of primary inputs have the following property. If a 25-gate circuit starts with XOR or XNOR on that pair, **both inputs must also feed another gate**. The test concerns the consumers of each primary input. The next test counts the consumers of the first gate's output.

To see it, write $`u=x_i\oplus x_j`$. If $`x_i`$ is used only by this first gate, change input coordinates from $`(x_i,x_j)`$ to $`(u,x_j)`$. The original first gate is now a free wire, up to a polarity that can be absorbed into its consumers. The transformed truth table $`f(\ldots,u\oplus x_j,\ldots,x_j,\ldots)`$ has a circuit with one fewer gate. A lower bound of 25 on that table rules out the purported exclusive use in an original 25-gate circuit.

For each of the 182 directed pairs, form that transformed truth table and apply the archived first-branch bound, followed by one level of the terminal-derivative test at equality. With $p=14$ and the archived maximum partition saving $v$, the initial bound is $\max(p-1,2p-2-v)$. Raise it by one when no final group survives the derivative test at that bound. All transformed tables have 14 essential coordinates. The resulting lower bounds are 25 on 132 directed pairs and 24 on 50. The 132 orientations come in 66 complete pairs. The two tables are related by exchanging coordinates 0 and 6. The reproduction in Chapter 10 uses the archived truth tables and bound routines. Benchmark tables and certificate code

<a id="rev5--affine-fanout"></a>


<a id="rev5--fan-out-of-an-affine-first-gate"></a>

##### Fan-out of an affine first gate

A 25-gate circuit for either cubic table **cannot start with XOR or XNOR of its two mode bits**, at zero-based coordinates 12 and 13. For 59 other pairs, an XOR or XNOR first gate must have exactly one direct consumer.

For a proposed pair $i\lt j$, put $`T_c=T|_{x_i=x_j\oplus c}`$ for $c=0,1$. In a 25-gate circuit the first XOR or XNOR becomes constant under either restriction. If it has $d$ distinct direct consumers, each of those gates becomes constant or unary and can be removed as well. A surviving negation can be absorbed into a later binary operation, including the output gate at these arities. The established 25-gate lower bound means a circuit attaining 25 has no dead gate, so $d\ge1$. Thus

```math
\max\{C(T_0),C(T_1)\}\le 24-d. \tag{7.1}
```

Identify the two mode bits by taking $c=0$. All 13 remaining inputs are essential. The first-branch lower bound is 23. At a cap of 23 the certificate begins with four candidate final groups. One derivative level leaves two, and the next leaves none. Hence $`C(T_0)\ge24`$ on both tables, which rules out the proposed XOR/XNOR for any input-wire reuse. The equality restriction also rules out nonlinear first gates on this pair whose exceptional input lies off the diagonal. Some of these signatures may already be counted by the absorbing-input test. [Certificate replay](page-4.md#rev5--benchmark-replay)

| Larger certified bound for the two restrictions | Unordered pairs per table | Direct consumers allowed for a first XOR/XNOR at size 25 |
|---:|---:|---|
| 24 | 1 | Pair excluded |
| 23 | 59 | Exactly one |
| 22 | 26 | At most two |
| 21 | 5 | At most three |

For each pair the calculation drops inessential coordinates and applies the first-branch test with two derivative levels to both restrictions. The four counts exhaust all 91 pairs on each table. The earlier 66-pair test and (7.1) can both constrain the same circuit. The common unrestricted minimum remains in $`[25,84]`$. Completion note, §7

<a id="rev5--other-models"></a>


<a id="rev5--8-oracle-records-lookup-circuits-and-the-github-results"></a>

#### 8. Oracle records, lookup circuits, and the GitHub results


<a id="rev5--what-the-oracle-construction-contributes"></a>

##### What the oracle construction contributes

Ilango starts from bounded-frequency Set Cover. The total table exposes bits of messages and of records for element–set incidences. Knowing a small cover allows a YES circuit to store selected keys and recover each message. The construction and its soundness proof use a random oracle, including an operation for which forward evaluation and finding a suitable preimage play different roles. The published theorem gives a reduction relative to the oracle. Replacing the oracle by a public ordinary circuit changes the resources available on both YES and NO instances. [Ilango, Sections 4, 6 and 7](https://eccc.weizmann.ac.il/report/2023/165/revision/1/download/)

The project has a test for ordinary replacements even when the stored strings are expensive to generate. Fix a sufficiently large power of two $`d\gt 16`$. Use a disjoint union of $`K_{d,d}`$, with vertices as elements and edges as two-element sets. Take $n$ elements, a power of two compatible with the block size. Each element lies in $d$ sets, there are $dn/2$ sets and $dn$ incidences, and the minimum set cover is exactly $n/2$. A perfect matching attains the lower bound from the two-element set size. These are legal NO instances of the gap source.

Let each message and set key have $\lambda=\Theta(\log n)$ bits. Suppose a $`2\lambda`$-bit incidence record can be computed by an ordinary forward circuit of size $o(n\lambda/\log n)$ from the incidence address, the relevant message and key, and at most $\lambda$ nonce bits per incidence. The natural block labels let a circuit compute the set index from the two endpoint coordinates. For each bit position, an ordinary Lupanov lookup stores the corresponding slice of the message, key or nonce array. Here the three array lengths are powers of two. With fixed $d$, the leading lookup cost is the sum of those lengths times $\lambda/\log n$. The circuit runs the forward encoder and selects the requested bit. Thus

```math
C(T)\le(1+3d/2+o(1))\,\frac{n\lambda}{\log n}.
```

The proposed ordinary YES compiler already spends $(2d+o(1))n\lambda/\log n$ on record storage alone. Since $1+3d/2\lt 2d$, its cutoff admits the NO circuit. A different record layout, nonce budget, forward cost or cutoff needs its own analysis. v43, Section 7 · [Shannon–Lupanov synthesis bound](https://www2.cs.sfu.ca/~kabanets/407/lectures/lec4.pdf)


<a id="rev5--a-universal-linear-upper-bound-for-the-polynomialhadamard-writer"></a>

##### A universal linear upper bound for the polynomial–Hadamard writer

A separate lookup argument applies to every labelling of every graph for the univariate writer. Let $Q=2^r$ be its field size. Precompute the $`r`$-bit value $`P_H(x)`$ at its $Q$ addresses. Each coordinate function of $x$ has an ordinary circuit of size at most $(1+o(1))Q/r$. Combining the $r$ coordinate circuits and the dot product with $z$ gives

```math
C(F_H)\le(1+o(1))Q+2r-1=O(N),\qquad 6N\le Q\lt 12N.
```

Together with the orbit count in Chapter 5, this pins the typical gate count to $\Theta(N)$ for each connected host, whether the cover fits or exceeds budget. A label-dependent cutoff must distinguish answers within that scale and handle the exceptional cheap labels. [Shannon–Lupanov bound](https://www2.cs.sfu.ca/~kabanets/407/lectures/lec4.pdf) · Project orbit argument


<a id="rev5--which-circuit-does-the-repository-lower-bound"></a>

##### Which circuit does the repository lower-bound?

At commit a08f53a, the GitHub repository lists fifteen MCSP manuscripts and describes their proofs as unrefereed. One manuscript treats a nonempty class $`A\subseteq\{0,1\}^L`$ closed under bitwise complement. To isolate some member $u$ of $A$, repeatedly query a coordinate on which two survivors differ and retain the smaller nonempty side. At most $`\lfloor\log_2|A|\rfloor`$ coordinates suffice. The same coordinates isolate $\bar u$ with opposite signs. Identifying all those coordinates with one signed variable and leaving the others separate restricts membership in $A$ to the all-equal predicate. Its $2d-3$ gate bound on $d$ essential inputs yields

```math
C(\mathbf1_A)\ge 2L-2\lfloor\log_2|A|\rfloor-1 .
```

In the manuscript’s free-complement convention, take $A$ to be the class of $`L`$-entry tables of size at most $s$. Circuit counting yields the claimed $(2-o(1))L$ bound for the **decision circuit** at $s=o(L/\log L)$. Chen, Li, and Yang explicitly posed this deterministic lower-bound question. A NO graph requires a lower bound on its particular **row function**, which has only $\log L$ address bits. The argument above supplies no transfer between the two tasks. [Repository manuscript](https://github.com/chris-ai1/ai-research/blob/a08f53a9458e4cf03122e010dba2048c9b558fe3/circuit-complexity/results/mcsp/papers/deterministic/main.tex) · [Chen, Li and Yang, CCC 2022, §1.2.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.23/LIPIcs.CCC.2022.23.pdf)

<a id="rev5--selector-lists"></a>


<a id="rev5--combining-mcsp-queries-by-a-selector"></a>

##### Combining MCSP queries by a selector

A proposed way to turn several MCSP queries into one uses a selector. Given $m=2^\ell$ complete tables on the same $q$ data inputs, write the one-bit table $`F(i,x)=f_i(x)`$. The promised YES lists have $`C(f_i)\le s`$ for every $i$. The following obstruction already uses NO lists in which *every* slice exceeds a larger cutoff $h$.

**Proposition.** For every fixed $0\lt \varepsilon\lt 1/3$ and all sufficiently large $q$, put $`m=2^{\lfloor\log_2\log_2 q\rfloor}`$, $s=q-1$, and $h=\lfloor(1-2\varepsilon)ms\rfloor$. Some all-YES list requires more than $(1-\varepsilon)ms$ gates after selection, whereas some all-NO list requires fewer than $(1-\varepsilon)ms$. Both tables depend on all $q+\ell$ inputs. Thus no cutoff determined by $(q,m,s,h)$ separates all promised lists for this writer. The factor approaches the full cost of running all $m$ circuits, since ordinary binary multiplexers always give $C(F)\le ms+3(m-1)$ on YES lists.

**Proof for the YES list.** Consider the read-once chain on the variables in order $\pi(1),\ldots,\pi(q)$, with AND, OR, AND, OR in alternation. Each variable is essential, so this chain costs exactly $q-1$ gates. For a suffix with at least three variables, its leading variable is the unique one with a constant cofactor. For an AND at the root its zero value forces zero. For a variable below the second position, the second variable can be set to one, leaving the leading input free to set either output. If the second variable itself is fixed, its value one again works, and at value zero the remaining suffix can be set to one. Interchanging zero with one and AND with OR gives the corresponding argument at an OR root. Successively fix the recovered leading variable to its transmitting value. This determines the whole order except for the last two variables, which enter a commutative gate. There are consequently $A=q!/2$ distinct functions in this family. Choose a different chain for each of the $m$ slices. The number of different selector tables is $A(A-1)\cdots(A-m+1)$, with base-two logarithm $`(1+o(1))ms\log_2 q`$. Pairwise distinct slices ensure that every selector bit is essential.

A live circuit with $g$ binary gates on $p=q+\ell$ named inputs has a description given by its ordered depth-first traversal. Expand a gate only at its first encounter. Subsequent references to that gate are leaves. The resulting ordered full binary tree has $g$ internal nodes and $g+1$ leaves. There are at most $`\mathrm{Cat}_g16^g(p+g+2)^{g+1}`$ descriptions, allowing all binary operations, all input names, two constants and backlinks to numbered gates. Invalid references only enlarge the count. Summing through $G=\lfloor(1-\varepsilon)ms\rfloor$ gives logarithm at most $`(G+1)\log_2(p+G+2)+O(G+\log G)`$. Since $m=\Theta(\log q)$, this is $`(1-\varepsilon+o(1))ms\log_2 q`$. The YES tables outnumber these circuits.

**Proof for the NO list.** Counting gives a function $u$ on $q-1$ bits of complexity exceeding $h$ for all sufficiently large $q$, since $h=O(q\log q)$ and $2^{q-1}$ exceeds the logarithm of the number of such circuits. Move from the zero table to $u$ one nonzero row at a time, obtaining intermediate tables $`u_j`$. On the $q$ data bits $(b,y)$ put $`v_j(0,y)=u_j(y)`$ and $`v_j(1,y)=\mathrm{parity}(y)`$. The starting function costs $O(q)\lt h$, and the last has complexity exceeding $h$ by restriction to $b=0$. Two consecutive $`v_j`$ differ at just one of their $`q`$-bit rows. A single-row indicator costs at most $q-1$ gates in the full binary basis by absorbing literal polarities into an AND tree. XORing it into the output costs one more gate. Therefore the first $`v_j`$ exceeding $h$ has $`h\lt C(v_j)\le h+q`$. Every $y$ bit is essential on the parity slice. The bit $b$ is also essential at the crossing, since without it $`v_j`$ would equal parity and would cost at most $q-2$. Put $`F_{\rm NO}(i,x)=v_j(x)\oplus\mathrm{parity}(i)`$. Each slice has complexity $`C(v_j)\gt h`$, since complementing a nontrivial output can be absorbed in its final gate. The full table depends on all inputs and costs at most $h+q+\ell\lt (1-\varepsilon)ms$ for sufficiently large $q$.

The proposition concerns arbitrary lists with a common parameter-based cutoff. A SAT reduction could produce correlated lists with a shared small computation on YES or could use a cutoff that depends on the actual list or source. The proposition leaves those possibilities and other table constructions open. Fixed-perturbation and cutoff results, §3

<a id="rev5--research-program"></a>


<a id="rev5--9-a-proof-program-for-ordinary-mcsp"></a>

#### 9. A proof program for ordinary MCSP


<a id="rev5--begin-with-soundness-against-arbitrary-circuits"></a>

##### Begin with soundness against arbitrary circuits

The intermediate goal is **unconditional randomized polynomial-time many-one hardness for ordinary exact MCSP**. Hirahara’s partial-MCSP theorem gives a polylogarithmic gap and soundness against unrestricted computations on the specified records. Extending its small YES decoder to every address of a publicly written table is the difficult step. At the cap below, Theorem 9.6 treats exact completion on the original addresses, Corollary 9.9 treats weak YES agreement, and Theorem 9.10 treats public compression of those addresses. Levin’s question also requires deterministic polynomial time. [Hirahara, Theorems 1.2 and 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/) · Original project strategy

The published construction chooses a formula index $j$, a fair secret bit $b$, a generator seed $z$, and a secret-sharing tuple. The address $x$ encodes $j,z$ and the encrypted shares. Valid labelled records $(x,b)$ can be enumerated in polynomial time. A conflicting pair of labels at one address goes through the source’s immediate-rejection branch. Otherwise let $D$ be the domain of specified addresses and $f$ their labels. All masses below use the source sampler. Under the published uniform-domain normalization these are fractions of $D$. In a presentation with different record weights, compute them from the sampler. Its YES circuit can use the keys associated with a satisfying assignment. On a successful NO reduction output, even a larger circuit cannot obtain more than a small advantage over guessing $b$. [Hirahara, Lemma 8.3 and proofs of Theorems 8.5 and 8.7](https://eccc.weizmann.ac.il/report/2022/119/download/)

Use explicit integer budgets $a$ and $h$ and an advantage bound $`\eta\gt 0`$. On YES, a circuit of size $\le a$ agrees on all of $D$. On good NO outputs, every circuit of size $\le h$ has agreement at most $1/2+\eta$. Choose these parameters in a common Boolean gate basis. When using the program-size version of the soundness statement, describing an $`h`$-gate circuit on $q$ inputs costs $O(h\log(h+q))$ bits. That conversion must fit inside the gap.


<a id="rev5--a-sufficient-retained-row-theorem"></a>

##### A sufficient retained-row theorem

Let a polynomial-time rule choose $R\subseteq D$ without being given a satisfying assignment. Write a single total table $T$ that uses the true labels on $R$ and a constant outside $R$. The following pair of conditions suffices.

1. On YES, the membership predicate of $R$ has an ordinary circuit of at most $h-a-1$ gates. Its existence may use a witness even though the writer chooses $R$ without one.
2. On good NO outputs, the probability mass of $R$ exceeds $2\eta$. Use as the outside bit the opposite of the more frequent label inside $R$.

**Proof.** On YES combine the original decoder $C$ with $`1_R`$. For outside zero use $`C\land1_R`$. For outside one use $`C\lor\neg1_R`$, also one gate in the full binary basis. Both circuits compute every entry. On NO put $`u_i=\Pr[x\in R,b=i]`$. With outside zero, agreement with the source is $`1/2+u_1`$, because every zero is correct and the retained ones are correct. With outside one, agreement is $`1/2+u_0`$. Therefore

```math
\Pr[T(x)=b]=\tfrac12+\max(u_0,u_1)
\ge\tfrac12+\tfrac12\Pr[x\in R]\gt \tfrac12+\eta .
```

Consequently $`C(T)\gt h`$ on good NO outputs. The same cutoff $h$ serves both answers. Source error probabilities must be combined with any additional failure probability to meet the bounded-error requirement. Theorem 9.2 bounds the mass of valid-only masks on the copied alphabet. Corollary 9.7 gives a further consequence of these YES and NO guarantees on the original records at the Chapter 9 cap. Project strategy and proof

**The certified-list criterion.** Enumerate a polynomial-size list of circuits, each with a certified cost at most $h-a-1$. Scan the explicit rows and discard masks that accept an unspecified address or retain probability mass at most $2\eta$. If a mask passes, use the majority rule above. If none passes, emit a fixed NO pair, such as two-input AND at cutoff zero. On good NO inputs both branches reject. Thus only **YES** inputs must be proved to contain a qualifying candidate in the list. For table length $L$, the circuits on $`\log_2 L`$ bits with at most $O(\log L/\log\log L)$ gates form a polynomially enumerable list for each fixed hidden constant. Larger specially constructed masks can be included when the list is short enough and their gate costs are known. Proposition 9.3 gives a complexity consequence of this YES guarantee on the original PCP presentation.


<a id="rev5--why-recognizing-valid-records-costs-gates"></a>

##### Why recognizing valid records costs gates

For a public set of formula indices $J$, retaining *valid records* with $j\in J$ gives mass $`\Pr[j\in J]`$ and positive mass $`\Pr[j\in J]/2`$. An index test alone admits invalid encrypted tuples. An affordable YES circuit must recognize sufficiently many valid tuples with the keys and gates it can use. A witness that decrypts the bit from a few shares need not know whether all the remaining shares are consistent. This distinction already appears with two shares.

A two-share example exposes the cost. Let $H(i)$ be an arbitrary bit array. The only valid records are $(i,b,H(i)\oplus b)$ with label $b$. The middle input wire computes every specified label at zero gate cost. If all invalid rows are filled with zero, fixing the last two input bits to $(1,0)$ gives $H(i)$ itself. The completed function can therefore be arbitrarily difficult as the array grows. The project checked all 8,192 rows across the 256 three-bit-address pad arrays, and the restriction proves the general statement. The example isolates the effect of zero filling. Theorem 9.2 proves an obstruction for an NP-hard presentation of the encrypted records themselves. Worked test

<a id="rev5--valid-records"></a>


<a id="rev5--limits-of-valid-only-masks-in-the-encrypted-record-construction"></a>

##### Limits of valid-only masks in the encrypted-record construction

The following results use Hirahara’s source, encoder and hybrid argument. The copied-alphabet construction, the bound for a constant on invalid records, and the consequence for a certified list are project deductions. Research addendum

Use the source in Hirahara’s Theorem 5.2. Each constraint queries $`D_0`$ distinct positions of a proof over an alphabet. A local accepting answer gives a term of a monotone DNF. Selecting keys at total weight at most $\theta$ can satisfy every DNF on YES instances. On NO instances, even weight $g\theta$ satisfies at most an $\epsilon$ fraction. We use a growing polylogarithmic $g$ and $\epsilon=1/g$, weakening the published gap when necessary. If there are $\nu$ constraints, the construction sets $`\theta=\nu D_0`$. The key for label $a$ at position $x$ has weight equal to the number of constraints querying $x$. Empty local predicates can be rejected at once.

In the ordinary formula secret sharing used here, an OR sends the same bit to each child. An AND of $d$ inputs sends a uniformly random $`d`$-tuple of bits whose XOR is its incoming bit. Leaf occurrences have separate slots, including occurrences assigned to the same party. Thus in a DNF each term’s shares XOR to the common secret. With two or more terms, flipping one active leaf changes the parity of just one term. The resulting plaintext is invalid for **both** possible secrets. This observation uses the active shares and works with or without deterministic padding of the share words. It specifies the standard OR-copy and XOR-splitting implementation allowed by Hirahara’s Lemma 4.5.

The encoder chooses independent random key strings $`f_v`$ of length $`\lambda w_v`$. For formula $j$, seed $z$ and plaintext tuple $s$, denote the record by $x(j,z,s)$. Its ciphertext is $s$ XORed with the Nisan–Wigderson pad bits derived from the participants’ amplified keys. Write $\mathcal D$ for the source distribution on valid records. It chooses $j$ uniformly and the secret $b$ fairly. The notation $x(j,z,s)$ also applies to arbitrary plaintext tuples, which may give invalid addresses. [Hirahara, Lemma 4.5, Theorem 5.2, Lemma 8.3 and Theorem 8.7](https://eccc.weizmann.ac.il/report/2022/119/download/)


<a id="rev5--lemma-9-1-what-a-short-program-can-tell-about-a-changed-share"></a>

###### Lemma 9.1. What a short program can tell about a changed share

With probability $1-o(1)$ over the keys, the following holds simultaneously for every Boolean program $M$ in the budgets below. There is a set $B=B(M)$ of key indices such that

```math
(1-o(1))\lambda w(B)\ \le\ |M|+o(\lambda).
```

If two arbitrary plaintext tuples $s,s'$ for one formula $j$ agree on the parties in $B$, then

```math
\left|\Pr_z[M(x(j,z,s))=1]-\Pr_z[M(x(j,z,s'))=1]\right|\le 2\epsilon .
\tag{9.1}
```

Here $|M|$ is description length in bits. The tuples in (9.1) may be invalid. The program may be chosen after inspecting every key and the entire table.

**Proof.** Condition on the public instance $I$. The concatenation $F$ of the random keys has plain Kolmogorov complexity at least $`\lambda\sum_v w_v-O(\log n)`$ conditional on $I$, except with probability $o(1)$. This is a counting bound, and one such event works for all $M$.

Use Hirahara’s hybrid argument before its final privacy step. For clarity, define $B$ to consist of those keys with $`K(f_v\mid I,M)\le \xi_n\lambda w_v`$, where $`\xi_n=o(1)`$ is chosen to dominate the reconstruction and coding overhead below. Fix $j,s$. Replace pad bits belonging to parties outside $B$ one at a time by independent fair bits. If this changes the program’s acceptance probability by more than $\epsilon$ altogether, some step distinguishes one pad bit with gap greater than $\epsilon/(m\Delta)$, where $m\le\Delta$ parties supply $\Delta$ bits each. Fixing the seed outside that bit’s design set, the independent hybrid bits and a prediction polarity gives a predictor for the amplified key with advantage at least $\epsilon/(2m\Delta)$. A tie in the two evaluations of $M$ can be resolved by a fixed bit chosen by averaging.

To describe the other real pad bits in this predictor, store their truth tables on the intersections of their design sets with the distinguished set. With design-set overlap at most $`p_0`$ this needs $`O(m\Delta\,2^{p_0})`$ bits. The public formula index, plaintext tuple, fixed seed bits and other choices take $O(\log\nu+\log\lambda+\Delta^2)$ further bits, up to logarithmic bookkeeping. In the source parameters $`2^{p_0}=O(\sqrt{w_{\max}\lambda})`$, and $`\lambda\ge(n\Delta w_{\max})^4`$. These descriptions are $o(\lambda)$. Hirahara’s Lemma 8.1 recovers the original key description to within $`o(\lambda w_v)`$ additional bits at this inverse-polylogarithmic advantage, as in the proof of Eq. (12). This contradicts $v\notin B$. The same argument applies separately for every fixed public index and plaintext. It allows the program to depend nonuniformly on the keys.

Consequently each real acceptance probability is within $\epsilon$ of its hybrid probability. In the hybrid, changing shares outside $B$ is exactly invariant because those pads are independent uniform bits. The triangle inequality proves (9.1). Finally, describe $F$ by giving $M$, the identities and short conditional descriptions of the keys in $B$, and all remaining key bits literally. Indexing and self-delimiting overhead is $`O(n\log(n\lambda w_{\max})+\log(|M|+2))=o(\lambda)`$ here. Comparing with the joint incompressibility bound gives the claimed weight inequality. [Hirahara, Lemmas 6.6, 8.1 and 8.3, especially Eqs. (11)–(12)](https://eccc.weizmann.ac.il/report/2022/119/download/)

**Gate accounting.** We use the conservative bit budget $g\theta\lambda/2$. For large inputs Lemma 9.1 then gives $w(B)\le g\theta$. A full-binary-basis circuit on $q$ address bits with $h$ gates has a program description of at most $`2h\lceil\log_2(q+h+2)\rceil+4h+O(\log(q+h+2))`$ bits using the topological gate list and fixed decoding conventions. Choose the gate cap to fit the bit budget, including the constant-length output convention. This gives a cap of order $g\theta\lambda/\log(g\theta\lambda)$. The published YES decoder uses $O(\theta\lambda/\log(\theta\lambda))$ gates. The ratio of these budgets grows with $g$. A mask that fits the smaller spare gate budget also fits the description bound.

On a good NO draw, this accounting also gives the advantage parameter used below. The keys in $B$ satisfy at most an $\epsilon$ fraction of the formulas. On each remaining formula, secret-sharing privacy makes the shares held by $B$ independent of the fair secret. In the hybrid, all other shares are hidden by uniform pads, so the program’s success is $1/2$. Returning to the real pads changes success by at most $\epsilon$, by the hybrid estimate in the proof of Lemma 9.1. Allow success one on the satisfied formulas. Averaging gives at most $1/2+\epsilon+\epsilon/2\le 1/2+2/g$, so $\eta=2/g$ is valid.


<a id="rev5--theorem-9-2-a-hard-family-on-which-dense-inexpensive-masks-fail-on-yes"></a>

###### Theorem 9.2. A hard family on which dense inexpensive masks fail on YES

Replace each alphabet symbol by $t=\lceil g^3\rceil$ copies. A constraint ignores the copy index. Expand it into its ordinary DNF over the enlarged alphabet and give every copy of $(x,a)$ its original weight. A satisfying assignment chooses one copy of its label at each position. Projecting any set of selected copies back to original labels can only decrease its weight, and satisfaction of a copied term implies satisfaction of its original term. Thus the YES budget and the NO gap survive.

This is still a polynomial-length instance of the published record encoder. For the parameters, start Hirahara’s Theorem 5.2 at degree $`\Delta_0=(\log n)^\gamma`$. Choose $0\lt \kappa\lt \alpha$ for its hardness exponent $\alpha$, and set $`g=\lfloor\Delta_0^\kappa\rfloor`$, ignoring finitely many small sizes. Each original term produces $`t^{D_0}`$ terms. The degree becomes at most $`\Delta_0 t^{D_0}`$. Choose the fixed $`\gamma\gt 0`$ so that $`\gamma(1+3\kappa D_0)\lt 1/2`$. The new degree is $O(\sqrt{\log n})$, the key count grows by a polylogarithmic factor, the seed and ciphertext together have $O(\log n)$ bits, and the entire output table can be written in polynomial time. This is a choice of presentation of the probabilistically checkable proof (PCP), followed by Hirahara’s encoder. A different writer could recognize and remove the copies before building its table.

Fix good keys, a program $M$ within the bit budget, and its set $B$. Let $`V_j`$ be the set of participating keys in formula $j$ and let $`J_B`$ consist of those $j$ with $`V_j\subseteq B`$. Every nonempty local predicate involves at least $`t D_0`$ distinct keys. Each key occurs in at most $`w_v`$ different formulas. Counting incidences gives

```math
tD_0 |J_B|\le \sum_{j\in J_B}|V_j|\le w(B),\qquad
\frac{|J_B|}{\nu}\le \frac{g}{t}.
\tag{9.2}
```

Suppose $M$ accepts only valid addresses. For $`j\notin J_B`$, take any valid tuple and flip an active leaf of a party outside $B$. The copied DNF has at least two terms. The modified tuple is invalid for either secret and agrees with the original on $B$. Its acceptance probability is zero. Equation (9.1) bounds acceptance of the original tuple by $2\epsilon$. Therefore, even on a YES input,

```math
\Pr_{\mathcal D}[M=1]\le 2\epsilon+g/t
\le 2/g+1/g^2 \lt 4/g .
\tag{9.3}
```

The certified-list test above uses $\eta=2/g$ and needs mass strictly above $2\eta=4/g$. Equation (9.3) rules out **every** mask at the stated budget, however chosen.

**Constant filling also fails without a separate mask charge.** Suppose a total circuit has value $\beta$ on every invalid address. Apply the argument to its nonbaseline indicator, conditional on the fair secret being $1-\beta$. Write $T$ for its output. Since $b$ is fair,

```math
\Pr[T=b]-\tfrac12
\le\Pr[T\ne\beta,\ b=1-\beta]
\le \epsilon+\frac{g}{2t}\lt 2/g .
\tag{9.4}
```

For $`j\notin J_B`$, a flip outside $B$ gives an invalid tuple on which the output is $\beta$. Equation (9.1) bounds the conditional probability of the other output by $2\epsilon$. For $`j\in J_B`$ use the trivial upper bound one. Averaging and using the fair secret gives (9.4). The circuit may behave arbitrarily on valid inputs. In particular, filling invalid addresses with zero and keeping every valid label produces a table of cost above the cutoff even on YES, since its agreement on valid records is one. Equation (9.4) charges the complete circuit, including any shared computation.

**If only NO requires density.** The sufficient retained-row theorem only asks for a cheap mask on YES and a dense retained set on good NO outputs. On the copied family a polynomial-time rule satisfying both requirements with bounded error at the stated threshold would put $\mathrm{NP}\subseteq\mathrm{BPP}$. Compute the retained mass from the explicit source distribution and accept the source instance if it is at most $4/g$. Good YES outputs have mass below the threshold by (9.3). Good NO outputs have mass above it by the rule’s hypothesis. The source is NP-hard and the random-key failure is $o(1)$. This argument assumes the prescribed rule is used on the copied presentation and that its success probabilities leave the usual bounded-error margin. The single-share extraction below also covers nonconstant labels and the original alphabet under its stated parameters.


<a id="rev5--proposition-9-3-what-the-certified-list-search-would-imply-on-the-original-pcp-input"></a>

###### Proposition 9.3. What the certified-list search would imply on the original PCP input

There is a separate consequence for the original DNF presentation, with no copies added. Suppose a polynomial-time procedure lists polynomially evaluable candidates with a certified program-size bound of $g\theta\lambda/2$ on **every** input, and that a valid-only candidate of mass $`\gt 4/g`$ occurs with bounded high probability on every YES input. Then $\mathrm{NP}\subseteq\mathrm{BPP}$.

**Proof.** First inspect constraints with exactly one accepting local assignment. Inconsistent unique assignments preclude a global satisfying assignment. If these assignments are consistent and their constraints occupy a fraction $`\gt \epsilon`$, their union selects at most one label per position, of weight at most $\theta$. It satisfies more than an $\epsilon$ fraction, excluding the promised NO case. Reject immediately on inconsistency. In the consistent case above the threshold, accept. Both decisions are correct on promised inputs. For the remaining instances, at most an $\epsilon$ fraction of constraints have just one term.

On a good NO key draw, fix any valid-only listed mask and use Lemma 9.1. At most an $\epsilon$ fraction of formulas can have all their participating keys in $B$, since those formulas are satisfied by the assignment $B$ of weight at most $g\theta$. Outside those and the single-term formulas, one missing party supplies a leaf whose flip violates consistency. Acceptance is at most $2\epsilon$ there. The full retained mass is at most $\epsilon+\epsilon+2\epsilon=4/g$. Publicly checking candidate size as specified, containment in the domain, and mass therefore distinguishes the source promise with bounded error. All row checks take polynomial time. A writer that supplies only a table with an existential mask-size guarantee on YES is outside the certified-list hypothesis of this proposition.

Equation (9.1) constrains a decoder even on an individual invalid plaintext. If it is correct on all valid records and a modification of a valid tuple with secret $b$ changes only shares outside $B$, its output on the modified tuple still equals $b$ with probability at least $1-2\epsilon$ over the record seed. The next argument extracts a source assignment from the public table by measuring one bit at a time. It works with seed-dependent choices of the invalid labels.

<a id="rev5--exact-completion"></a>


<a id="rev5--exact-completion-of-the-original-encrypted-records"></a>

##### Exact completion of the original encrypted records

Keep the original addresses, the independent random keys and the weighted monotone-formula promise above. A randomized polynomial-time writer may use the sampled keys and fresh coins. Its YES obligation is to produce, with probability at least $2/3$, one explicit total table $T$ that is correct on every valid record and has an ordinary circuit of at most $h$ gates. The writer need not return that circuit. Theorem 9.6 shows that this YES obligation alone, at the stated cap, is equivalent to $\mathrm{NP}=\mathrm{RP}$. Completion note, §§1–3

Let $n$ count key indices and let $\Delta$ bound formula size as in the encoder. Formula $j$ has $`m_j\le\Delta`$ parties and $`L_j=m_j\Delta\le\Delta^2`$ plaintext bits including padding. The record seed $z$ has $d=O(\log n)$ bits and $\Delta^2=O(\log n)$. The address is $`x(j,z,s)=(j,z,s\oplus\mathrm{pad}_j(z))`$. Use the source error parameter $`\epsilon_0=1/g`$, the published amplifier accuracy $`\epsilon_{\rm amp}=\epsilon_0/(2\Delta^2)`$, and the bit budget $`B_0=g\theta\lambda/2`$. Choose $h$ large enough for the published witness decoder, including format handling, and small enough that a topological description of every circuit of at most $h$ gates fits in $`B_0`$. The growing gap $g$ leaves room for both inequalities. The forward implication below applies at every smaller description-compatible cap as well. [Hirahara, Lemmas 8.1 and 8.3 and Theorem 8.5](https://eccc.weizmann.ac.il/report/2022/119/download/)

Given the keys and $T$, compute the exact seed average $`Q_j(s)=2^{-d}\sum_z T(x(j,z,s))`$ for **every** plaintext $s$. Include party $v$ in $S(T)$ if some formula $j$, bit $i$ belonging to $v$, and tuple $s$ give

```math
\big|Q_j(s)-Q_j(s\oplus e_i)\big|\gt t_*,
\qquad t_*=2\epsilon_{\rm amp}=\frac{1}{g\Delta^2}. \tag{9.5}
```

Enumerating all averages and comparing adjacent tuples takes $`\sum_j 2^{d+L_j}\mathrm{poly}(|I|)`$ time for public source $I$. This is polynomial in the explicit-instance regime. Integer counts suffice for the comparisons.


<a id="rev5--lemma-9-4-the-weight-extracted-from-a-small-circuit"></a>

###### Lemma 9.4. The weight extracted from a small circuit

With probability $1-o(1)$ over the sampled keys, all tables computed by programs $M$ of at most $`B_0`$ description bits simultaneously satisfy

```math
(1-o(1))\lambda w(S(T))\le |M|+o(\lambda). \tag{9.6}
```

In particular, $w(S(T))\le g\theta$ for large instances, including when $M$ is chosen after inspecting the keys.

**Proof.** At a marked bit its pad is $`H(z_{D_i})`$, where $H$ is that party’s amplified key and $`D_i`$ is its Nisan–Wigderson design set. For the fixed plaintext $s$, write $u(z),v(z)$ for the two outputs of $M$ when this pad bit is set to zero and one, respectively, and all other pad bits take their real values. Flipping the plaintext bit interchanges these two choices. Consequently

```math
Q_j(s)-Q_j(s\oplus e_i)
=\mathbb E_z\big[(1-2H(z_{D_i}))(u(z)-v(z))\big]. \tag{9.7}
```

For a positive difference, predict zero when $`u\gt v`$ and one when $`v\gt u`$. Reverse those predictions for a negative difference, and guess fairly on ties. The success probability is exactly $`1/2+|Q_j(s)-Q_j(s\oplus e_i)|/2`$. By averaging, there is a fixing of the seed outside $`D_i`$ and a fixed tie choice that attain at least this success on the uniform bits inside $`D_i`$. A marked bit therefore predicts $H$ with advantage greater than $`\epsilon_{\rm amp}`$. This direct one-bit identity avoids accumulating the coarser error in (9.1) across the plaintext.

Given $I$ and $M$, the predictor can store the other pad-bit tables on their intersections with $`D_i`$, including other occurrences of the same party. At overlap $\rho$ this takes $`O(L_j2^\rho)`$ bits. Giving the formula, bit, plaintext, outside seed and the two prediction choices also costs $o(\lambda)$ in the source parameters, since $`2^\rho=O(\sqrt{w_{\max}\lambda})`$ and $`\lambda\ge(n\Delta w_{\max})^4`$. Hirahara’s Lemma 8.1 now gives $`K(f_v\mid I,M)=o(\lambda w_v)`$. Its decoding overhead consists of the square root of the key length times a polylogarithmic factor, a vanishing entropy fraction of that length, and logarithmic bookkeeping. These bounds are uniform in $v$.

On the joint incompressibility event used in Lemma 9.1, describe all raw keys by storing $M$ once, the indices and short conditional descriptions of marked keys, and all other keys literally. Indices and description lengths cost $`O(n\log(n\lambda w_{\max}+|M|+2))=o(\lambda)`$. Comparing this description with the total raw length gives (9.6). The same event works for all eligible $M$. [Hirahara, Lemma 8.1 and the reconstruction in Lemma 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)


<a id="rev5--lemma-9-5-agreement-on-valid-records-forces-authorization"></a>

###### Lemma 9.5. Agreement on valid records forces authorization

For any key draw and total table, let $`a_j`$ be its probability of predicting the fair secret correctly on valid records of formula $j$. If $S(T)$ fails $`\varphi_j`$, then

```math
a_j\le \tfrac12+\tfrac12 L_j t_*\le \tfrac12+\tfrac1{2g}. \tag{9.8}
```

**Proof.** An unauthorized set has identical share marginals for secrets zero and one. Couple the two valid plaintexts so that the marked parties have identical shares. Transform one plaintext into the other by flipping the differing unmarked bits. There are at most $`L_j`$ flips, each changing the seed average by at most $`t_*`$. Totality defines the average at every intermediate tuple. For a fair secret, $`a_j`$ is one half plus half the difference between the conditional means of $`Q_j`$ for secrets one and zero. This proves (9.8). [Hirahara, secret-sharing privacy and Lemma 4.5](https://eccc.weizmann.ac.il/report/2022/119/download/)

If $`p_S`$ is the fraction of formulas satisfied by $S(T)$ and $A$ is the overall agreement, averaging (9.8) and allowing success one on satisfied formulas gives

```math
A\le\tfrac12+\tfrac{p_S}{2}+\tfrac{1-p_S}{2g}. \tag{9.9}
```

Perfect agreement on every valid record forces $S(T)$ to satisfy every formula. On a promised NO instance, $w(S(T))\le g\theta$ implies $`p_S\le1/g`$ and hence

```math
A\le\tfrac12+\tfrac1g-\tfrac{1}{2g^2}. \tag{9.10}
```


<a id="rev5--theorem-9-6-exact-completion-on-yes-is-equivalent-to-np-rp"></a>

###### Theorem 9.6. Exact completion on YES is equivalent to NP = RP

Run the writer and accept exactly when the extracted set weighs at most $g\theta$ and satisfies every formula. On YES the good-key event and a successful writer trial occur together with probability at least $2/3-o(1)$. Lemmas 9.4 and 9.5 then make the test accept. On NO the source promise forbids any such set, for every choice of keys and every table the writer could emit. The test therefore decides the NP-hard promise with one-sided randomized error, which implies $\mathrm{NP}=\mathrm{RP}$. Finite small sizes and the source’s immediate-rejection branch can be handled directly.

Conversely, assume $\mathrm{NP}=\mathrm{RP}$. Use amplified randomized witness search on the NP predicate for a satisfying assignment of weight at most $\theta$, and verify the resulting assignment. On a successful YES trial the writer knows an authorized set for each formula. Evaluate the witness decoder from Hirahara’s Lemma 8.3 on every address, with a fixed inexpensive test for unused format codes. Decryption followed by the selected linear reconstruction specifies one Boolean value even for invalid ciphertexts. The circuit-size bound for that computation fits the chosen $h$. A failed witness search may emit an arbitrary table. This proves the converse at the stated cap. Completion note, §3

**Corollary 9.7. Writers that change valid labels.** Suppose the YES guarantee is only that $T$ is cheap, and the NO guarantee is agreement strictly greater than (9.10), each with probability at least $2/3$ on the joint draw. Accept when $w(S(T))\le g\theta$. Lemma 9.4 gives completeness and (9.10) gives soundness, placing $\mathrm{NP}\subseteq\mathrm{BPP}$. Amplifying the resulting SAT decision algorithm, searching for an assignment, and verifying it gives $\mathrm{NP}=\mathrm{RP}$ as well. This covers the earlier NO threshold $1/2+2/g$. The direct one-sided certificate in Theorem 9.6 uses its stronger exact-agreement guarantee on YES.

<a id="rev5--short-key-seeds"></a>


<a id="rev5--proposition-9-8-randomness-needed-for-soundness-against-short-programs"></a>

###### Proposition 9.8. Randomness needed for soundness against short programs

Fix a source $I$ with nonempty local access structures. Suppose a fixed uniform generator produces all keys from $I$ and an $`r`$-bit key-generation seed. A program can store $I$ and that seed, regenerate every key, decrypt every participating share at the record seed $z$, and use the reconstruction for all parties. They are authorized for every nonempty formula, including on NO instances. The program predicts every valid label and has description length at most

```math
|I|+r+O(\log(|I|+r+2)). \tag{9.11}
```

Soundness against all unrestricted-time programs of length at most $`B_0`$ therefore requires this upper bound to exceed $`B_0`$ even for one successful draw. A uniformly constructible polynomial-size key list uses only $O(\log(|I|+2))$ bits for its index. In the regime $`|I|=o(B_0)`$, each entry admits the short program above. A deterministic generator has $r=0$. The time needed to regenerate the keys can be large. A deterministic construction for ordinary circuits could still prove its NO gate lower bound by other means. Completion note, §4

<a id="rev5--weak-yes-agreement"></a>


<a id="rev5--corollary-9-9-weak-agreement-on-yes-at-the-original-addresses"></a>

###### Corollary 9.9. Weak agreement on YES at the original addresses

Keep the source, independent keys and gate cap of Theorem 9.6. Let $`g\gt 1`$ and let $A$ denote agreement measured by the valid-record sampler. A randomized polynomial-time writer that, on every YES instance with probability at least $2/3$, produces a total table satisfying both the gate cap and

```math
A\gt A_*(g),\qquad A_*(g)=\tfrac12+\tfrac1g-\tfrac1{2g^2}
```

exists if and only if $\mathrm{NP}=\mathrm{RP}$. This YES guarantee allows arbitrary output on NO instances.

**Proof.** The right side of (9.9) is strictly increasing in $`p_S`$ and equals $`A_*(g)`$ at $`p_S=1/g`$. Agreement above the threshold thus forces the extracted set $S(T)$ to satisfy more than a $1/g$ fraction of the formulas. On a successful YES draw with good keys, Lemma 9.4 also gives $w(S(T))\le g\theta$. Compute the set from the table and the keys, then verify both inequalities on the original formulas. The NO promise forbids that witness for every draw. On YES the two events overlap with probability at least $2/3-o(1)$, enough for an RP algorithm with the usual treatment of small inputs. Conversely, the exact writer from Theorem 9.6 attains $A=1$. Corollary 9.7 uses the same numerical threshold for a different promise, namely high agreement on NO and a small table on YES. Public-compression note, §6

<a id="rev5--public-compression"></a>


<a id="rev5--public-compression-of-the-encrypted-records"></a>

##### Public compression of the encrypted records

Each term in formula $j$ shares the same secret by XOR. Once that bit is known, one leaf in each term is redundant. A public rule might try to remove this redundancy from the *ciphertexts*, so that every address in a shorter table represents a valid record. The following theorem allows the rule to number the records nonlinearly.

Use the weighted DNF source above. Write $`D_0`$ for the fixed number of parties per term, $\nu$ for the number of formulas, $`\theta=D_0\nu`$ and $W=g\theta$. Each party has weight at most $\nu$. For formula $j$, let $`G_j=\mathbb F_2^{L_j}`$ be the ambient space of share words and $`\mathcal V_j\subseteq G_j`$ the subspace of valid plaintexts for either secret. It consists of the words whose term parities agree and whose fixed padding is zero. A fair secret and independent XOR sharings make $v$ uniform on $`\mathcal V_j`$. Its secret is the common parity $`\ell_j(v)`$. Let $`p_j(z)`$ be the pad at public record seed $z$. The valid ciphertexts form the translate $`p_j(z)+\mathcal V_j`$. Independent free padding, if present, is included as an unconstrained coordinate of $`\mathcal V_j`$.

A deterministic polynomial-time algorithm given the source instance $I$, $j$ and $z$ specifies a public map $`E_{j,z}:G_j\to Y_{j,z}`$, independently of the sampled keys. The table address retains $j,z$ and replaces the ciphertext $c$ by $`E_{j,z}(c)`$. The seed, share word and compact address all have $O(\log |I|)$ bits. Choose the gate cap $h$ within the gap in Theorem 9.6 to cover the witness circuit, format handling and one extra XOR in the converse. An encoding with different native address widths can ignore spare bits and output zero on unused formula codes. Describing the small target circuit fits the bit budget $`B_0=g\theta\lambda/2`$, with logarithmic interpreter overhead absorbed by the slack in the weight estimate. [Hirahara, Theorem 5.2 and Lemma 8.3](https://eccc.weizmann.ac.il/report/2022/119/download/)

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 2](page-2.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 3 of 5 · [Page 4 →](page-4.md)

<!-- navigation:end -->
