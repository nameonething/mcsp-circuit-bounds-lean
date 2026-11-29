# Hard restrictions for ordinary MCSP

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/hard-restrictions/README.md)

## Contents

- [1. Main results](#section-1)
- [2. An unsatisfiable root with public restrictions](#section-2)
- [3. Detecting an easy negative output](#section-3)
- [4. Many inequivalent tables at the same cutoff](#section-4)
- [5. Listing representatives deterministically](#section-5)
- [6. One sequence for every reduction](#section-6)
- [7. Substring equality can stay inexpensive](#section-7)
- [8. A cutoff reversal at one length and budget](#section-8)
- [9. How far a translation moves the graph](#section-9)
- [10. Every signed orbit at sixteen vertices](#section-10)
- [11. One verified cover from low-weight queries](#section-11)
- [12. Eliminating impossible cover prefixes](#section-12)
- [13. One cover from bounded alternation](#section-13)
- [14. The fixed edge-incidence table](#section-14)
- [15. Nearby circuit minima, opposite cover orders](#section-15)
- [16. Which changes of edge numbering are covered?](#section-16)
- [17. Checking the results and their scope](#section-17)

<a id="section-1"></a>

## 1. Main results

Levin’s question asks whether every instance of SAT can be mapped in polynomial time to one explicit truth table and a gate cutoff, with satisfiability equivalent to the table having a circuit within the cutoff. This supplement asks what such a reduction would have to produce and which candidate encodings can already be ruled out.

> Under an exponentially secure one-way permutation assumption, one polynomial-time constructible unsatisfiable formula has exponentially many inequivalent hard restrictions at a common cutoff. The same root works for every proposed correct reduction. For any fixed reduction, polynomially many such restrictions can be listed deterministically.

The exponential count is measured in the permutation input length. A linear-size forward circuit makes this length proportional to the number of variables in the sparse root. §§2–6 give the precise statements, including the distinction between a universal root and a universal choice of one restriction.

### Results for specific encodings

**Substring queries.** A grammar-hard binary string can have an inexpensive circuit for every indexed-bit and substring-equality query. A same-length, same-budget pair reverses the ordering of grammar size and circuit size. §§7–8.

**Graph tables.** Nonzero field translations move at least √(Q/8) stored neighbor words. At the first admissible order, every one of the 871,782,912,000 labeled tables lies in a different signed-coordinate orbit. §§9–10.

**Hidden covers.** A polynomial-range forward evaluator suffices to recover a cover as small as the hidden essential support under either low-weight symmetry or a fixed bound on alternations. Both results allow arbitrary gate count. §§11–13.

**Edge-incidence cutoffs.** For the fixed edge-numbered writer in the forwarded argument, a polynomial-time cutoff for every graph and cover budget exists exactly when P=NP. §§14–16 verify the argument and extend it to some budget-dependent numberings.

The replay archive contains full proofs and executable finite checks. The NP-hardness of ordinary MCSP remains open.

<a id="section-2"></a>

## 2. An unsatisfiable root with public restrictions

Fix a polynomial-time constructible permutation f on n bits. Let R be any correct deterministic polynomial-time many-one reduction from SAT to ordinary explicit MCSP. On public data (y,r,c), construct a 3-CNF asserting that some z has f(z)=y and inner product ⟨z,r⟩=c over the two-element field.

| Block | Inputs and constraints |
| --- | --- |
| Left | $x,r$ determine $y=f(x)$ and the flipped inner-product bit $c$. |
| Bridge | Equality clauses connect the public wires $y,r,c$ to $Y,R,C$. |
| Right | The remaining witness $z$ must satisfy $f(z)=Y$ and $\langle z,R\rangle=C$. |

Each binary gate is enforced by at most four clauses, and each cross-block equality uses two binary clauses. All left variables, including gate wires, precede all right variables in the restriction order. A satisfying root assignment would imply z=x by injectivity and then require the two equal inner products to differ.

Fix x and r and consistently assign every left wire. Left gate clauses disappear. Each cross-block equality leaves one right-hand unit clause. The right verifier survives verbatim. The residual clause list can be written from (f(x),r,1−⟨x,r⟩) alone, with identical names, clause order and pins. Flipping the public bit gives a satisfiable formula of exactly the same format.

> This produces $2^{2n}$ consistent restrictions at one specified depth. A reduction that inspects the syntax sees the public pins and verifier. The private preimage appears only in the assignment used to reach that node.

There are O(n+size(f)) variables and clauses. If the forward circuit has O(n) gates, choose n=⌊v/D⌋ for a sufficiently large fixed D and fill out the left block with forced variables to obtain exactly v root variables. To prescribe the size of an individual output formula instead, pad that public formula identically on the positive and negative inputs.

<a id="section-3"></a>

## 3. Detecting an easy negative output

Assume there are fixed λ>0 and rational 0<η≤1 such that, at every sufficiently large n, circuits of size at most $2^{\lambda n^{\eta}}$ invert the permutation on a random image with probability at most $2^{-\lambda n^{\eta}}$. Each permutation has a uniform polynomial-time forward algorithm. The exponent-one case means exponential security in the input length.

Goldreich–Levin gives a constant σ>0 such that the public triples with the correct and flipped inner-product bits differ in acceptance probability by at most $2^{-\sigma n^{\eta}}$ for circuits of size up to $2^{\sigma n^{\eta}}$. The proof in the archive converts a distinguisher into a predictor, uses pairwise-independent parity queries to recover a preimage, and checks it with the forward permutation. [Goldreich and Levin](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf)

For R(F)=(T,s), let p count essential inputs and put L=$`2^{p}`$. A negative output satisfies C(T)>s, where C denotes minimum binary gate count. The public filter reads the original cutoff and counts essential positions by comparing rows.

### Why small outputs reveal the hidden bit

For s≤a $`n^{\eta}`$/log₂(n+2), enumerate the possible gate lists through s. Their number is at most 2 raised to O((s+1)log(p+s+2)), and p=O(log n). For L≤b $n^{\eta}$, all functions have size at most K·L/(p+1) for an absolute constant K, up to rounding. Enumerating up to that bound costs 2 raised to O(L). A malformed output is immediately recognizable.

The synthesis bound follows by splitting off k low inputs with p/4≤$`2^{k}`$≤p/2. Precompute all functions of those k inputs and all minterms on the high inputs. Each high address selects one stored low function. The gate count is $O(2^{2^k}+2^{p-k})=O(L/p)$. Finitely many small arities are direct.

Flag malformed outputs and actual NO cases with a small cutoff or a short essential table. A positive triple never flags. Taking a,b small puts this procedure inside the distinguishing budget. Thus the flag catches at most $2^{-\sigma n^{\eta}}$ of negative seeds. The eventual generator tests only format and the two inequalities, both in polynomial time.

<a id="section-4"></a>

## 4. Many inequivalent tables at the same cutoff

Fix one negative output that passes the size tests. Hardwire its essential table T*, its arity and its original cutoff. On a fresh public triple, run R and accept exactly when the cutoff agrees and the essential table can be transformed to T* by signed input permutation and an optional output complement.

These transformations preserve the ordinary minimum for the nontrivial arities here. A positive triple cannot pass at that cutoff. Trying all $2^{p+1}p!$ transformations already fits inside the distinguishing budget since p=O(log n). Each fixed negative orbit together with its cutoff therefore has probability at most $2^{-\sigma n^{\eta}}$.

> Almost all negative seeds pass the high-parameter tests. Their mass requires $2^{\Omega(n^{\eta})}$ different arity–cutoff–orbit triples. Only polynomially many arities and cutoffs are possible, so one common (p,s) retains exponentially many orbits.

The bound on the number of cutoffs uses s&lt;C(T) on every valid negative and a polynomial-size synthesis bound for an explicitly written table. Each orbit from this counting argument occurs at an actual left-block assignment of the same sparse root.

### Bounds in root variables

With η=1 and a polynomial-time constructible O(n)-gate forward circuit, every sufficiently large v admits an explicit v-variable root with $2^{\Omega (v)}$ inequivalent restrictions in one bin. There s>av/log₂(v+2), L>bv and C(T)>s for suitable positive constants. With a general polynomial-size constructor the conclusion is in n and the root size is poly(n).

Chapter 6 of the supplied monograph obtains existential multiplicity at infinitely many variable counts from deterministic ETH. Here the root is explicit and independent of R, under the separate cryptographic hypothesis. The statement concerns its full fixed-order restriction tree. A solver may recognize the root as unsatisfiable before visiting the designated depth.

<a id="section-5"></a>

## 5. Listing representatives deterministically

The same permutation supplies the search randomness. At a shorter width m, update a 2m-bit state (u,r) to (f(u),r) and emit ⟨u,r⟩. Its emitted bit and next state are indistinguishable from uniform. Indeed the mixture of the positive and flipped public triples is uniform because f is a permutation.

After 2n iterations, use the emitted bits as the long seed for the always-unsatisfiable sampler. A hybrid replacing one bit and next state at a time bounds the difference from uniform by $2n\cdot 2^{-\sigma m^\eta}$. The test circuit must fit the security bound at width m, including all remaining iterations. Set $`m=\lceil(C\log_2(n+2))^{1/\eta}\rceil`$ for sufficiently large fixed C.

Enumerating all $2^{2m}$ seeds and checking the public inequalities finds a qualifying restriction. For η=1 this is polynomial time. For η&lt;1 it takes 2 raised to O($(log n)^{1/\eta}$). A fallback contradiction keeps the generator total at small indices. The original reduction chooses both T and s throughout.

### More than one representative

Fix any desired list size $n^{k}$. There are at most $n^{q}$ high (p,s) bins for some q depending on R. Make the hybrid error below $`n^{-d}`$/2 for d>q+k+3. Testing signed equivalence of two explicit tables takes polynomial time by Luks’s structural-equivalence algorithm. Its circuit-size bound is uniform over all hardwired reference tables. [Luks, Corollary 1.2](https://doi.org/10.1145/301250.301427)

Each high bin and orbit now occupies at most $n^{-d}$ of the short seeds, while the high bins together occupy at least half. Enumerate the seeds and compare representatives pairwise within each bin. Some bin contains at least $n^{k}$ pairwise inequivalent tables. Output its actual depth assignments. This needs no canonical labeling algorithm.

The proof gives exponential multiplicity. Writing an explicit list of prescribed polynomial size is the constructive guarantee. Polynomial-time listing uses η=1, with the constants allowed to depend on R and k.

<a id="section-6"></a>

## 6. One sequence for every reduction

The monograph shows why one fixed polynomial-time unary sequence of unsatisfiable formulas cannot defeat every correct reduction. If its index is polynomially bounded by its output length, its range is decidable in polynomial time. A reduction can recognize that range and return one fixed, small NO there, using any original correct reduction elsewhere.

Under exponential permutation security there is a universal sequence just above this polynomial-time boundary. Let h(n) be any nondecreasing, unbounded, polynomial-time computable integer function with h(n)≤⌈log₂(n+2)⌉. One generator running in $n^{O(h(n))}$ produces a single unsatisfiable formula per n. For every fixed correct R, all sufficiently late terms have s> $`a_{R}`$n/log₂(n+2) and L>$`b_{R}`$n.

### How the sequence is chosen

Enumerate the first h(n) descriptions of clocked writers with threshold constants. An arbitrary description may give a bad test. Use short width m=h(n)⌈log₂(n+2)⌉. On the full multiset of short seeds, count how often each proposed writer fails the two public inequalities or gives malformed output. Keep only tests failing on at most 1/(2h(n)) of the multiset. At least half of the seeds pass every retained test, so choose the first such seed.

Every fixed correct writer has a description with a sufficient clock and sufficiently small thresholds. Its test fails on exponentially few truly random long seeds. The short-seed error is at most 2n·$`2^{-\sigma m}`$, which is eventually below the retention tolerance even after including the long-seed failure probability. Thus that writer’s test is eventually always retained. The construction never needs to determine which machines are correct.

One choice gives runtime $n^{O(log log n)}$. Any fixed finite collection can instead be handled in polynomial time with constants specific to the collection. The universal sparse root on §2 is already polynomial-time constructible because it describes all its branches. Selecting one universal branch is the stronger demand.

The archive also derives an infinite P-printable subset of the complement of every Karp NP-complete language under this same exponent-one premise. The proof uses public output length in place of the MCSP thresholds. [Glaßer, Pavan, Selman and Sengupta, §4](https://cse.buffalo.edu/faculty/selman/properties.pdf)

<a id="section-7"></a>

## 7. Substring equality can stay inexpensive

A straight-line grammar generates a single string. Its size is the sum of the lengths of its right-hand sides. Consider a total scalar table for a binary string w of length n. Its first mode returns w[i]. Its second tests whether the length-ℓ substrings at i and j agree. Invalid indices or intervals return zero. There are O(n³) rows. Chen’s binary hardness construction motivates asking whether these queries force ordinary circuits to expose grammar structure. [Chen, 2026 preprint](https://arxiv.org/abs/2610.32298)

Take n=$`2^{m} -1`$, a primitive element α of the field with $2^{m}$ elements, and a nonzero binary linear functional L. Set w[i]=L($\alpha^{i}$). Its m-bit window starting at i identifies the field element $\alpha^{i}$. For nonzero s, the elements s,αs,…,$`\alpha^{m-1}`$s form a basis, and L cannot vanish on an entire basis. Thus the linear map from a state to its m-bit window has zero kernel.

All n−m+1 nonwrapping factors of length m are different. If a grammar has total right-hand-side length g, it generates at most g(m−1) distinct factors of that length. Follow a factor occurrence down its derivation until it crosses a boundary between two children. The production, one crossed boundary and its offset within the factor specify the factor. There are at most g boundaries and m−1 offsets.

> The word requires grammar size at least (n−m+1)/(m−1), yet the full indexed-bit and substring-equality table has a circuit of size O(m³).

To compute the table, construct $\alpha^{i}$ and $\alpha^{j}$ with m conditional multiplications by hardwired field constants. Each multiplier is a binary linear map with O(m²) XOR gates. For ℓ<m compare the indicated initial segment of the two m-bit windows. For valid ℓ≥m equality is exactly i=j. Binary arithmetic checks the two ends of the intervals. Nonwrapping validity is imposed before returning the result.

<a id="section-8"></a>

## 8. A cutoff reversal at one length and budget

Let t be the least power of two at least $m^{6}$. Some t-bit string has indexed truth-table circuit complexity Ω(t/log t). There are $2^{t}$ possible tables, while descriptions of g full-basis gates on log₂t inputs have O((g+1)log(g+log t+2)) bits. Choose a sufficiently small constant in the lower bound.

Append zeroes to this hard prefix to obtain a string u of length n=$`2^{m} -1`$. Its grammar can write the prefix literally and generate the zero suffix by repeated doubling. Set k=t+4m+4. For large m, u has a grammar within k, and the field word w from §7 has grammar size greater than k.

Fix the table for u to its indexed-bit mode. Fix the high bits of i to zero and the unused arguments to constants. The resulting restriction is the hard prefix table. Consequently C($`T_{u}`$) is Ω(t/log t), whereas C($`T_{w}`$) is O(m³). For all sufficiently large m the grammar-NO table has a strictly smaller circuit than the grammar-YES table.

> No scalar gate cutoff depending only on n and k separates all binary strings for this writer. The obstruction holds even if the cutoff is computationally unrestricted.

The large-circuit prefix is chosen by counting. The argument proves that such a pair exists at every sufficiently large order of this form. The field word and its cheap circuit are explicit given the field constants. The same pair works after adding a bit query for longest common prefix or suffix lexicographic order, since distinct starts first differ within m bits unless a suffix ends earlier.

The full binary-string domain matters. Chen’s anchored reduction produces a restricted set of strings. A positive result on that image would require a circuit lower bound using its anchors, or a projection that recovers a grammar from a small circuit within the source gap. The unrestricted counterexample does not settle that narrower question. [Chen, 2026 preprint](https://arxiv.org/abs/2610.32298)

<a id="section-9"></a>

## 9. How far a translation moves the graph

Replace every edge of a connected simple cubic graph by a three-edge path. The resulting graph H has N vertices. For the least power Q=$`2^{r}`$≥6N, store each vertex’s sorted neighbor labels plus one in three field words, using zero for an empty third slot. These are the coefficients of P of degree below 3N. The table on 2r bits is the scalar product of a mask z with the field word P(x).

The substitution x↦x+c complements selected field-input bits and preserves the ordinary circuit minimum. It is a candidate mechanism for obtaining equal-size tables. It also forces many stored neighbor words to change.

> For every nonzero c, the coefficient array of P(x+c) differs from that of P(x) in at least √(Q/8) words, affecting at least √(Q/8)/3 adjacency rows. This is a necessary condition at every admissible order.

For a characteristic-two vector indexed by binary masks, write $`(Za)_{j} = \sum_{i⊇j} a_{i}`$. If i occurs in the support of a or Za, then |supp a|·|supp Za|≥$`2^{popcount(i)}`$. For an occupied top index split a=(u,v) at one bit, with Za=(Z(u+v),Zv). If the top of u vanishes, both v and u+v have occupied tops. If it is nonzero, both u and v do. Induction and the support triangle inequality give the product bound. For a general occupied index, aggregate by intersection with a maximal occupied superset. The involution Z²=I treats the other support.

Translation by one acts on polynomial coefficients as Z. Scaling x treats every nonzero c. The difference D=P(x+c)+P(x) is invariant under that same translation. At exponent e−1, where e=Q/4−1, its coefficient is $`cp_{e} \ne 0`$ by the source monograph’s occupied-slot calculation. This exponent has r−3 ones. Applying the product bound to D gives the result. Balanced pure polynomials show that this use of one occupied exponent cannot improve the square-root order on its own.

<a id="section-10"></a>

## 10. Every signed orbit at sixteen vertices

At N=16 the only core is K₄. It has 24 automorphisms, each extending uniquely to its double subdivision. Distinct labelings give 16!/24=871,782,912,000 graph tables. No two belong to the same orbit under permutations and complementations of the fourteen input bits and an optional output flip. Each table also has a trivial stabilizer under those operations.

The monograph’s affine-subspace theorem first separates mask from field coordinates. At Q=128 the two possible leading exponents of binary weight five are 31 and 47. The first word is always nonzero. The second is nonzero precisely when the largest graph label is cubic. Taking fifth differences on the annihilator of a dual plane spanned by a,b gives, after an invertible output Frobenius, sG₁²+tG₂ with s≠0, G₁=ab²+a²b and G₂=ab⁴+a⁴b.

If t=0 there are no zero planes. If t≠0 there are 21, covering 63 nonzero covectors. In each of the 18 possible degree-seven polynomial bases, the covector signatures and a complete check of the surviving coordinate permutations force the field permutation to be the identity. For t=0 a separate full check of all 7! permutations gives the same conclusion. Coefficient comparison on the orbit of exponent 31 then forces the mask permutation to be the identity as well.

It remains to exclude a nonzero field translation. Process source rows in descending order so each corresponding target row is fully determined. Require both rows to be legal and sorted, respect all high-label adjacencies already imposed, and admit compatible degree types. All 2,286 modulus/shift cases terminate with zero completions. A second implementation reproduces the counts. At shift zero the stored coefficients identify the graph. A nonzero mask shift cannot have constant scalar projection by the monograph’s degree lemma.

> Every graph at this order has minimum cover 9, within the square-root budget 12. The computation classifies signed symmetries. An equality of ordinary minimum gate counts between inequivalent tables remains possible.

<a id="section-11"></a>

## 11. One verified cover from low-weight queries

Let E map subsets of the N vertices of a public graph to at most M addresses. An unknown decoder gives F=d∘E, with F(∅)=0 and F(e)=1 on every edge. Its essential vertices S form a cover because adding two ignored endpoints to the empty set cannot change the value.

Suppose only that, on physical query sets of size at most K=2⌈log₂(M+1)⌉, F(X) depends on |X∩S| through some unknown Boolean pattern f. The values on larger inputs can be asymmetric. There is a deterministic algorithm polynomial in N and M that returns a verified cover of size at most |S|. It queries E only at weights at most K. If |S| is optimal, the output is a minimum cover.

If f(1)=0, every edge must have both endpoints in S, so the nonisolated vertices give a fallback. Otherwise f(0)=0 and f(1)=1. Guess the first K+1 pattern values, at most O(M²) possibilities. At each prefix of the vertex list, group candidate supports B by their common cardinality h.

For each low-weight input X the predicted vector over candidates is $`v_{X}`$(B)=f(|X∩B|). For a d-set A its signed finite difference over X⊆A is $`a_{d}`$ times the containment indicator [A⊆B]. Here $`a_{d}`$ is the d-th difference of f at zero. Terms cancel on a missing coordinate. With t=min(h,K), take the largest d≤t with $`a_{d} \ne 0`$. The interpolating polynomial P has degree d. Its product P(P−1) is nonzero and vanishes on all t+1 sampled counts. Thus 2d≥t+1 whenever h≥1.

If h≤K, any candidate B can be written as a union of two d-subsets. The product of their containment indicators picks out exactly B. Hence a degree-d containment rank at most M permits at most M(M+1)/2 candidates, by expanding products in a basis. The next page treats h>K and turns the rank argument into actual forward queries.

<a id="section-12"></a>

## 12. Eliminating impossible cover prefixes

For h>K, the chosen degree satisfies d≥⌈log₂(M+1)⌉. On any t distinct Boolean points, squarefree monomials of degree at most ⌊log₂t⌋ span every evaluation vector. In a degree-ordered monomial scan the independent standard monomials form a downset, since a dependence stays a dependence on earlier terms after multiplication by a fresh variable. A retained degree-j monomial therefore requires at least $2^{j}$ retained divisors.

Apply this to M+1 distinct candidate supports. Since they have the same cardinality h, a smaller monomial on A can be lifted to degree d by summing the monomials on its d-element supersets. The multiplier is the positive binomial coefficient choosing d−|A| elements out of h−|A|. Thus the degree-d rank is M+1. Over a prime field larger than N and $2^{K}$, all lifting coefficients and necessary finite differences survive.

If there are more than M² candidates at small h or more than M at large h, find M+1 independent degree-d monomials. Process vertices one at a time, maintaining an actual basis at each degree by adjoining the previous lower-degree basis multiplied by the new coordinate. This avoids enumerating all d-subsets of the vertex prefix.

For each selected monomial query the subsets of its mask. At most (M+1)$`2^{K}`$ queries suffice per round. The finite differences force prediction rank at least M+1. With M addresses, two queried sets at the same real address must have different prediction vectors. Remove every candidate separating that pair. A compatible hidden prefix survives every removal. At least one incompatible candidate disappears per round.

Extend the surviving supports by the next vertex in both ways and repeat. Across pattern guesses, prefix lengths and cardinalities the live pool and total work stay polynomial. Verify final sets directly against the graph and return the smallest cover, including the fallback. The replay tests 124 completions that differ asymmetrically above the observed layers and recovers the same unique six-vertex cover in all cases.

<a id="section-13"></a>

## 13. One cover from bounded alternation

Define the alternation count of F as the largest number of value changes along an increasing chain of vertex subsets. If it is at most k, a second deterministic algorithm uses O($N²M^{k}$) forward calls to return a verified cover of size at most |S|. The predicates on a chain can otherwise be arbitrary. This is polynomial for fixed k and polynomial range.

Let J be the ignored vertices. Inside a current vertex set R, stop when it is independent. Otherwise choose an edge e and seed a dictionary with ∅ and e. Their addresses have opposite hidden labels. For each stored representative try all one-vertex extensions inside R. Insert unseen addresses, and replace a representative only when the new one is strictly larger. Continue until all final representatives have been processed. Their cardinalities increase at most N times per address.

Consider the largest final representative Y with hidden label 1−F(R). It is a proper subset of R. Every ignored vertex in R belongs to Y. If such a vertex were missing, its addition would preserve the label and force a still larger representative of the same label. The reasoning proves the existence of Y without identifying which address has that label.

> Branch on every proper final representative. At least one branch keeps J and changes the hidden value. If that branch stays nonindependent through depth k, it admits another change and contradicts the alternation bound. A recorded independent set must therefore contain J.

Taking the complement of the largest recorded independent set proves the cover bound. For example, the predicate that the count of selected active vertices belongs to a positive interval has at most two changes even if its final value on all vertices is zero. In a five-star replay the first level exposed five ignored leaves and the second found all fifteen.

Earlier work in this project already handles the exact read-once gate optimum and every fixed gate surplus. The two results here use properties of the function and allow unbounded surplus. A fully unrestricted polynomial-time one-cover extractor at arbitrary surplus and bounded graph degree remains open.

<a id="section-14"></a>

## 14. The fixed edge-incidence table

For an edge-numbered triangle-free graph of maximum degree three, let D test equality of two valid edge indices and let A test whether distinct valid edges meet. Two tags select the block in the table below. Invalid codes return zero. Disjoint unions are permitted and the supplied numbering is used throughout.

| Row tag | Column tag 0 | Column tag 1 |
| --- | --- | --- |
| 0 | $D\lor A$ | $D$ |
| 1 | $A$ | $D$ |

> A polynomial-time cutoff s(G,k) that is correct on every labeled graph and every cover budget k for this writer exists if and only if P=NP. It can inspect the whole graph. This verifies the two-grid argument supplied from the side conversation.

For each candidate 3-CNF, construct a graph Gᵢ with cover number aᵢ−bᵢ, where aᵢ is known and bᵢ is its satisfiability bit. Guard the clauses by ¬z and add the unit z. Split width-four clauses with fresh variables. Setting z=0 satisfies everything except the unit, while a fully satisfying assignment exists exactly for a satisfiable input.

A variable of d occurrences gets an alternating cycle on 2d vertices, or a single edge if d=1. Its two maximum independent sets encode its two values. Each clause gets a clique of literal occurrences. Each occurrence has one edge to its private variable slot for the false value. An independent set takes at most each variable maximum and one vertex per clause. All maxima are jointly attainable exactly in the satisfiable case. The all-but-one assignment makes the optimum precisely one smaller otherwise.

Taking complements gives the required cover gap. Double subdivision removes all triangles and increases the cover number by exactly the original edge count. Pad with disjoint single edges, updating aᵢ, until each Gᵢ has the same power-of-two edge count S=$`2^{q}`$.

<a id="section-15"></a>

## 15. Nearby circuit minima, opposite cover orders

Take L=$`2^{ℓ}`$ candidate formulas and form two L×L grids of disjoint components. In row i, the first i+1 cells of the plus grid, or the first L−i of the minus grid, contain copies of Gᵢ. Other cells contain S-edge matchings. With unique satisfiable index i the two cover optima are B₊−(i+1) and B₋−(L−i) for known baselines. The first decreases with i and the second increases.

Number each edge (row i, cell j, local index e). Both tables restrict to the common function $`F((i,e),(i',f))=[i=i']\land A_{G_i}(e,f)`$ by selecting the incidence block and setting j=j′=0. Conversely, either incidence block uses a single copy of F, a test j=j′ and a comparison for cell activity. The remaining blocks use full address equality and the tags. Both minima therefore lie in [C(F),C(F)+Δ] with Δ=20(q+ℓ+1).

For each fixed labeled graph replace the cutoff by its running maximum t(k) over budgets through k. Correctness is preserved. If τ=k the integer minimum lies in (t(k−1),t(k)], with t(−1)=−1. These intervals are ordered and disjoint. For each hypothetical unique index use its predicted plus and minus budgets and keep the index only if the two intervals contain integers within Δ of one another.

> At most Δ+1 indices survive. Along increasing retained indices the chosen integer in the plus interval decreases by at least one and the minus integer increases by at least one. Their difference drops by at least two inside [−Δ,Δ].

Choose a polynomially bounded L>Δ+1. In SAT self-reduction, whenever a batch grows to L, delete one excluded formula and recompute before deleting another. A sole satisfiable formula survives. A batch with multiple satisfiable formulas still has one after a single deletion. The polynomially bounded candidate list decides SAT. Conversely P=NP lets the cutoff decide Vertex Cover directly and return a synthesis upper bound on YES or zero on NO. [Grochow on list pruning](https://arxiv.org/abs/1610.05825)

<a id="section-16"></a>

## 16. Which changes of edge numbering are covered?

On the 32-vertex Möbius ladder, the two six-bit index words and both tag bits are essential. With tags 11, flipping any index bit at (0,0) breaks equality. On equal valid indices the table is ¬b OR c. Fourteen essential inputs require thirteen binary gates. Thus cutoff 12 rejects. The cover number is 17. The only independent 16-sets on the cycle are its two parity classes, both contain antipodal edges, and the ladder has an independent 15-set. The reported 52-gate circuit is an upper bound.

The two-grid theorem normally uses the same graph table at all budgets. Its proof extends when budgets can be partitioned into publicly recognizable classes with a common circuit minimum in each class. Compute the running maximum only over earlier budgets of the candidate’s class. The interval still contains that minimum at the true cover budget. Along each class, the intervals remain ordered and disjoint.

Suppose the plus and minus graphs have at most B₊ and B₋ classes, and every cross-grid pair of relevant minima differs by at most δ. Group hypothetical unique indices by their two predicted classes. Each group retains at most δ+1 rows, so at most B₊B₋(δ+1) rows survive. The same pruning works whenever L exceeds this bound.

For example, suppose the reindexed tables on each grid occupy only polylogarithmically many signed-coordinate orbits across budgets, and every address reindexing relative to the supplied grid and its inverse have multi-output circuits of size at most h, also polylogarithmic. Pairwise explicit-table equivalence finds the classes in polynomial time. Composing with the reindexing on both edge arguments costs at most 2h in either direction. The cross-grid bound becomes δ=Δ+4h, and polynomial L can exceed the bound on survivors. [Luks, Corollary 1.2](https://doi.org/10.1145/301250.301427)

The result concerns all trial budgets and the declared input numbering on the grids, or the controlled changes just described. A writer that freely chooses an unrelated numbering at each budget, or a promise asking for correctness at just one budget, requires a different argument.

<a id="section-17"></a>

## 17. Checking the results and their scope

**Ordinary MCSP.** The public-CNF checker exhausts 340 pairs of positive and negative public triples over four toy permutations. It directly solves the CNFs and checks equality of the restricted and publicly generated clause lists. It also verifies all 512 bit-string/state atoms in five short-stretch hybrids and 8,822 eligible-filter tuples. The finite permutations illustrate the construction. Its security premise is asymptotic.

**Grammars.** The substring checker compares 1,025,650 literal interval answers at degrees two through eight and checks 345 grammar factor witnesses against the boundary encoding. The proof of cutoff reversal uses counting for the hard positive prefix.

**Graph tables.** The first-order census checks 48,006 dual planes across all field bases, all 90,720 one-leading-term coordinate permutations, and every nonzero translation. The portable Python pass and the separately compiled C# search agree on the translation census. The all-orders Pascal lemma also has an exhaustive binary-vector check through four index bits.

**Covers.** The symmetric and alternation programs use only public forward queries in their recovery routines. One independent check evaluates 1,015,808 physical assignments across asymmetric high-layer completions. The alternation replay covers 892 fitting graph/encoder cases through three vertices and includes larger star families.

**Edge-incidence cutoffs.** A fresh implementation checks exact cover optima for 81 guarded formulas, 294,920 grid-table entries including two zero-width controls, and 2,304 single-candidate deletions. The class-sensitive extension also passed 1,024 planted scenarios. Its ordinary size comparison follows from circuit construction and restriction.

### What is still required for a full resolution

The ordinary reduction remains hypothetical throughout the generator and multiplicity theorems. Removing the cryptographic assumption from deterministic hard-output generation at the same scale is open. The grammar obstruction applies to all strings for one writer and leaves the anchor-restricted image open. The graph computation excludes signed equivalences at sixteen vertices, where all covers pass. Larger-order cross-boundary equality of ordinary gate counts, and the unrestricted cover-extraction question, remain open.

The companion archive contains full mathematical notes, the input monograph’s SHA-256, a deterministic replay entry point and file hashes. Source results used here are Chapter 6 and §§4.3 and 5.8 of the supplied monograph. The standard ingredients are the hard-core predicate and explicit truth-table structural equivalence. [Goldreich–Levin](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf) · [Luks](https://doi.org/10.1145/301250.301427)
