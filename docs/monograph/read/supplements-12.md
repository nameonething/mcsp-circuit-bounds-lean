[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-16-section-9"></a>

#### 9. How far a translation moves the graph

Replace every edge of a connected simple cubic graph by a three-edge path. The resulting graph H has N vertices. For the least power Q=$`2^{r}`$≥6N, store each vertex’s sorted neighbor labels plus one in three field words, using zero for an empty third slot. These are the coefficients of P of degree below 3N. The table on 2r bits is the scalar product of a mask z with the field word P(x).

The substitution x↦x+c complements selected field-input bits and preserves the ordinary circuit minimum. It is a candidate mechanism for obtaining equal-size tables. It also forces many stored neighbor words to change.

> For every nonzero c, the coefficient array of P(x+c) differs from that of P(x) in at least √(Q/8) words, affecting at least √(Q/8)/3 adjacency rows. This is a necessary condition at every admissible order.

For a characteristic-two vector indexed by binary masks, write $`(Za)_{j} = \sum_{i⊇j} a_{i}`$. If i occurs in the support of a or Za, then |supp a|·|supp Za|≥$`2^{popcount(i)}`$. For an occupied top index split a=(u,v) at one bit, with Za=(Z(u+v),Zv). If the top of u vanishes, both v and u+v have occupied tops. If it is nonzero, both u and v do. Induction and the support triangle inequality give the product bound. For a general occupied index, aggregate by intersection with a maximal occupied superset. The involution Z²=I treats the other support.

Translation by one acts on polynomial coefficients as Z. Scaling x treats every nonzero c. The difference D=P(x+c)+P(x) is invariant under that same translation. At exponent e−1, where e=Q/4−1, its coefficient is $`cp_{e} \ne 0`$ by the source monograph’s occupied-slot calculation. This exponent has r−3 ones. Applying the product bound to D gives the result. Balanced pure polynomials show that this use of one occupied exponent cannot improve the square-root order on its own.

<a id="supplement-16-section-10"></a>

#### 10. Every signed orbit at sixteen vertices

At N=16 the only core is K₄. It has 24 automorphisms, each extending uniquely to its double subdivision. Distinct labelings give 16!/24=871,782,912,000 graph tables. No two belong to the same orbit under permutations and complementations of the fourteen input bits and an optional output flip. Each table also has a trivial stabilizer under those operations.

The monograph’s affine-subspace theorem first separates mask from field coordinates. At Q=128 the two possible leading exponents of binary weight five are 31 and 47. The first word is always nonzero. The second is nonzero precisely when the largest graph label is cubic. Taking fifth differences on the annihilator of a dual plane spanned by a,b gives, after an invertible output Frobenius, sG₁²+tG₂ with s≠0, G₁=ab²+a²b and G₂=ab⁴+a⁴b.

If t=0 there are no zero planes. If t≠0 there are 21, covering 63 nonzero covectors. In each of the 18 possible degree-seven polynomial bases, the covector signatures and a complete check of the surviving coordinate permutations force the field permutation to be the identity. For t=0 a separate full check of all 7! permutations gives the same conclusion. Coefficient comparison on the orbit of exponent 31 then forces the mask permutation to be the identity as well.

It remains to exclude a nonzero field translation. Process source rows in descending order so each corresponding target row is fully determined. Require both rows to be legal and sorted, respect all high-label adjacencies already imposed, and admit compatible degree types. All 2,286 modulus/shift cases terminate with zero completions. A second implementation reproduces the counts. At shift zero the stored coefficients identify the graph. A nonzero mask shift cannot have constant scalar projection by the monograph’s degree lemma.

> Every graph at this order has minimum cover 9, within the square-root budget 12. The computation classifies signed symmetries. An equality of ordinary minimum gate counts between inequivalent tables remains possible.

<a id="supplement-16-section-11"></a>

#### 11. One verified cover from low-weight queries

Let E map subsets of the N vertices of a public graph to at most M addresses. An unknown decoder gives F=d∘E, with F(∅)=0 and F(e)=1 on every edge. Its essential vertices S form a cover because adding two ignored endpoints to the empty set cannot change the value.

Suppose only that, on physical query sets of size at most K=2⌈log₂(M+1)⌉, F(X) depends on |X∩S| through some unknown Boolean pattern f. The values on larger inputs can be asymmetric. There is a deterministic algorithm polynomial in N and M that returns a verified cover of size at most |S|. It queries E only at weights at most K. If |S| is optimal, the output is a minimum cover.

If f(1)=0, every edge must have both endpoints in S, so the nonisolated vertices give a fallback. Otherwise f(0)=0 and f(1)=1. Guess the first K+1 pattern values, at most O(M²) possibilities. At each prefix of the vertex list, group candidate supports B by their common cardinality h.

For each low-weight input X the predicted vector over candidates is $`v_{X}`$(B)=f(|X∩B|). For a d-set A its signed finite difference over X⊆A is $`a_{d}`$ times the containment indicator [A⊆B]. Here $`a_{d}`$ is the d-th difference of f at zero. Terms cancel on a missing coordinate. With t=min(h,K), take the largest d≤t with $`a_{d} \ne 0`$. The interpolating polynomial P has degree d. Its product P(P−1) is nonzero and vanishes on all t+1 sampled counts. Thus 2d≥t+1 whenever h≥1.

If h≤K, any candidate B can be written as a union of two d-subsets. The product of their containment indicators picks out exactly B. Hence a degree-d containment rank at most M permits at most M(M+1)/2 candidates, by expanding products in a basis. The next page treats h>K and turns the rank argument into actual forward queries.

<a id="supplement-16-section-12"></a>

#### 12. Eliminating impossible cover prefixes

For h>K, the chosen degree satisfies d≥⌈log₂(M+1)⌉. On any t distinct Boolean points, squarefree monomials of degree at most ⌊log₂t⌋ span every evaluation vector. In a degree-ordered monomial scan the independent standard monomials form a downset, since a dependence stays a dependence on earlier terms after multiplication by a fresh variable. A retained degree-j monomial therefore requires at least $2^{j}$ retained divisors.

Apply this to M+1 distinct candidate supports. Since they have the same cardinality h, a smaller monomial on A can be lifted to degree d by summing the monomials on its d-element supersets. The multiplier is the positive binomial coefficient choosing d−|A| elements out of h−|A|. Thus the degree-d rank is M+1. Over a prime field larger than N and $2^{K}$, all lifting coefficients and necessary finite differences survive.

If there are more than M² candidates at small h or more than M at large h, find M+1 independent degree-d monomials. Process vertices one at a time, maintaining an actual basis at each degree by adjoining the previous lower-degree basis multiplied by the new coordinate. This avoids enumerating all d-subsets of the vertex prefix.

For each selected monomial query the subsets of its mask. At most (M+1)$`2^{K}`$ queries suffice per round. The finite differences force prediction rank at least M+1. With M addresses, two queried sets at the same real address must have different prediction vectors. Remove every candidate separating that pair. A compatible hidden prefix survives every removal. At least one incompatible candidate disappears per round.

Extend the surviving supports by the next vertex in both ways and repeat. Across pattern guesses, prefix lengths and cardinalities the live pool and total work stay polynomial. Verify final sets directly against the graph and return the smallest cover, including the fallback. The replay tests 124 completions that differ asymmetrically above the observed layers and recovers the same unique six-vertex cover in all cases.

<a id="supplement-16-section-13"></a>

#### 13. One cover from bounded alternation

Define the alternation count of F as the largest number of value changes along an increasing chain of vertex subsets. If it is at most k, a second deterministic algorithm uses O($N²M^{k}$) forward calls to return a verified cover of size at most |S|. The predicates on a chain can otherwise be arbitrary. This is polynomial for fixed k and polynomial range.

Let J be the ignored vertices. Inside a current vertex set R, stop when it is independent. Otherwise choose an edge e and seed a dictionary with ∅ and e. Their addresses have opposite hidden labels. For each stored representative try all one-vertex extensions inside R. Insert unseen addresses, and replace a representative only when the new one is strictly larger. Continue until all final representatives have been processed. Their cardinalities increase at most N times per address.

Consider the largest final representative Y with hidden label 1−F(R). It is a proper subset of R. Every ignored vertex in R belongs to Y. If such a vertex were missing, its addition would preserve the label and force a still larger representative of the same label. The reasoning proves the existence of Y without identifying which address has that label.

> Branch on every proper final representative. At least one branch keeps J and changes the hidden value. If that branch stays nonindependent through depth k, it admits another change and contradicts the alternation bound. A recorded independent set must therefore contain J.

Taking the complement of the largest recorded independent set proves the cover bound. For example, the predicate that the count of selected active vertices belongs to a positive interval has at most two changes even if its final value on all vertices is zero. In a five-star replay the first level exposed five ignored leaves and the second found all fifteen.

Earlier work in this project already handles the exact read-once gate optimum and every fixed gate surplus. The two results here use properties of the function and allow unbounded surplus. A fully unrestricted polynomial-time one-cover extractor at arbitrary surplus and bounded graph degree remains open.

<a id="supplement-16-section-14"></a>

#### 14. The fixed edge-incidence table

For an edge-numbered triangle-free graph of maximum degree three, let D test equality of two valid edge indices and let A test whether distinct valid edges meet. Two tags select the block in the table below. Invalid codes return zero. Disjoint unions are permitted and the supplied numbering is used throughout.

| Row tag | Column tag 0 | Column tag 1 |
| --- | --- | --- |
| 0 | $D\lor A$ | $D$ |
| 1 | $A$ | $D$ |

> A polynomial-time cutoff s(G,k) that is correct on every labeled graph and every cover budget k for this writer exists if and only if P=NP. It can inspect the whole graph. This verifies the two-grid argument supplied from the side conversation.

For each candidate 3-CNF, construct a graph Gᵢ with cover number aᵢ−bᵢ, where aᵢ is known and bᵢ is its satisfiability bit. Guard the clauses by ¬z and add the unit z. Split width-four clauses with fresh variables. Setting z=0 satisfies everything except the unit, while a fully satisfying assignment exists exactly for a satisfiable input.

A variable of d occurrences gets an alternating cycle on 2d vertices, or a single edge if d=1. Its two maximum independent sets encode its two values. Each clause gets a clique of literal occurrences. Each occurrence has one edge to its private variable slot for the false value. An independent set takes at most each variable maximum and one vertex per clause. All maxima are jointly attainable exactly in the satisfiable case. The all-but-one assignment makes the optimum precisely one smaller otherwise.

Taking complements gives the required cover gap. Double subdivision removes all triangles and increases the cover number by exactly the original edge count. Pad with disjoint single edges, updating aᵢ, until each Gᵢ has the same power-of-two edge count S=$`2^{q}`$.

<a id="supplement-16-section-15"></a>

#### 15. Nearby circuit minima, opposite cover orders

Take L=$`2^{ℓ}`$ candidate formulas and form two L×L grids of disjoint components. In row i, the first i+1 cells of the plus grid, or the first L−i of the minus grid, contain copies of Gᵢ. Other cells contain S-edge matchings. With unique satisfiable index i the two cover optima are B₊−(i+1) and B₋−(L−i) for known baselines. The first decreases with i and the second increases.

Number each edge (row i, cell j, local index e). Both tables restrict to the common function $`F((i,e),(i',f))=[i=i']\land A_{G_i}(e,f)`$ by selecting the incidence block and setting j=j′=0. Conversely, either incidence block uses a single copy of F, a test j=j′ and a comparison for cell activity. The remaining blocks use full address equality and the tags. Both minima therefore lie in [C(F),C(F)+Δ] with Δ=20(q+ℓ+1).

For each fixed labeled graph replace the cutoff by its running maximum t(k) over budgets through k. Correctness is preserved. If τ=k the integer minimum lies in (t(k−1),t(k)], with t(−1)=−1. These intervals are ordered and disjoint. For each hypothetical unique index use its predicted plus and minus budgets and keep the index only if the two intervals contain integers within Δ of one another.

> At most Δ+1 indices survive. Along increasing retained indices the chosen integer in the plus interval decreases by at least one and the minus integer increases by at least one. Their difference drops by at least two inside [−Δ,Δ].

Choose a polynomially bounded L>Δ+1. In SAT self-reduction, whenever a batch grows to L, delete one excluded formula and recompute before deleting another. A sole satisfiable formula survives. A batch with multiple satisfiable formulas still has one after a single deletion. The polynomially bounded candidate list decides SAT. Conversely P=NP lets the cutoff decide Vertex Cover directly and return a synthesis upper bound on YES or zero on NO. [Grochow on list pruning](https://arxiv.org/abs/1610.05825)

<a id="supplement-16-section-16"></a>

#### 16. Which changes of edge numbering are covered?

On the 32-vertex Möbius ladder, the two six-bit index words and both tag bits are essential. With tags 11, flipping any index bit at (0,0) breaks equality. On equal valid indices the table is ¬b OR c. Fourteen essential inputs require thirteen binary gates. Thus cutoff 12 rejects. The cover number is 17. The only independent 16-sets on the cycle are its two parity classes, both contain antipodal edges, and the ladder has an independent 15-set. The reported 52-gate circuit is an upper bound.

The two-grid theorem normally uses the same graph table at all budgets. Its proof extends when budgets can be partitioned into publicly recognizable classes with a common circuit minimum in each class. Compute the running maximum only over earlier budgets of the candidate’s class. The interval still contains that minimum at the true cover budget. Along each class, the intervals remain ordered and disjoint.

Suppose the plus and minus graphs have at most B₊ and B₋ classes, and every cross-grid pair of relevant minima differs by at most δ. Group hypothetical unique indices by their two predicted classes. Each group retains at most δ+1 rows, so at most B₊B₋(δ+1) rows survive. The same pruning works whenever L exceeds this bound.

For example, suppose the reindexed tables on each grid occupy only polylogarithmically many signed-coordinate orbits across budgets, and every address reindexing relative to the supplied grid and its inverse have multi-output circuits of size at most h, also polylogarithmic. Pairwise explicit-table equivalence finds the classes in polynomial time. Composing with the reindexing on both edge arguments costs at most 2h in either direction. The cross-grid bound becomes δ=Δ+4h, and polynomial L can exceed the bound on survivors. [Luks, Corollary 1.2](https://doi.org/10.1145/301250.301427)

The result concerns all trial budgets and the declared input numbering on the grids, or the controlled changes just described. A writer that freely chooses an unrelated numbering at each budget, or a promise asking for correctness at just one budget, requires a different argument.

<a id="supplement-16-section-17"></a>

#### 17. Checking the results and their scope

**Ordinary MCSP.** The public-CNF checker exhausts 340 pairs of positive and negative public triples over four toy permutations. It directly solves the CNFs and checks equality of the restricted and publicly generated clause lists. It also verifies all 512 bit-string/state atoms in five short-stretch hybrids and 8,822 eligible-filter tuples. The finite permutations illustrate the construction. Its security premise is asymptotic.

**Grammars.** The substring checker compares 1,025,650 literal interval answers at degrees two through eight and checks 345 grammar factor witnesses against the boundary encoding. The proof of cutoff reversal uses counting for the hard positive prefix.

**Graph tables.** The first-order census checks 48,006 dual planes across all field bases, all 90,720 one-leading-term coordinate permutations, and every nonzero translation. The portable Python pass and the separately compiled C# search agree on the translation census. The all-orders Pascal lemma also has an exhaustive binary-vector check through four index bits.

**Covers.** The symmetric and alternation programs use only public forward queries in their recovery routines. One independent check evaluates 1,015,808 physical assignments across asymmetric high-layer completions. The alternation replay covers 892 fitting graph/encoder cases through three vertices and includes larger star families.

**Edge-incidence cutoffs.** A fresh implementation checks exact cover optima for 81 guarded formulas, 294,920 grid-table entries including two zero-width controls, and 2,304 single-candidate deletions. The class-sensitive extension also passed 1,024 planted scenarios. Its ordinary size comparison follows from circuit construction and restriction.

##### What is still required for a full resolution

The ordinary reduction remains hypothetical throughout the generator and multiplicity theorems. Removing the cryptographic assumption from deterministic hard-output generation at the same scale is open. The grammar obstruction applies to all strings for one writer and leaves the anchor-restricted image open. The graph computation excludes signed equivalences at sixteen vertices, where all covers pass. Larger-order cross-boundary equality of ordinary gate counts, and the unrestricted cover-extraction question, remain open.

The companion archive contains full mathematical notes, the input monograph’s SHA-256, a deterministic replay entry point and file hashes. Source results used here are Chapter 6 and §§4.3 and 5.8 of the supplied monograph. The standard ingredients are the hard-core predicate and explicit truth-table structural equivalence. [Goldreich–Levin](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf) · [Luks](https://doi.org/10.1145/301250.301427)

<!-- research-reports-end -->
