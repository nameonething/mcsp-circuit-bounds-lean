<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 3 · [Page 3 →](page-3.md)

# Part 4. Graph encodings, equality of minima and SAT self-reduction

<!-- navigation:end -->

<a id="selection-maskedtrace"></a>

### 4.4  The exact Set Cover cost of an additional output

Let the nonempty universe have `n` elements. A nonempty family of sets covers it, and its minimum cover size is τ. An element address j uses ⌈log₂ n⌉ bits. Map every spare address to the first element. Use all binary Boolean gates, free constants, independent free output polarities, and shared wires. Denote the ordinary circuit complexity of a scalar function h by C(h) and the joint gate count of a tuple G by C_multi(G).


<a id="selection-maskedtrace--a-gate-count-with-no-approximation-loss"></a>

#### A gate count with no approximation loss

Given a total truth table h on d data bits u, construct a total vector G on (j,u). For each set S, build a Boolean circuit computing its membership bit M_S(j). Form all d masked inputs M_S(j) ∧ u_i. Run an explicitly constructed circuit for h on those masked inputs. Finally form M_S(j) ∧ h(M_S(j)u). Include as components of G every gate of every block, including the membership circuits. The last gate of block S has value h(u) on j in S and zero elsewhere. A truth-table DNF suffices to build the circuit for h in polynomial time in its explicit size.

Count the distinct gate functions among these components up to complementation, excluding constants and the classes of the primary inputs. Call this count b. It is computable by scanning the explicit bit columns. The size of this entire construction, including the vector truth table and the scan, is polynomial in the size of the Set Cover instance and 2^d.

**Theorem.** The extra gate cost of appending the scalar output h(u) is exactly

    C_multi(G, h) − b = min{C(h), τ − 1},      C_multi(G) = b.

**Proof.** A circuit computing all the named functions must have a gate for each of their b nontrivial classes. Conversely, traverse the original gates in topological order, keeping only the first occurrence of each nontrivial class. A later occurrence or its complement can use the earlier wire. Any input polarity can be absorbed into its consuming binary gate. Constants and primary inputs require no gate. This computes G using exactly b gates.

For the upper bound on the difference, either compute h independently or OR together the last gate of each member of a minimum cover. The latter needs τ−1 extra gates.

Take any circuit for (G,h) with b+e gates. Choose one representative gate for each of the b required classes. Cut those gates out and make their computed functions available as new input wires, applying the recorded polarities. The live output cone for h now uses at most e ordinary gates. A connected scalar cone on g binary gates has at most g+1 distinct input wires, since it has at most 2g incoming edges. The case where the output is itself a wire obeys the same bound. Associate each named input used in the cone with a set S whose original block computed it. Either owner works for a repeated function. Hence at most e+1 owners are used.

If the owners cover the universe, then e ≥ τ−1. Otherwise fix j to an uncovered element. Every used named wire becomes constant in u. The membership wires see a fixed j, every masked input of its owner is zero, and every later gate of that owner sees the same fixed data. Complementation preserves constancy. The remaining circuit computes h(u) in at most e gates. Thus e ≥ C(h) in this case. The two cases prove the identity.

The proof also extracts a cover in polynomial time from any circuit with e<C(h). Evaluate all its gates on the explicit rows, identify the named classes, and return the owners in the live residual cone. The cover has at most e+1 members.

The named-gate argument builds on the evaluation-function construction of Ilango, Loff and Oliveira and its refinement by Lu, Mazor, Oliveira and Pass. The exact identity above uses the same payload behind every mask and makes every wire constant in the payload outside its owner's set. The published results establish randomized hardness for multi-output circuits, including stronger approximate Levin formulations. [Ilango, Loff and Oliveira, §4](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2020.22) · [Lu, Mazor, Oliveira and Pass, §4.2](https://eccc.weizmann.ac.il/report/2024/146/)


<a id="selection-maskedtrace--a-randomized-exact-optimum-encoding-and-its-deterministic-seed"></a>

#### A randomized exact-optimum encoding and its deterministic seed

For a decision budget k with 1 ≤ k ≤ n, use target cutoff b+k−1. Every source YES maps to YES for every payload. A single choice with C(h) ≥ n−1 makes the answer correct for every set system and every k at that universe size, and recovers its optimum from the minimum joint gate count.

Choose 2^d to be the least power of two at least 64n⌈log₂(n+2)⌉ and fill these entries with independent fair bits. There are at most

    (n+1) · 2(d+n+1) · [16(d+n+1)^2]^n

functions of size at most n. Each gate description specifies its two predecessors and one of 16 operations, and a final signed output is selected. The logarithm of this count is (2+o(1))n log₂ n. Therefore the probability that C(h) ≤ n is 2^(−Ω(n log n)). Finite small n can be handled directly. The writer uses O(n log n) random bits independently of the number of sets. On the event above, the additional output realizes τ−1 exactly. Cover recovery from any circuit of cost b+k−1 for k≤n follows from the theorem and C(h)>n. This is a randomized reduction to total **multi-output** MCSP.

A uniform polynomial-time choice of O(log n)-input payloads making the construction exact at all budgets and all sufficiently large universe sizes is equivalent to the existence of a language in E with circuit complexity at least 2^(cℓ) at every sufficiently large length ℓ for some c>0. In the forward direction apply the identity to the system of all singletons. At the NO budget n−1, correctness forces C(h_n)>n−2. This argument still applies if the writer chooses the payload as a function of the entire instance and budget, by using just this explicit singleton family. Let d(n)≤a log₂ n+a. On inputs of length ℓ choose n=2^⌊ℓ/(2a+2)⌋, generate the singleton payload table and return its value addressed by its first d(n) input bits. This takes 2^O(ℓ) time. On all large lengths, the circuit can be restricted to the payload by fixing surplus bits, giving the exponential bound. Conversely if a language in E has that lower bound, generate its whole table on d=⌈(2/c)log₂(n+2)⌉ inputs in poly(n) time. Its circuit size exceeds n on all sufficiently large n. Hardwire the finite exceptions.


<a id="selection-maskedtrace--what-changes-with-one-ordinary-output"></a>

#### What changes with one ordinary output

Consider the coordinate selector B(a,j,u) over the named trace, where a identifies a set and a gate of that set. Append a control bit and write B⁺(0,a,j,u)=B(a,j,u) and B⁺(1,a,j,u)=h(u). If S contains any one element j₀, fix a=a₀ to its final gate and j=j₀. Then B(a₀,j₀,u)=h(u) for every u.

Consequently

    0 ≤ C(B⁺) − C(B) ≤ |a| + |j|.

For the lower bound, fix the control to zero. For the upper bound, start with an optimal circuit for B. On each of the |a|+|j| address wires, use one AND or OR with the control, or its complement, to pass the input on the zero branch and select the corresponding fixed address bit on the one branch. Use the same circuit on the result. This holds independently of the numbering of the output coordinates. With polynomial-size traces the additional scalar gate cost is O(log(input size)). For singleton sets and a hard payload, the joint gate cost increases by n−1. The scalar selector therefore loses the linear increase even on those explicit set systems. The argument concerns this encoding and a comparison of its two minima. It leaves other single-output maps and cutoffs open.


<a id="selection-maskedtrace--allowing-distinct-payloads-at-different-elements"></a>

#### Allowing distinct payloads at different elements

One can avoid using an identical payload at all elements. Set H(j,u)=h_j(u) for an explicit family. Within the block for S, run a circuit for H on the inputs (j,M_S(j)u) and mask the final output by M_S(j). At a fixed j outside S every named block wire remains constant in u. Define b from the new named vector as before. A circuit of size b+e for (G,H) yields at most e+1 owners covering every element j with C(h_j)>e. The proof uses exactly the same residual cone; specializing to any uncovered j would give a size-e circuit for h_j.

In particular, when every h_j requires more than n gates, the increment is again τ−1. For a source budget k, it suffices for the elements with C(h_j)>k−1 to admit no k-set cover on NO. The YES circuit always uses the given cover. For distinct payloads the fixed-address simulation of the common payload no longer follows automatically. A selection circuit routing each input j to an incident S can nevertheless expose H(j,u) as the final gate of that block. Charging that routing circuit, or proving a lower bound against other unrestricted single-output circuits, is a remaining requirement.

<a id="selection-curvewriter"></a>

### 4.5  A deterministic polynomial-length table with a cover decoder

Fix a positive integer h. The construction below takes a graph E on n vertices and a cover budget k. It writes a single ordinary Boolean table and a computable gate budget. Every YES input meets that budget. The public points have no additive relation of total weight at most 2h. This rules out a specific algebraic simplification. It gives no lower bound on arbitrary circuits computing the output bit. In fact the full-log storage cutoff has an explicit family of NO failures when all cover budgets are allowed. Both the construction and that failure matter for evaluating it as a route to Levin's question.


<a id="selection-curvewriter--an-explicit-ordinary-elliptic-curve-and-point-list"></a>

#### An explicit ordinary elliptic curve and point list

For n ≥ 2 choose a power of two λ between n³ and 2n³, and put M=nλ. The M slots index pairs (vertex, seed). Set X=(40hM)^(2h+4). For sufficiently large M, choose the first prime ℓ in [X,2X] for which the multiplicative order of 2 modulo ℓ exceeds floor(X^(1/4)). Such primes exist. A bad prime divides the product of 2^i−1 for 1 ≤ i ≤ X^(1/4), and this product has O(√X) binary digits. It therefore has at most O(√X/log X) prime divisors of size at least X. The interval contains Ω(X/log X) primes by the prime number theorem. Testing all candidates in polynomial time in M suffices. Small orders can be handled individually or by increasing X until a qualifying prime is found. [Rosser and Schoenfeld, prime-counting estimates](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)

Choose the first prime p that is 2+ℓ modulo ℓ² and 3 modulo 4. The Chinese remainder class is coprime to 4ℓ². Linnik's theorem makes p polynomially bounded in ℓ, so sequential primality tests give a deterministic polynomial-time procedure in M. For p>3, elliptic curves over the prime field with trace 3 exist by Waterhouse's Theorem 4.1 because 3 is coprime to p and 9≤4p. Search the nonsingular short Weierstrass models in a fixed order and count points to find one. The resulting group has order p−2, divisible by ℓ exactly once. Put H=(p−2)/ℓ. The image of multiplication by H is a cyclic subgroup of order ℓ. Find its first nonidentity point G and use additive notation. Also p≡2 modulo ℓ, so the smallest d for which ℓ divides p^d−1 exceeds X^(1/4). This is an arithmetic property of the selected parameters. [Xylouris on Linnik's theorem](https://www.impan.pl/shop/publication/transaction/download/product/83078) · [Waterhouse, Theorem 4.1](https://www.numdam.org/item/ASENS_1969_4_2_4_521_0/)

Here is a deterministic polynomial-time way to choose M short-address public points P_j with the advertised relation property. For t in the field, seek a curve point with x-coordinate t. When it exists choose a deterministic square root of the right-hand side, for example its (p+1)/4 power, and project the resulting point by H. Treat the identity and a missing root as failure. For t uniform, a particular nonzero projected point has probability at most H/p<1/ℓ. Indeed each subgroup point has H preimages among all curve points. Exactly H(ℓ−1)/2 of the p horizontal coordinates succeed. The group order is odd, so the nonkernel points come in distinct opposite pairs, one x-coordinate per pair. For large parameters success probability exceeds 2/5.

Begin with all slot indices unassigned. At a stage use a degree-at-most-(2h−1) polynomial over the field to map each remaining integer index j to a candidate t. Uniform coefficients give 2h-wise independent uniform candidates. Assign all valid projected points at once if (i) at least one quarter of the remaining indices become assigned and (ii) among all assigned points, no nonzero integer coefficient vector of ℓ₁ norm at most 2h sums to the identity. To prove that a stage polynomial exists, keep the previously assigned points fixed. Any newly created relation involves a nonzero coefficient of a new point. Condition on all other new field evaluations involved in that relation. At most 2h−1 were fixed, the remaining coefficient is invertible modulo ℓ, and its prescribed nonzero group value has probability less than 1/ℓ. A prescription of zero is impossible for an assigned point. There are at most Σ_{i=1}^{2h}(2M)^i ordered signed strings to test. Discard the zero coefficient vector after cancellation. The total probability of a bad relation is less than 1/20. If R slots remain, the expected number of valid assignments on relation-free trials, counting zero on other trials, exceeds (2/5−1/20)R > R/4. Exhaustively enumerate coefficients and check conditions (i) and (ii). All exponents in the running time are fixed for fixed h.

After O(log M) stages every index has a point. On input j the ordinary circuit evaluates the public stage polynomials in order and takes the first nonfailure. Earlier assigned slots never need the later evaluations. The whole map has polylog(M) Boolean gates since all arithmetic is on O_h(log M)-bit integers, the public coefficient list has polylogarithmic length, and integer addition, multiplication, fixed-exponent powering and elliptic-curve scalar multiplication have polynomial bit circuits. The group points have unique encodings including an identity flag. The full offline enumeration, potentially very expensive, is polynomial in M. It need not be implemented by the gate-bounded YES circuit.


<a id="selection-curvewriter--table-and-common-cutoff"></a>

#### Table and common cutoff

Index the scalar truth table by two vertices v,w and two seeds r,s in [λ]. A nonedge or unused vertex code returns zero. For an edge, let a,b be the unique exponents with P_(v,r)=[a]G and P_(w,s)=[b]G. Return the least significant bit of the ordinary integer representing the x-coordinate of [ab]G. Both exponents are nonzero and ℓ is prime. The writer can enumerate the ℓ subgroup elements once and tabulate all exponents. It then evaluates every row directly. At most 4M² rows are written. This construction has deterministic polynomial running time for each fixed h. The identity [a]P_(w,s)=[b]P_(v,r) gives the endpoint decoder. The proof does not rely on secrecy of the public map or on a cryptographic security assumption. [Diffie and Hellman, New Directions in Cryptography](https://doi.org/10.1109/TIT.1976.1055638)

Let b=ceil(log₂ ℓ). For k≥1 an integral cover of size at most k lets a circuit store kλ exponents of b bits each. From its input the circuit finds an incident covered endpoint, looks up its exponent and computes the shared point with the other public endpoint. Using n dummy-free vertices, vertex membership and ranks in the cover have O(n log n) gates, and even an arbitrary public graph has an O(n²)-gate adjacency lookup. Floor and ceiling conventions affect only the stated upper bounds. For k=0 emptiness of the edge set decides the source directly.

A numerical storage cap with leading constant one is convenient here. Let R(L,b) upper-bound the ordinary gates for a b-bit lookup on the first L addresses, setting other addresses to zero. For L=1 use zero gates. Otherwise let d=ceil(log₂ L), a=min(d,ceil(2log₂(d+1))), W=2^a, B=ceil(L/W), e=max(1,d−2a), J=ceil(W/e). Take the smaller of 3b(2^d−1) and

    2W + 2·2^(d−a) + J 2^e + bB(J+1).

For the second bound compute all suffix and prefix minterms separately, recursively splitting each input block into two nearly equal halves and conjoining one minterm from each. On a block of w bits this costs at most 2·2^w gates, even charging the literal complements: check w≤3 directly and use 2·2^floor(w/2)+2·2^ceil(w/2)≤2^w for w≥4. Partition the W suffixes into groups of at most e. In each group precompute every disjunction of its minterms, using at most 2^e gates by adjoining one minterm at a time. For each data bit and each of the B used prefixes, OR the J selected disjunctions, mask by the prefix minterm, and OR over prefixes. This produces the claimed upper bound. In the regime d→∞ and b=Θ(d), it is (1+o(1))bL/d. Indeed W=Θ(d²), e=d−O(log d), and all the shared terms are lower order. The bound is computable without access to the stored values. It also applies to the truncated logarithms below.

One can set K=R(kλ,b)+D, with D obtained by counting the gates of the routing and group-arithmetic circuit before the exponent lookup is attached. Reserve a standard multiplexer lookup for each of the unknown cover bits and ranks. Their costs are independent of their values. Equivalently for large n take D=100(n+1)²(ceil(log₂(n+1))+1)+(ceil(log₂(p+1))+h+10)^20. The polynomial allows naive binary long division and modular multiplication, square-and-multiply inversion and root extraction, ordinary affine group formulas with identity and doubling cases, fixed-h polynomial evaluation and O(log M) stages. Mechanical gate counting covers the finitely many small sizes. Either convention gives D=o(M) at λ≥n³. The YES implication C(T)≤K then holds at a computable cutoff. Whenever k is a nonzero fixed fraction of n, K=(1+o(1)) kλb/log₂(kλ).


<a id="selection-curvewriter--two-counterexamples-a-proposed-soundness-proof-must-address"></a>

#### Two counterexamples a proposed soundness proof must address

**Public dissociation alone never proves a hard bit.** Even in this very same subgroup, choose a prime P between max(M,2h) and twice that value. Choose a base B>2hP of order O(hP). For j<M define the explicit integer

    a_j = 1 + Σ_{i=1}^h (j^i mod P) B^i .

The public alternative points [a_j]G satisfy exactly the same no-short-relation condition for large M. Each a_j is below ℓ/(2h). A signed relation of total weight ≤2h modulo ℓ thus holds over the integers. Reducing successively modulo B gives zero at each digit because its signed magnitude is less than B. The units digit forces the positive and negative multisets to have the same size l≤h. The next h digits give equality of their power sums modulo P. Newton's identities recover each multiset from its first l power sums in characteristic P>h, a contradiction unless the relation cancelled. Yet these exponents and their products have polylogarithmic circuits. The alternative table is cheap on every graph apart from graph lookup. The argument concerns what the proved algebraic property can certify. It does not identify the exponents of the actual hash-selected family.

**The full-log cap fails near k=n.** This applies to the actual selected family as well as to other cheaply evaluable public points. At each of the M slots store only the high b−t bits of its exponent, with t=floor((log₂ M)/2). On an input slot recover the true exponent by checking all 2^t low parts against the known public point. Use the least matching candidate in [0,ℓ), whose uniqueness follows from the order of G. This takes O(√M polylog M) gates once, in addition to R(M,b−t) storage. Having one recovered exponent suffices to compute the table bit. Thus for the complete graph on n vertices at k=n−2, which has minimum cover n−1, the candidate circuit has size at most

    (1+o(1)) M(b−t)/log₂ M + o(M).

The full-log gate cutoff at k=n−2 is (1+o(1))Mb/log₂ M, with b=Θ_h(log M). The saved t bits per slot give a positive linear-in-M margin. Consequently all sufficiently large such NO inputs map to YES.

**A fixed-fraction NO family.** Baby-step/giant-step search almost quadruples the number of bits that can be omitted in the previous elementary argument. Given its stored high part z and public point P_j, compute Y=P_j−[2^t z]G. Let D=2^ceil(t/2). Hardwire the points [v]G for 0≤v<D and the shifts [−iD]G for 0≤i<ceil(2^t/D). Compare the baby steps to Y+[−iD]G. Matching points recover the low part iD+v, with a range test against 2^t. Include the neutral point and its flag in the unique encoding. The two lists have at most 2D entries in total. Sort them together by encoded point with their type and index, check adjacent opposite-type equal keys, and select the recovered low part. The entries within each list are distinct in the parameter range here. A bitonic sorting network and ordinary group addition take D·polylog(M) gates for fixed h. This bound includes the storage cost of the hardwired lists under the ordinary Boolean circuit convention. [Batcher, sorting networks](https://doi.org/10.1145/1468075.1468121)

Choose t=floor(2log₂ M−B log₂log₂ M), where the fixed constant B is large enough to absorb the polylogarithmic factor. This gives o(M) recovery gates for one input slot. The parameter choice ℓ∈[X,2X] gives b=(2h+4)log₂ M+O_h(1). Thus the entire scalar table has an ordinary circuit of size at most (2h+2+o(1))M on *every graph*. Only one logarithm needs to be recovered for an input edge. At k=floor(αn), the proposed gate cutoff is ((2h+4)α+o(1))M. Consequently the displayed construction fails on the complete graph for every fixed

    (h+1)/(h+2) < α < 1.

In particular, for any fixed multiplicative cover gap 1<g<(h+2)/(h+1), choose α in ((h+1)/(h+2),1/g). For large n the clique then has minimum cover n−1≥gk, yet its table has cost below the YES cutoff. This disproves soundness on the full promise with that gap at the proposed cutoff. A reduction restricted to an image excluding these graphs, a tighter cutoff with a new YES proof, or different tables requires separate analysis.

**Effect of choosing smaller subgroups.** The existence and polynomial-time arguments above also permit X=(40hM)^(2h): the number of signed strings is at most 2(2M)^(2h), and the relation bound is still less than 1/20 for all sufficiently large M. The arithmetic prime arguments need only X→∞. The integer example above still has 2h max a_j<ℓ for large M, since a_j=O_h(M^(h+1)); at equality of the exponents h=1 one can use P≤2M, B=2P+1 and check 2max a_j≤2+4M(4M+1)<(40M)². With the smaller subgroup b=2h log₂ M+O_h(1). If h≥2, the preceding circuit upper bound becomes (2h−2+o(1))M and already defeats the cutoff at every fixed α>1−1/h. At h=1 it suffices to store O(log log M) high bits per slot. Substituting that width in the displayed lookup construction gives o(M) storage gates: the shared minterm and subset terms are o(M), and b'B(J+1)=O(b'M/log M) for a stored width b'=O(log log M). Recovery also costs o(M). Thus every positive constant-fraction cover cutoff of this leaner h=1 construction fails on complete graphs. The subgroup size is a design parameter, so this final statement is specific to the smaller choice of X.

There is another limitation for the multiplicative prime-field variant, even if the public point list is sparse and the group order is polynomially larger than M. In the ordinary circuit model discrete logarithm on all of F_p^* has size p^{o(1)}. Here is an elementary nonuniform argument. Fix a positive integer d≥2 and put y=floor((p−1)^(1/d)). Products of d primes from [y/2,y] lie below p and distinct multisets give distinct integers. There are Ω_d(p/(log p)^d) such products. Store the logarithms of primes ≤y relative to a primitive root. A uniformly random group multiplier sends any input to a uniform group element. By independent repetition and a union bound there exist O_d((log p)^(d+1)) fixed multipliers so that at least one sends each input to an integer whose factors are all ≤y. Hardwire those multipliers and their logarithms. Trial division by primes ≤y, with the required powers checked up to log₂ p, recognizes such an integer and recovers its log in O(y polylog p) gates. Undo the chosen multiplier. The overall bound is p^(1/d) (log p)^O(d) for every fixed d. A subgroup version follows by taking a full-group exponent relative to a suitable primitive root and converting to the subgroup basis by known modular arithmetic. At p=poly(M) this is o(M) gates, even after evaluation of a polylogarithmic-size public point map. Thus ordinary prime-field multiplication cannot supply this writer's linear storage-scale NO bound on a constant-fraction cover gap. The more general elliptic-group construction above does not inherit this prime-field circuit. [Pomerance on smooth numbers and discrete logarithms](https://math.dartmouth.edu/~carlp/PDF/paper104.pdf)


<a id="selection-curvewriter--a-tighter-computable-yes-cutoff"></a>

#### A tighter computable YES cutoff

The same low-bit recovery works at a covered endpoint of a YES instance. In the original subgroup construction put L=kλ, c_h=2h+4. Take t_L to be 2 floor(log₂ L)−B ceil(log₂log₂(2M)), clipped to [0,b−1]. Store the high b−t_L bits of the L exponents of a chosen cover of size ≤k. Unused slots can be filled arbitrarily. For each edge, route to its selected endpoint, evaluate the public point for that endpoint, recover its exponent by the preceding circuit, and multiply the other endpoint's public point by it. This gives a new uniform computable cutoff

    K' = R(L,b−t_L) + charged gates for routing, the two public point evaluations, low-bit recovery, and the final group operations.

A gate count for the fixed ordinary circuit templates suffices. The common routing bound allows unused cover slots; its lookup and equality tests do not depend on the cover itself. For fixed h choose B larger than twice the exponent in the recovery polylogarithm plus four; the value or the actual circuit sizes can be fixed in the writer once and for all. Since λ≥n³ and L≥λ, all terms outside R are o(L) as n grows. At any fixed fraction k=floor(αn) the result is

    K' = ((2h+2)α+o(1)) M.

Every YES table meets K'. The all-vertex circuit proved above has upper bound (2h+2+o(1))M, so comparing these two upper bounds gives no contradiction at α<1. Whether the table exceeds K' on the needed NO instances remains unknown.

The NO implication at this improved cutoff, even restricted to one simple family, would imply an exponential unrestricted circuit lower bound. Take n=2^r, choose λ=n³ and k=floor(αn) for fixed rational 0<α<1. At the complete graph the writer uses q=8r ordinary input bits, has M=2^(4r), and eventually has minimum cover n−1>k. If its tables always satisfy C(T)>K' there, their complexity is Ω(2^(q/2)). A language in E can compute each addressed bit by running the deterministic polynomial-in-M writer on that canonical graph and reading the output. Ignore up to seven additional input bits to give the same Ω(2^(q/2)) lower bound at every sufficiently large length, since fixing constants preserves the original function. This is a consequence of the proposed NO theorem, not an asserted lower bound. A proof limited to a different NP-hard image could avoid the clique premise.

This construction and its algebraic and circuit bounds are paper proofs. The accompanying tiny-curve replay checks table entries, endpoint decryption, low-bit recovery, short-relation avoidance, and the equal-power-sum example on explicitly listed finite parameters. The asymptotic curve search is a proof of polynomial running time and was not run at the very large sufficient parameters.

<a id="selection-exactimage"></a>

### 4.6  The improved elliptic cutoff fails on an exact SAT-to-cover image

Let C count ordinary scalar gates in the full binary basis. This note uses the deterministic writer and its *particular numerical cutoff* K' from the preceding note `CurveWriter.md`. It identifies false positive instances in the image of the usual 3-SAT clause-triangle reduction. The proof uses the ability of an ordinary competing circuit to choose its own storage and recovery parameters.


<a id="selection-exactimage--the-amount-of-slack-in-k"></a>

#### The amount of slack in K'

Write λ for the least power of two at least n³, M=nλ, and b=(2h+4)log₂ M+O_h(1) for the exponent word width. Fix h. At cover budget k let L=kλ. The previous cutoff is at least R(L,b−t), where

    t = 2 floor(log₂ L) − B ceil(log₂ log₂(2M))

with clipping to [0,b−1]. The constant B was chosen greater than 2A+4, where an ordinary circuit recovers t unknown low bits of one exponent at cost at most O_h(2^(t/2) (log M)^A). It uses one public point and the high bits. The two lists in baby-step/giant-step recovery have O(2^(t/2)) entries and a sorting network handles the comparisons. All logarithms in this note are base two.

The stored-word lookup bound in that cutoff is

    R(L,w) = min(3w(2^d−1), K₀(L) + S(L) w),
    d = ceil(log L),  S(L) = ceil(L/W)(ceil(W/e)+1),
    W = 2^min(d,ceil(2log(d+1))),  e=max(1,d−2log W).

Here K₀ is independent of w. For d large, e≤d, so S(L)≥L/d. The first slope 3(2^d−1) also exceeds L/d. Thus for any integers w≥u≥0,

    R(L,w)−R(L,w−u) ≥ uL/d.

This holds even when the minimum changes branches, since both affine choices have slope at least L/d.

Take k=Θ(n) bounded below by a fixed positive fraction, and let u=floor(log log(2M)). The original and new low-part widths t and t+u are within the clipping interval at all large n. Store u fewer high bits per slot for the first k covered vertices. The difference of the two numerical storage bounds is at least uL/d. The recovery charge after increasing the unknown width is

    O_h(L (log M)^(A−(B−1)/2)) = o(L/log M).

The lookup at the covered endpoint now uses R(L,b−t−u) gates. Comparisons, routing, graph lookup, public point evaluation and group arithmetic together use O(n² polylog M + polylog M) gates away from the storage and low-bit recovery. This is o(L/log M) for the chosen λ. A separate table can hold the full exponents for c extra cover vertices. For 1≤c≤n, the previous explicit storage construction gives R(cλ,b)=O_h(cλ): log(cλ) and b are each Θ_h(log M), uniformly in that range. Routing to the extra table and multiplexing two answers has only the overhead already budgeted above. For c=0 discard the extra table.

Consequently, for any sequence c=o(n log log M / log M), a cover of size at most k+c gives an ordinary circuit costing strictly less than R(L,b−t), hence strictly less than the preceding K', for all sufficiently large n. In particular the cutoff accepts every graph with cover gap one above k at a constant-fraction budget. This is a calculation with the stated finite storage template and the previous conservative choice of B. A different optimized numerical cutoff requires a new comparison. The argument does not infer a gap from two expressions with unspecified o(1) errors.


<a id="selection-exactimage--an-actual-3-sat-image"></a>

#### An actual 3-SAT image

For a 3-CNF formula with m clauses on distinct literals per clause, make a graph with three occurrence vertices per clause. Join the three vertices of each clause in a triangle, and add an edge between each pair of opposed literals from different clauses. An independent set chooses at most one occurrence per clause and chooses no pair of opposed literals. Its chosen literals can all be assigned true. Conversely, choose one true literal from every satisfied clause of an assignment. The chosen occurrences are independent. Thus

    minimum cover size = 3m − maximum number of simultaneously satisfiable clauses.

The usual exact reduction sets n=3m and k=2m. Start with all eight 3-clauses on three fixed variables containing every possible sign pattern. Every truth assignment falsifies exactly one. Add m−8 clauses on fresh variables disjoint from the core, all simultaneously satisfiable. For every m≥8 the formula is unsatisfiable and has optimum m−1 satisfied clauses. Its graph has cover size 2m+1 at budget 2m. The storage calculation now proves, for every fixed h and all sufficiently large m, that this genuinely unsatisfiable 3-SAT input maps to an accepted ordinary MCSP instance. Reordering its vertices cannot repair this upper bound because the argument uses only the existence of the cover.

The same reasoning applies to any exact gap-one cover family with k=Θ(n). It does not disprove the writer at the same cutoff on a preceding *constant-gap* hard reduction. Dinur and Safra, for example, prove hardness at two normalized cover fractions separated by a positive constant. The additive error in the present calculation is sublinear. [Dinur and Safra, Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v162-n1-p08.pdf)

<a id="selection-maskedkernel"></a>

### 4.7  What a graph-independent kernel must prove on a hard reduction image

Let n be the number of vertices, λ the least power of two at least n³, M=nλ, and let F_n(v,w,r,s) be the complete public elliptic kernel of `CurveWriter.md`, evaluating the shared-point bit at every valid pair. Give it any fixed value, for example zero, at invalid addresses. For every graph G the writer's table is exactly

    T_G(v,w,r,s) = A_G(v,w) AND F_n(v,w,r,s).

Here A_G tests a valid edge. It has O(n²) ordinary gates by a table lookup on the two vertex addresses. This equality uses the fact that the curve, public points, and selected bit depend only on n. It also applies far beyond the particular group construction to any deterministic uniformly evaluable kernel and cheap Boolean edge mask.


<a id="selection-maskedkernel--image-specific-soundness-still-forces-a-fixed-hard-language"></a>

#### Image-specific soundness still forces a fixed hard language

For every graph on n vertices, C(F_n) ≥ C(T_G)−C(A_G)−1. If even one graph at that vertex count has T_G above a cutoff at least c n⁴ with fixed c>0, then the same graph-independent F_n requires Ω(n⁴) gates. This applies to the improved cutoff K' on a constant-fraction cover budget, separately from the exact-reduction counterexamples in `ExactImage.md`. It does not require finding or encoding the hard graph.

To obtain a single uniform language in E despite arbitrary graph sizes, let Q=9p. On p parameter bits read n−1; require 2^(p−1)<n≤2^p. Read two p-bit vertices and two 3p-bit seeds on the remaining 8p bits. Return zero for invalid codes and otherwise evaluate F_n. This takes 2^O(Q) time since the writer is deterministic polynomial in n for fixed h. For an n witnessing the bound, fix the parameter and any unused leading seed bits. The restricted function on valid input codes (including the chosen zero padding) equals F_n, so the language requires Ω(2^(4Q/9)) gates at that length. Define other input lengths by ignoring at most eight additional bits. An unbounded sequence of normalized NO instances with sound outputs implies this exponential lower bound infinitely often. If a normalized NO size occurs in every sufficiently large dyadic interval, it holds at every sufficiently large length, with a constant-factor padding loss. Neither implication assumes a fast generator for the NO inputs.

There is a more economical variant if the writer itself first rounds the vertex set up to N=2^p and uses λ=N³ and the common kernel for N, filling unused vertices with isolates. Any normalized graph in the interval with soundness at a positive-constant-fraction cutoff must force Ω(N⁴) gates for that one kernel on 8p bits. Under the same frequency hypotheses, the exponential lower-bound scale for the uniform language is Ω(2^(Q/2)). This change of writer is needed for the sharper arity accounting unless the required hard n are already explicit.

These are implications about this graph-masking architecture. The general deterministic polynomial-time reduction question does not impose such a factorization. [Murray and Williams, Theorems 1.6–1.8](https://www.theoryofcomputing.org/articles/v013a004/v013a004.pdf)


<a id="selection-maskedkernel--a-distributional-lower-bound-cannot-be-imported-at-arbitrary-accuracy"></a>

#### A distributional lower bound cannot be imported at arbitrary accuracy

Let μ be any probability law on the full inputs of T_G, with arbitrary dependence between its edge addresses and seed addresses. A circuit equipped with the exponents of any k selected vertices evaluates T_G exactly on each incident edge. It also returns zero on every nonedge and invalid code. On the remaining valid edges give it whichever constant is correct more often, using a single nonuniform bit.

For a uniformly chosen k-subset U of n vertices, each fixed edge has both endpoints outside U with probability

    (n−k)(n−k−1)/(n(n−1)).

Average over U and the input. Some U has μ-mass on missed edges at most this value times μ(valid edge). Choosing the better residual constant reduces the error by at least a factor of two. The needed routing, the two membership tests, the selected exponent reads and the residual constant fit the original K' at every sufficiently large fixed normalized budget. Indeed the storage refinement in `ExactImage.md` saves at least floor(log log(2M))kλ/ceil(log(kλ)) gates at zero extra cover size; this dominates the extra routing and recovery costs. The proof requires no cover assumption on G. It follows for every graph and every μ that some ordinary circuit within that cutoff has error at most

    μ(valid edge) · (n−k)(n−k−1)/(2n(n−1)).

For example, at k=2n/3 this gives error ≤1/18 when n is a multiple of three. A claim that all such circuits have prediction probability only 1/2+o(1) would fail even on an NP-hard promise image. Exact NO lower bounds, which allow some rows to be missed at arbitrarily small positive probability, do not follow from this observation and are not excluded by it.

For a specific graph one may replace random vertex selection by the optimum against the chosen edge weights. For nonempty E define

    v_k(G)=min_(μ on E) max_(|U|=k) Pr_(e drawn from μ)[e intersects U].

Finite linear-programming duality also gives v_k=max_(π on k-subsets) min_(e in E) Pr_(U drawn from π)[e intersects U]. For every μ there is a ≤K' circuit with success at least (1+v_k(G))/2 on any endpoint-decodable bit table of the specified cost (arbitrary conditional seed law). Moreover v_k(G)=1 exactly when G has a size-k cover. If no such cover exists, the uniform edge law leaves at least 1/|E| mass uncovered for every U. This last characterization concerns just strategies that store selected endpoint keys. General gate-bounded circuits can use other strategies.

<a id="selection-nativerestrictions"></a>

### 4.8  SAT in a restricted range of the ordinary full-basis generator

Model. U is the tagged one-bit-stretch function implemented in tagged_range.py,
using the same b2_range.py and pad_mcsp.py as the prior MCSP release. On a
valid arity m and budget G <= 2^m/(8m), it copies the m-bit tag and evaluates
a topologically ordered scalar circuit on all N=2^m addresses. There are G
gate slots with two operands and an arbitrary four-bit binary operation. An
invalid payload gives the zero table. Every size-at-most-G ordinary circuit
has a legal payload. A seed has m+N-1 bits and an output has m+N. Ordinary
range membership is polynomial-time many-one equivalent to ordinary MCSP.


<a id="selection-nativerestrictions--1-one-contiguous-prefix"></a>

#### 1. One contiguous prefix

Prefix range asks, on input (p,y), whether y has a U-preimage starting with
p. This language is in NP, since any witness has exactly |y|-1 bits and U
can be evaluated in polynomial time. It is NP-hard even on constant-one
table bodies. Densely number the v occurring variables of a normalized 3-CNF
with c clauses. Reserve v unrestricted initial gate slots. Append two OR
gates per clause with the signs folded into the gate truth tables, c-1 AND
gates to take their conjunction, then OR the result with itself. Select
this last gate. The suffix only reads the v witness signals and its own
intermediate wires. Use a dummy witness slot for a constant formula.

Put G=v+3c in the nonempty case. Take the least m>=2 with 8mG<=2^m.
Then N=O(G log(G+2)). The fixed output selector, suffix gate fields, padding
and tag form one literal bit prefix, because the field for gate zero is
serialized least significantly. A satisfying assignment can be installed
with constant gates in the free slots. On every row of every legal seed,
the free wires give an ordinary assignment. A single true output row
therefore implies satisfiability. Malformed seeds never give the all-one
target. Replacing the final OR opcode 1110 by 1111 changes exactly one
fixed raw bit and makes every legal witness block succeed on any formula.

More generally, an address-oblivious suffix using r unrestricted boundary
signals of this kind reaches the all-one table iff the Boolean function
it computes on those signals is satisfiable. All constant r-bit settings
are attainable by constant gates and one accepting address supplies the
converse. Evaluating the suffix on all 2^r assignments decides the instance.
If a different target is computable in the v free slots, changing the
designated output field to point to that computation (including a permitted
output polarity) defeats a suffix-only check with that kind of override.


<a id="selection-nativerestrictions--2-source-data-in-the-target-one-mask-for-each-pair-of-input-dimensions"></a>

#### 2. Source data in the target, one mask for each pair of input dimensions

Here a pattern has 0, 1 and ? positions. A legal seed agrees at every fixed
position. For each variable count v and clause count c there is ONE uniform
pattern, independent of the formula. In each of the first L+v gate fields
only the bit for opcode input (0,0) varies. All later bits and wiring are
fixed. This uses a mask, which is more general than a contiguous prefix.

Use width w=max(1,ceil(log2 v)). Describe each of the three signed literals
per clause by w index bits and a sign bit. The L=3c(w+1) bits form d. The
remaining v program bits propose an assignment. For legal formulas all
indices refer to declared variables. For arbitrary candidate program data,
a fixed default handles an index outside the range. Unit and binary clauses
can repeat their last literal. Empty input and an empty clause map to fixed
YES and NO formulas, respectively. Dense renumbering prevents an oversized
binary variable name from increasing the construction time.

Choose the least h>=2 with q=2^h >= 2D, D=ceil(L/h). In GF(q) interpret
successive h-bit blocks of d as coefficients of a polynomial P_d of degree
<D, padding its last block with zeros. Encode it by the binary table

                   E_d(a,b) = dot(P_d(a), b).

The dot product uses the polynomial-basis coordinates over GF(2). Distinct
descriptions give distinct polynomials. Their difference is nonzero on at
least q-D+1 points, and at each such point exactly half the b's distinguish
their encodings. Thus their relative distance is at least 1/4. The
representation can be chosen uniformly in polynomial time in L by trying
monic polynomials and possible factors, since q=O(L+1).

Use address bits z,t and two h-bit words a,b. Ignore any extra high address
bits. The desired target T_d is zero if z=1. For z=0 and t=0 it displays
E_d(a,b). For z=0 and t=1 it displays one. Each program gate reads z on
both operands and only the opcode's (0,0) bit is free. Thus on z=0 all
candidate bits d',s are constant on the entire slice. A fixed circuit
encodes d' in data mode and evaluates the encoded clauses on s in test
mode. The test's final OR of its output with itself is a fixed guard.

If the formula is satisfiable, (d,s) from a satisfying assignment produces
T_d. If it is unsatisfiable, every admitted seed disagrees with T_d on at
least N/16 rows. For d'=d, the test mode fails on all N/4 of its rows.
For d' different from d, the data mode occupies N/4 rows and its codeword
disagrees on at least one quarter of them. Hamming distances here are on
the body of the tagged word. Including the common tag gives denominator N+m.

All varied payloads are well-formed. Lookup of one variable costs O(v)
binary gates via a multiplexer tree. Schoolbook field arithmetic and Horner
evaluation cost O(Dh^2) gates. The remaining operations give total size
G=O(cv+Lh+v). Choose the least m>=2+2h with 8mG<=2^m. The table length
is O(q^2+G log(G+2)), polynomial in the source length. The explicit
writer does not decide satisfiability. This proves a deterministic
many-one gap reduction to the MASKED range of the SAME total generator.

With data d in the free slots and any assignment, changing the fixed guard
bit from the OR operation to constant one makes the exact target reachable
on every instance. This change preserves the budget, every wire and the
other opcode bits. The constrained Hamming gap and the one-bit program
distance occur together. In particular erasing the mask and keeping G is
unsound even if one asks only for approximate agreement.


<a id="selection-nativerestrictions--3-equal-ordinary-minima-at-an-eight-variable-yes-and-no"></a>

#### 3. Equal ordinary minima at an eight-variable YES and NO

An independent failure applies to every cutoff depending only on v,c,
including cutoffs using statistics invariant under complementing input
coordinates of T. See check_equal_cost_pair in fixed_mask.py for the full
literal lists. Each formula has ten distinct 3-clauses using three distinct
variables per clause. Every one of the eight variables occurs. Each has
18 positive and 12 negative literal occurrences. The NO contains all signs
of the clause on the first three variables. Assignment mask 10 satisfies
the YES (variable 1 is the low bit).

Here L=120, h=6. The little-endian coefficient encodings satisfy
P_yes(X)=P_no(X+1), verified at all 64 field points using every output
coordinate. Substituting a+1 in the evaluation address complements just
one Boolean input bit, since GF(64) has characteristic two. Consequently
T_yes(i)=T_no(i xor 4) on all 524288 rows. Any signed input negation can
be absorbed into the adjacent full-basis gate truth tables, or the output
sign for a literal. Applying it twice gives equality of ordinary minima
without computing either of these large optimum sizes. This applies also
to their approximate minima at any shared Hamming radius.

The code tests a smaller contradiction over all 8192 allowed programs by
evaluating every actual gate and comparing complete native tables. The
exact minimum mismatch is 20/256 (5/64) of the rows. The full native table
duplicates the period used for this fraction. These exhaustive finite
calculations complement the all-length proofs above.


<a id="selection-nativerestrictions--4-hardness-of-a-single-fixed-seed-bit-preserving-even-output-multiplicities"></a>

#### 4. Hardness of a single fixed seed bit, preserving even output multiplicities

There is a polynomial-time involution pi on binary strings that changes at
most their first bit, for which V=U composed with pi has the following two
properties simultaneously.

  (a) At every seed length V and U have the same complete multiset of
      outputs. Thus their ordinary ranges and uniform-seed distributions
      are identical, including every individual output probability.

  (b) The language of y with a V-preimage starting in 1 is NP-complete
      under deterministic many-one reductions. For the NO targets of the
      reduction, every such output misses at least 1/16 of the table body
      (at least 1/32 of the whole word). Every YES and NO target of this
      reduction has an ordinary V-preimage starting in 0.

  (c) Counting its leading-one preimages is #P-complete under parsimonious
      reductions. On a reduction target their number is exactly the number
      of satisfying assignments to the input formula's occurring variables.

To make pi independent of any input formula, pad it to M=2^t variables
and exactly 2M clauses. Choose the least power M>=max(2,v,c-v) for the
input's v variables and c clauses. Each extra variable is forced to zero
by one repeated-literal unit clause. Fill remaining positions with
tautologies. There is room since c+M-v<=2M. Every satisfying assignment
has exactly one extension. M is polynomial in the original encoding.
Use the fixed mask at (M,2M). Reserve a distinct arity m_t by taking the
maximum of its original required arity r_t and m_(t-1)+1. Here r_t is
O(t+1), and m_t=t+max_{j<=t}(r_j-j) is also O(t+1). Extra high address
bits are ignored. A seed length therefore identifies at most one mask,
which can be generated uniformly in polynomial time in the seed length.

Every valid native budget tag has leading bit zero. At a designated
length let D(s) say that, ignoring the first seed bit, s matches every
fixed position of the public mask. If D holds, complement the first bit.
Otherwise do nothing. At all other lengths pi is the identity. Since D
ignores the flipped bit, this is a length-preserving involution. Item
(a) follows at every output word, even if U has many preimages for it.
At a designated length with f=L+M free positions and seed length n_s,
pi moves exactly 2^(f+1) seeds, a 2^(f+1-n_s) fraction. The mask uses
f<=G<=N/(8m); along these lengths the fraction is 2^(-(1-o(1))n_s).
For each length the only nonlinear combinational test needed by pi is a
single conjunction of fixed input literals, followed by the first-bit XOR.

On the leading-one half, a matching tail becomes an exact permitted native
seed. A nonmatching tail retains an invalid native budget tag and produces
the all-zero word. Thus the only extra possible output is all zero. It
misses at least N/4 body rows on the test slice of every reduction target.
The fixed-mask theorem proves (b), and evaluating V on a guessed preimage
certifies membership in NP. Programming the correct description and
changing the guard yields an ordinary seed outside D with leading zero
for every formula. These facts prove the last assertion of (b).

To prove (c), an accepted program must encode d itself, since the data
code is injective. Once d is fixed the only free bits are the assignment.
The tail predicate fixes all remaining bits, including all native padding.
Thus each satisfying assignment supplies exactly one leading-one preimage.
Counting such preimages belongs to #P by guessing each tail once. The
standard parsimonious #3SAT reduction can be seen by writing Tseitin gate
constraints for a deterministic witness verifier: the extension to the
internal gate values is unique. The empty conjunction is sent to a unit
clause with one satisfying assignment, and a formula containing an empty
clause is sent to a contradiction.

At M=2, one_seed_bit.py supplies two four-clause formulas with zero and one
satisfying assignments. In the canonical encoding P_yes(a)=P_no(a+1), as
checked on every one of the 65,536 native table rows. In addition to equal
ordinary optima, the two targets have exactly equal total preimage counts
under U and V, even though their leading-one counts differ. Indeed, on
native circuit descriptions, negating one primary input can be absorbed
into each opcode whose left or right operand is that primary. Toggle the
output polarity if it points to the same primary. This operation preserves
wiring, gate count, padding, and legality, and applying it twice restores
the identical description. Keep malformed seeds fixed; their zero output
is invariant under an address negation. This gives a bijection of the two
unrestricted native preimage sets. The bijection pi transfers equality of
those counts to V. The eight-variable pair above also controls occurrences,
variable coverage and clause distinctness.

The leading-one language uses the re-encoded V. With the original
serialization the leading-one language is exactly {0^n : n>=2}: it is
an invalid budget tag at shape lengths and all unrecognized lengths produce
zero by definition. The same uniform output distribution thus admits a
regular leading-one language in this original serialization and an
NP-complete leading-one language in the re-encoding.
The construction proves NP-hardness for constrained preimages and isolates
a single-bit obstruction to deducing ordinary hardness from that fact,
even with all generator output probabilities fixed. A SAT reduction to
ordinary MCSP still needs soundness for every circuit at the cutoff.

Lean scope. EncodedPair.lean checks the two strict eight-variable formulas,
their signed-literal packing, the finite evaluation identity and equivalence
at EVERY ordinary Circuit.SizeLe cutoff. SeedInvolution.lean checks the
abstract involution, equality of counts for every output predicate, and
transfer of exact reachability and a distance lower bound to the leading-one
slice under the blank-rejection hypothesis. The all-length masked compiler,
its 1/16 estimate, and its polynomial running time have written proofs.

Source for the upstream range characterization
https://github.com/joshlf/pnp/blob/92be5649b3cf629dcd44003e55c549f080f81c7e/PNP/AvoidAndIntuitionisticBounds.lean#L865-L879

Published comparison, Hirahara and Ilango, FOCS 2025, Theorem I.1
https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 3 · [Page 3 →](page-3.md)

<!-- navigation:end -->
