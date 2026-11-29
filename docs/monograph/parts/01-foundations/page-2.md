<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 5 · [Page 3 →](page-3.md)

# Part 1. Background: the earlier monograph and the formal circuit model

<!-- navigation:end -->

<a id="rev5--4-5-affine-masks-and-batched-factorization"></a>

##### 4.5 Affine masks and batched factorization

Use the consecutive-block labels of §4.4 on disjoint copies of twice-subdivided $`K_4`$ or on the twice-subdivided connected diamond necklace. There are constantly many translated edge types, plus a constant seam. For each type, after substituting its affine edge ID, the circuit evaluates a sum

```math
\sum_{0\le j\lt m}[(f(j)\bmod p)\lt k]\,w^j,\qquad
m,k\le N,\quad N^2\lt p\lt 2N^2 .
```

The gate model is the unrestricted full binary basis. Here $N$ counts graph vertices. All integer and binary-field operations on $`O_h(\log N)`$-bit operands cost $`\mathrm{poly}_h(\log N)`$ Boolean gates. The public degree $h$ is fixed. The coefficients of $f$, field inputs and output mask are row inputs.

Write $R=R(h)=h(h+1)/2$ and $`\beta_h=2/(1+R(h+1))`$. The last column includes the linear-denominator construction of §4.6.

| Degree | Upper bound from §§4.3–4.4 | Bound from §4.5 | Best upper bound here |
|---|---:|---:|---:|
| $1$ | $N^{1/2+o(1)}$ from the general bound | $r^{2+o(1)}$, $`r=\lceil\log_2 N\rceil`$ | $r^{2+o(1)}$ |
| $2$ | $N^{2/3+o(1)}$ | $N^{2/3+o(1)}$ | $N^{2/3+o(1)}$ |
| $3$ | $N^{6/7+o(1)}$ | $N^{5/6+o(1)}$ | $N^{9/11+o(1)}$ |
| $4$ | $N^{10/11+o(1)}$ | $N^{9/10+o(1)}$ | $N^{7/8+o(1)}$ |
| Fixed $h\ge2$ | $N^{R/(R+1)+o(1)}$ generically | $N^{1-1/R+o(1)}$ | $`N^{1-\max\{1/R,\beta_h\}+o(1)}`$ |

**Affine case.** Write $f(j)=aj+c$. A continued-fraction convergent for $a/p$ gives integers $1\le d\le N$ and $A=da-up$ with $|A|\le p/N$. Take the last convergent with denominator at most $N$, or $d=1,A=0$ if $a=0$. Put $C=dc\bmod p$. The accepted indices are exactly those for which, for some integer $\ell$,

```math
0\le Aj+C+\ell p\lt dk,\qquad Aj+C+\ell p\equiv0\pmod d .
```

Indeed division by $d$ recovers the unique acceptable residue in $`[0,k)`$, since $`0\lt d\lt p`$. Both $`|A|m`$ and $`dk`$ are at most $`p`$. Only constantly many lifts can meet the range. Each lift gives one integer interval and one linear congruence. A gcd and extended Euclid return either no solution or one residue class, including the cases $`A=0`$ and $`d=1`$. Each surviving intersection is an arithmetic progression. Binary powering computes its weighted sum without division, also at $`w=0,1`$.

**Gate count at degree one.** For $`r=\lceil\log_2 N\rceil`$, all integer operands have $O(r)$ bits. Euclid computes the convergent and the linear-congruence solution in $O(r)$ quotient steps. Fast integer multiplication and division take $r^{1+o(1)}$ bit operations per step. To multiply field elements in the chosen polynomial basis, pack binary coefficients in integer slots of $O(\log r)$ bits, multiply, and take each convolution coefficient modulo two. Reduction by the fixed degree-$`r`$ irreducible polynomial uses a precomputed reciprocal of its reversed polynomial and a constant number of polynomial products. The resulting field product also costs $r^{1+o(1)}$. Simulation by Boolean circuits adds at most logarithmic overhead. [Harvey and van der Hoeven](https://annals.math.princeton.edu/2021/193-2/p04) · [Brent and Zimmermann, *Modern Computer Arithmetic*](https://members.loria.fr/PZimmermann/mca/pub226.html) · [Pippenger and Fischer](https://scholarship.claremont.edu/hmc_fac_pub/597/)

A progression with first index $`j_0`$, stride $s$ and length $u$ contributes $`w^{j_0}\sum_{i\lt u}(w^s)^i`$. Computing the two powers and the geometric sum takes $O(r)$ field operations by binary powering with the power-sum update from §4.3. This includes $u=0$ and $w=0,1$. There are constantly many edge types, lifts and seam terms. The full degree-one table therefore costs at most **$`r^{2+o(1)}`$ gates**, including the invalid-seed test and output dot product. Completion note, §8

**Every fixed degree $h\ge2$.** Increase the block length in the lattice construction of §4.4 to $B=\lfloor N^{1/R}\rfloor$. On each block the translated coefficient vector is $`(a_0,\ldots,a_h)`$. Use the lattice $`A_i\equiv da_i\bmod p`$ for $1\le i\le h$ and set $`C=da_0\bmod p`$ after choosing $d$. Scale the lattice by dividing the $d$ axis by $B^R$ and the $`i`$-th coefficient axis by $p/B^i$. Its scaled determinant is one. Fixed-dimensional LLL gives, after choosing a sign, $`0\lt d=O_h(B^R)=O_h(N)`$ and $`|A_i|=O_h(p/B^i)`$. For large $N$, $d=0$ would force all $`A_i`$, then the entire vector, to be zero, since $p/B^i=o(p)$ for $i\ge1$. In particular $d\lt p$. Each block has $`O_h(1)`$ lifts because $`dk=O_h(p)`$ and each term in the translated lift polynomial has magnitude $`O_h(p)`$. The finite-difference intervals, prime-power root classes, Chinese remainder calculation and geometric sums in §§4.3–4.4 now cost $N^{o(1)}$ per block once $d$ is factored. All these bounds concern worst-case seeds.

It suffices to factor $`M=O_h(N/B+1)`$ integers bounded by $`D=O_h(N)`$. Add all primes up to $\sqrt D$ to the list, then compute a pairwise-coprime base and the factorization of every list entry over that base. A supplied prime must itself be a base element. A remaining base factor that divides an input has no prime factor at most $\sqrt D$, so it too must be prime. Thus this obtains complete factorizations, including multiplicities. Deduplicating denominators and restoring their order by sorting costs only logarithmic overhead.

By Bernstein’s deterministic algorithm the bit cost is $((M+\sqrt D)\log D)^{1+o(1)}$. The primes can be fixed in the circuit, and oblivious simulation of the batched algorithm adds at most a logarithmic factor. Since $`M=O_h(N^{1-1/R})`$ and $R\ge3$, the prime list fits the same bound. Summing over all blocks and the constant number of edge types proves the §4.5 column of the table. The improvement comes from factoring the queried denominators together. Building a lookup record for every integer through $D$ would cost too much. [Bernstein, *Factoring into coprimes in essentially linear time*, §§8, 18, 21](https://cr.yp.to/lineartime/dcba-20040404.pdf) · [Pippenger and Fischer, oblivious simulation](https://scholarship.claremont.edu/hmc_fac_pub/597/) · Project’s modular root and interval proofs, §§2–3

**Lower bound on these actual tables.** For a nonempty simple graph and $1\le k\le N$, the unmasked edge polynomial is nonzero as a polynomial and has individual degrees $\lt 2^r$, the binary-field order. It represents a nonzero field-valued function. Fix field inputs and an output mask making its dot product one, and fix the nonconstant seed coefficients to zero. The restriction on the raw constant seed word is exactly $`[c\lt k]`$, since every invalid $c\ge p$ also returns zero. Each bit position $i$ with $2^i\ge k$ is essential by comparison at $c=0,2^i$. A circuit therefore needs at least $`\lceil\log_2 p\rceil-\lceil\log_2 k\rceil-1=\Omega(\log N)`$ gates. The affine family therefore lies between $\Omega(r)$ and $r^{2+o(1)}$ gates. Sharp higher-degree lower bounds remain open.

<a id="rev5--linear-denominator"></a>


<a id="rev5--4-6-linear-denominators-for-degree-three-and-higher"></a>

##### 4.6 Linear denominators for degree three and higher

On both consecutive-block families of §4.5, the complete table of fixed degree $h\ge3$ has an unrestricted circuit of size $`N^{1-\beta_h+o(1)}`$, where $`\beta_h=2/(1+R(h+1))`$. Since $`2R(h)\gt 1+R(h+1)`$ for $h\ge3$, this improves the preceding exponent at each such degree. A denominator $D(x)=ax+b$ allows the row circuit to process longer blocks while recovering every retained index or summing an entire progression of them. Fixed perturbations and cutoff results, §6

**Proof.** If $k=0$ the sum is empty. Otherwise split each translated run from §4.5 into blocks of length at most $`B=\lfloor N^{\beta_h}\rfloor`$. On a block with first index $`j_0`$, replace $f$ by $`f(j_0+x)`$ and use the local coordinate $0\le x\lt B$, truncated on the last block.

Seek $D(X)=aX+b$ and $P(X)$ of degree at most $h+1$ satisfying $P\equiv Df\pmod p$ coefficientwise. Use integer coordinates $`(b,a,P_1,\ldots,P_{h+1})`$, leaving $`P_0`$ until the end. The $h+1$ congruences for the nonconstant coefficients give a lattice of index $p^{h+1}$, since the $`P_i`$ can supply arbitrary residues independently. Scale the coordinates by dividing them respectively by $N$, $N/B$, and $p/B^i$ for $1\le i\le h+1$. The scaled determinant is

```math
\frac{B^{1+R(h+1)}}{N^2}\le1.
```

In fixed dimension, LLL gives a nonzero vector of bounded scaled length in polynomial time in $\log N$, after clearing the rational scaling denominators. Its coefficients satisfy $`|b|=O_h(N)`$, $`|a|=O_h(N/B)`$ and $`|P_i|=O_h(p/B^i)`$. If $a=b=0$, each $`P_i`$ would be a multiple of $p$ of magnitude $o(p)$, forcing the whole vector to vanish for sufficiently large $N$. Thus $D$ is a nonzero polynomial. Set $`P_0`$ to the least residue of $b f(0)$ modulo $p$. Finitely many small $N$ can use direct evaluation. [Lenstra, Lenstra and Lovász, lattice basis reduction](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Lovasz/LovaszLenstraLenstrafactor.pdf)

On the block $`|P(x)|=O_h(p)`$ and $`|D(x)|=O_h(N)\lt p`$ for large $N$. Test the at most one integer root of $D$ directly in the original predicate and exclude it from subsequent sums. At any other index, retention is equivalent to the existence of an integer $\ell$ such that

```math
Q(x)/D(x)\text{ is an integer in }[0,k),\qquad Q=P+\ell p.
```

In fact the quotient must equal the least residue of $f(x)$ because $D(x)$ is invertible modulo $p$. Conversely that residue yields exactly one lift for a retained index. Since $`k|D(x)|+|P(x)|=O_h(p)`$, only constantly many values of $\ell$ require testing. Each lift can be summed as follows.

- If $Q$ is identically zero, sum the whole block except for the possible root of $D$. For nonzero $Q$ and constant $D\ne0$, use $H=Q$ and $d=D$ in the constant-denominator calculation below.
- Suppose $a\ne0$ and $Q$ is nonzero of degree $s$. Form the integer $K=a^s Q(-b/a)$. For every integer $x$, the difference-of-powers identity gives $ax+b\mid a^s Q(x)-K$. If $Q(x)/D(x)$ is integral and $K\ne0$, then $ax+b\mid K$. Enumerate every signed divisor $v$ of $|K|$. For each, $x=(v-b)/a$ is the only candidate. Test that $x$ is an integer in the actual block and that $Q(x)/D(x)$ is an integer in $`[0,k)`$. The map $`x\mapsto ax+b`$ is injective, so these terms are counted once.
- If $K=0$, then $D$ divides $Q$ over $`\mathbb Q[X]`$. Polynomial division and clearing coefficient denominators give $Q/D=H/d$ with $`H\in\mathbb Z[X]`$ and constant integer $`d\gt 0`$. Normalize the sign in the constant-$`D`$ case the same way. Retention on this lift is $H(x)\equiv0\pmod d$ and $0\le H(x)\lt kd$. The polynomial inequality breaks into constantly many integer intervals by fixed-degree root isolation or finite differences and binary search. For the congruence, the prime-power root procedure in §4.4 gives at most $\max(1,\deg H)$ terminal classes per prime power after stripping common coefficient factors. At a residue root of multiplicity $u$ the normalized child has reduced degree at most $u$, and the multiplicities at any node sum to at most its degree. A branch on which all remaining precision vanishes yields its entire class. Recombine classes by the Chinese remainder theorem, using the whole interval for $d=1$. Constant $H$ is decided directly. The number of resulting classes and the work after factorization are $N^{o(1)}$, as $`d=N^{O_h(1)}`$ and the degree is fixed. Intersect each class with the intervals, excluding the possible root of the original $D$.

All integers to be factored, including nonzero $|K|$ and constant denominators, are at most $`N^{O_h(1)}`$. The divisor bound gives $N^{o(1)}$ divisors. Complete factorization at these operand lengths also has exact nonuniform circuits of size $N^{o(1)}$. Indeed, Lenstra and Pomerance give an unconditional probabilistic algorithm with expected time $`\exp(O(\sqrt{\log n\,\log\log n}))`$ on integer $n$. Truncating at twice a common upper bound gives success probability at least $1/2$. With $`O_h(\log N)`$ independent tapes, a union bound gives one list that succeeds simultaneously on every integer in the required range. Hardwire this list and use the first completed factorization. Time-to-circuit simulation incurs at most a logarithmic overhead. This proves existence of a circuit evaluating **every** row exactly. Finding the tapes deterministically within the stated gate count is a separate construction problem. [Lenstra and Pomerance, *A rigorous time bound for factoring integers*](https://math.dartmouth.edu/~carlp/PDF/paper85.pdf) · [Pippenger and Fischer, oblivious simulation](https://scholarship.claremont.edu/hmc_fac_pub/597/)

For an individual index compute $`w^{j_0+x}`$ by binary powering. For a progression with first global index $e$, stride $v$ and length $u$, use $`w^e\sum_{i\lt u}(w^v)^i`$. Binary doubling computes the power and sum together, including $w=0,1$ with $w^0=1$. These operations, the outer edge factors, the output inner product and the invalid-seed check have polylogarithmic overhead per term or per edge type. The number of blocks is $`O_h(N/B+1)`$ and each costs $N^{o(1)}$, proving the bound.

<a id="rev5--square-root"></a>


<a id="rev5--5-square-root-budgets-and-label-sensitivity"></a>

#### 5. Square-root budgets and label sensitivity

Let $G$ be a connected simple cubic graph on $n$ vertices and $H$ the graph obtained by replacing every edge of $G$ by a path of three edges. Write $\alpha$ for independence number and $\tau$ for cover number. Subdivision adds one to the optimum cover and two vertices per original edge. Consequently $N=|V(H)|=4n$ and $\tau(H)-N/2=\tau(G)-n/2=n/2-\alpha(G)$. The square-root problem asks whether this excess is at most $\lfloor\sqrt N\rfloor$. Its single prescribed budget still supports an NP-complete decision problem. Consequently an unrestricted polynomial-time writer and cutoff for this source would establish deterministic many-one NP-hardness of ordinary MCSP. Conversely, such NP-hardness would supply a reduction for this source by composition. For the polynomial–Hadamard writer, correctness on an input requires comparing the minimum size of its labelled table with the cutoff produced for that same input. Project proof, §4


<a id="rev5--one-table-and-two-different-cutoff-questions"></a>

##### One table and two different cutoff questions

The writer stores each vertex's neighbors in increasing label order in three coefficient slots, coding a neighbor $v$ as $v+1$ and an empty slot as zero. The coefficients define $`P_H`$ of degree at most $3N-1$ in a binary field of order $6N\le Q\lt 12N$. The Boolean table at $(x,z)$ gives the coordinate inner product $`\langle z,P_H(x)\rangle`$. Choosing $z$ successively from the coordinate basis recovers each field value. Interpolation then recovers the labelled graph. The writer is independent of the cover budget. Encoder specification, §3

For **all budgets**, the project proves that a correct polynomial-time cutoff on all supplied labellings exists exactly when $P=NP$. Two graphs encode lists of satisfiability bits in their cover numbers. With the specified numbering, switching a consecutive run of prism and $`K_{3,3}`$ gadgets changes the polynomial by a fixed bounded-degree factor times a geometric sum. Repeated doubling evaluates that correction using polylogarithmically many gates. Each graph's circuit minimum stays fixed as its trial budget changes. Comparing the resulting integer cutoffs either rules out a list value or forces the two minima farther apart than the correction allows. This gives an excluded satisfiability-answer vector in the range of Ogihara's membership-comparability theorem. That argument uses several cutoffs for each fixed table. At the single square-root budget, arbitrary graph-dependent cutoffs remain open. All-budget result · [Ogihara](https://doi.org/10.1137/S0097539793258131)

There is a positive comparison for $k=N/2+t$ throughout $`0\le t\le L_0=O(\log N)`$. The fractional cover optimum on the subdivision is $N/2$. The half-vector is feasible, and assigning dual edge weights $1/3,2/3,1/3$ along each subdivided path saturates every vertex. An above-LP Vertex Cover algorithm with singly exponential dependence on $t$ therefore computes $`d=\min\{\tau(H)-N/2,L_0+1\}`$ in polynomial time. Output parity on $d+1$ inputs, with dummy inputs if a fixed arity is desired. Its exact minimum is $d$, by the essential-input bound and an XOR tree. The cutoff $t$ works at every budget in this logarithmic interval. The construction exploits an already decidable source range. Totalization note · [Lokshtanov et al., Vertex Cover above LP](https://arxiv.org/abs/1203.0833)


<a id="rev5--two-blocks-set-the-square-root-budget-exactly"></a>

##### Two blocks set the square-root budget exactly

Replace an edge $uv$ by a two-port block, attaching the ports to $u,v$. If a boundary vertex is in an independent set, its adjacent port is forbidden. In the table, the four entries refer to forbidding neither port, just the left, just the right, or both.

| Block | Added vertices | Maximum internal independent sizes | Increase in excess |
|---|---:|---|---:|
| $`K_{3,3}`$ with the edge between its ports deleted | 6 | $3,3,3,2$ | 0 |
| $u-x-y-v$, with one cap attached to each of $x,y$ | 12 | $5,5,5,4$ | 1 |

A cap is $`K_4`$ with an edge subdivided once, joined to the path by a bridge at its subdivision vertex. Its independence number is two, attainable by taking the former endpoints while avoiding the bridge vertex. Thus the two caps always supply four. The adjacent internal vertices $x,y$ supply one unless both are forbidden. In the first block either intact bipartition side supplies three when at most one port is forbidden, and removing both ports leaves $`K_{2,2}`$. A signature $(j,j,j,j-1)$ increases the whole graph's independence number by exactly $j$. If both old endpoints are used, dropping one repairs the old edge and compensates for the one-unit loss inside the block. These replacements preserve simplicity, connectedness, and cubic degrees. Block proofs

Start with trial core budget $n/2+t$, handling budgets outside the nontrivial range directly. Insert $b$ positive-excess blocks in one run and $a$ neutral blocks in a second run along the same edge. Put $q=b+t$ and choose

```math
a=\left\lceil\frac{q^2-4(n+12b)}{24}\right\rceil.
```

For $b$ sufficiently large, $a\ge0$ and $`2q+1\gt 24`$. The final subdivided order $N=4(n+12b+6a)$ satisfies $q^2\le N\lt (q+1)^2$. Its excess is the original excess plus $b$, so the output meets its square-root budget exactly when the input meets its original budget. Choosing $b$ as a fixed polynomial preserves polynomial time. Independent Set is NP-complete even on connected cubic Hamiltonian planar graphs, and a cover of the output is a polynomially verifiable certificate. [Fleischner, Sabidussi and Sarvanov](https://doi.org/10.1016/j.disc.2010.05.028) · Padding construction


<a id="rev5--one-cheap-labelling-and-a-large-orbit-of-expensive-ones"></a>

##### One cheap labelling and a large orbit of expensive ones

Give each block a consecutive range, including the subdivision vertices of its internal edges and outgoing connector. The two runs then have repeated groups of widths 48 and 24. In an interior group $j$ of width $w$, a fixed slot is zero or codes an integer $wj+c$, with exponent of the form $3wj+c'$. Each binary coefficient bit is periodic in $j$ and selects $O(w+1)$ intervals per period. Their weighted powers sum by geometric doubling, including a truncated last period, without division at exceptional field values. Only $O(n)$ slots in the original core and seams require direct powering. The designated table therefore has a constructible circuit of size $`B=O(n\log^3 N+\mathrm{polylog}\,N)`$. For each fixed $`\varepsilon\gt 0`$, a sufficiently large fixed power in the choice of $b$ gives $B\lt N^\varepsilon$. Designated-labelling gate bound

At the same order, a connected host of maximum degree three has at least $N!/(N6^N)$ distinct labelled graphs, since a root image and an ordering of each vertex's neighbor images specify an automorphism. Every orbit member has equally many preimages among the $N!$ labellings. The writer is injective on these graphs. The v43 circuit count puts the fraction with minimum at most $N/8$ at $2^{-\Omega(N\log N)}$. A sharper count traverses an output cone in depth-first order. With $g$ binary gates its ordered tree has $g+1$ leaves, each naming a primary input, constant, or previously encountered gate. Shapes and operations cost at most $6g+O(1)$ bits. Thus for $q'=O(\log N)$ inputs the count through size $g$ has logarithm at most $`(g+1)\log_2(q'+g+2)+6g+O(\log(g+2))`$. Taking $`g=\lfloor N-12N/\log_2 N\rfloor`$ leaves a deficit of at least $N$ bits against the orbit count for large $N$. Even at this larger cutoff the easy fraction is at most $2^{-N}$. Original orbit count

On NO inputs the optimum is at most $B$, so correctness forces the designated cutoff strictly below $B$. On YES inputs an invariant cutoff must cover the expensive labellings. Comparing these values on the designated labelling would decide cubic Vertex Cover in polynomial time. If $P=NP$, deciding the source directly and choosing a universal synthesis bound on YES and zero on NO gives an invariant cutoff. On these graphs $`P_H`$ is nonconstant, so its Boolean table depends on both the field-point and the mask inputs and needs at least one gate. For a correct label-dependent polynomial-time rule, assuming $P\ne NP$, infinitely many padded YES inputs must themselves have designated cutoff below $B$, since otherwise the same test works after finitely many exceptions. On those graphs the cutoff varies by $\Omega(N)$ across labellings. For the original writer, choosing $\varepsilon=1/2$ and using the sharper orbit count above gives variation at least $N-O(N/\log N)$ on infinitely many YES graphs. Fixed-degree seeded edge writers inherit the linear oscillation wherever their regular-run compiler is $o(N)$ and the all-edge seed recovers the graph. The bound $B\lt N^\varepsilon$ for every fixed $\varepsilon$ uses the original univariate writer. Sharper counting estimate · Sensitivity theorem

The depth-first count also excludes any fixed bound $L$ on the cutoff change under exchanging consecutive integer labels, assuming $P\ne NP$. Set $b=\Theta(n^K)$ with fixed integer $`K\gt L+4`$. Among $T=\Theta(n^{2K})$ neutral blocks choose $d=n^2$ and exchange one designated adjacent label pair in each. Choose the local numbering so an untouched neighbor distinguishes the two vertices. Different choices give $\binom Td$ tables, with logarithm at least $`(2K-2)d\log_2 n-O(d)`$. The circuit count at $g=\lceil(L+2)d\rceil$ has logarithm only $`(2(L+2)+o(1))d\log_2 n`$. Some labelling within $d$ swaps therefore needs more than $g$ gates. On YES the designated cutoff would exceed $2d$ by the assumed per-swap bound. On NO it is below $B=o(d)$. This contradicts source hardness even for this local smoothness condition. Adjacent-label and orbit-count companion

<a id="rev5--cutoff-swap"></a>


<a id="rev5--how-much-one-adjacent-swap-must-change-the-cutoff-under-eth"></a>

##### How much one adjacent swap must change the cutoff under ETH

Assume the Exponential Time Hypothesis (ETH) and use the original polynomial–Hadamard writer with the fixed square-root cover budget. If a polynomial-time cutoff is correct on every labelled instance, then on infinitely many YES graphs a single exchange of consecutive integer labels changes its value by $\Omega(\log N/\log\log N)$. The preceding orbit argument excludes every fixed uniform bound on these changes under $\mathrm P\ne\mathrm{NP}$.

**Proof.** Use the neutral and positive-excess blocks above to pad an arbitrary connected cubic Vertex Cover input of order $n$. Choose the positive run length $b=\lceil 2^{\sqrt n}\rceil$. The padding identity still makes the fixed-budget answer equal to the source answer. The final order $N=\Theta(b^2)$ has $T=\Theta(N)$ neutral blocks. The designated labelling has a circuit of size $\mathrm{poly}(n,\log N)=n^{O(1)}$, by the repeated-run compiler above. Choose a fixed integer $d$ large enough that this size is $o(u)$, where $u=n^d$.

Choose $u$ of the $T$ distinguishable neutral blocks and make the designated adjacent-label swap in each. The polynomial writer distinguishes the resulting $\binom{T}{u}$ graphs. The logarithm of their count is at least $`u(\log_2 N-O(\log\log N))`$. On $O(\log N)$ address bits the logarithm of the number of circuits through $s$ gates is $O((s+1)\log(s+\log N+2))$. At $`s=\lfloor c\,u\log N/\log\log N\rfloor`$ the latter count is smaller for sufficiently small fixed $`c\gt 0`$, since $u$ is polynomial in $\log N$. Some labelling within $u$ swaps has minimum size greater than $s$.

On NO, the designated cutoff is below $u$. If on all sufficiently large YES inputs it were at least $u$, constructing the padded graph and evaluating the cutoff would decide connected cubic Vertex Cover in $2^{O(\sqrt n)}$ time. Cubic Vertex Cover has no $`2^{o(n)}`$-time algorithm under ETH. A connected-input algorithm also handles disconnected cubic graphs by finding each component’s optimum by binary search. Thus infinitely many YES inputs have designated cutoff below $u$. On the expensive labelling correctness demands a cutoff above $s$. Along the path some individual swap changes the cutoff by at least $(s-u)/u=\Omega(\log N/\log\log N)$. The padding is intentionally subexponential in this ETH consequence. An arbitrary label-dependent cutoff remains open. [ETH lower bound for cubic Vertex Cover, §5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol043-ipec2015/LIPIcs.IPEC.2015.365/LIPIcs.IPEC.2015.365.pdf)


<a id="rev5--order-only-rules-and-a-change-of-promise"></a>

##### Order-only rules and a change of promise

Even unlimited computation cannot produce an order-only cutoff for the original writer. At $N=16t$, double subdivision of the bipartite cubic ladder $`C_{2t}\square K_2`$ gives a YES graph with an expensive labelling. The diamond necklace, whose $t$ blocks are copies of $`K_4`$ with the port edge deleted, has core independence number $t+\lfloor t/2\rfloor$. Its excess is $\lceil t/2\rceil$, larger than $\lfloor\sqrt{16t}\rfloor$ for sufficiently large $t$. Its regular designated labelling admits a polylogarithmic circuit. The same cutoff cannot accept the expensive YES and reject the cheap NO. Same-order families, §§3–4

Finally, let $\gamma$ be the minimum number of monochromatic edges in a cut of the cubic core, and put $e=n/2-\alpha(G)$. Cutting a maximum independent set from its complement gives $\gamma\le3e$. Conversely, delete one endpoint per monochromatic edge and take the larger remaining side to obtain $2e\le\gamma$. The Min UnCut semidefinite relaxation has optimum $`D\le\gamma\le A\sqrt{\log n}\,D`$ for an absolute constant $A$. At $t=\lfloor\sqrt N\rfloor$, YES gives $D\le3t$, whereas $`e\gt B_0 t\sqrt{\log n}`$ gives $`D\gt 3t+1`$ for a sufficiently large fixed $`B_0`$ and large $n$. A fixed-precision SDP value separates the promises deterministically. In particular, adding a linear NO-excess gap makes this square-root-budget source polynomial-time decidable. [Agarwal, Charikar, Makarychev and Makarychev](https://konstantin.makarychev.net/pdf/minuncut.pdf)

<a id="rev5--fixed-perturbation"></a>


<a id="rev5--two-sat-instances-whose-tables-differ-by-a-fixed-function"></a>

##### Two SAT instances whose tables differ by a fixed function

For any two formulas $`\phi_1,\phi_2`$, a deterministic polynomial-time construction gives two labelled graphs of the same order $N$. Each meets the budget $N/2+\lfloor\sqrt N\rfloor$ exactly when its own formula is satisfiable. Their polynomial–Hadamard tables satisfy

```math
T_2=T_1\oplus\Delta_N,\qquad |C(T_2)-C(T_1)|\le D_N .
```

The correction $`\Delta_N`$ depends only on $N$. The explicit gate allowance $`D_N`$ includes the final XOR. Schoolbook field arithmetic gives $`D_N=O((\log N)^2)`$. The specified polynomial basis also permits a $(\log N)^{1+o(1)}$ upper bound. Fixed-perturbation companion, §§1–2

**Constructing the pair.** Convert $`(t\land\phi_1)\lor(\neg t\land\phi_2)`$ to clauses of width at most three by imposing the equivalence at each gate and requiring the circuit output to be one. Add $(\neg z\lor t)$ and $(z\lor\neg t)$ using a fresh variable $z$. Append the unit $z$ in the first version and $\neg z$ in the second. Form the graph on literal occurrences, joining occurrences in the same clause and occurrences of complementary literals. Its independence number reaches the common clause count $m\ge2$ exactly when the formula is satisfiable. Join the graph to an independent set of $m-1$ vertices by all possible cross edges. The resulting connected graph has independence number $`m-1+\mathbf1_{\rm SAT}`$. Changing the unit moves a single edge from one of the two common $z$ occurrences to the other.

For each vertex $h$, let $`d_h`$ be the larger of its two degrees. Replace it by a path on $`2d_h-1`$ vertices, with attachment points in odd positions. Give all common edges the same attachment points. The moved edge uses the same point at its unit end and one reserved point at either alternative end. Only the set of all odd positions attains $`d_h`$ on a path. Paths attaining this size represent an independent set of the old graph. On every other path the even positions attain $`d_h-1`$ while avoiding every attachment. Thus the paths add exactly $`\sum_h(d_h-1)`$ to both optima.

Fill the remaining degrees to three with the five-vertex caps used above. Each contributes two to the independence number regardless of its attachment. Put one last cap at whichever reserved point lacks the optional edge. The two simple connected cubic cores have the same order $n$, independence numbers $`A+\mathbf1_{\rm SAT}`$ for one computable $A$, and edge sets differing by a switch of two edges. Take the trial excess $`t_0=n/2-A-1`$. It is at least $-1$, since an independent set in a cubic graph has at most $n/2$ vertices. If necessary insert a common positive-excess block to raise $`t_0`$ to zero. Apply the preceding square-root padding on a common edge away from the switch, using identical block counts on the two sides. Double subdivision yields the stated equivalence at one common budget. Common fixed tautologies can supply additional padding sites.

**Four coefficients account for the difference.** Match each new subdivision vertex on a switched path by the old endpoint it still touches. Only the two middle edges change. Number their four vertices $0,1,2,3$ so the old pairs are $(0,2),(1,3)$ and the new ones $(0,3),(1,2)$. Every other label is at least four and can be assigned in any synchronized order. The changed neighbor is first in each of the four sorted lists. Writing $`[j]`$ for the field element with binary coordinates given by $j$, this gives

```math
\Delta_N(X,Z)=\big\langle Z,([3]+[4])(1+X^3)+([1]+[2])(X^6+X^9)\big\rangle .
```

Its field polynomial has degree nine. At all but at most nine field points, exactly half the mask rows change. Its image contains at least $Q/9$ values and spans at least $r-3$ binary dimensions for $`r=\log_2 Q`$. At least that many mask coordinates are essential, so the correction itself requires $\Omega(r)$ gates. Composing either table with this correction costs a constant number of field operations and one inner product. Polynomial multiplication and fixed-modulus reduction cost $O(r^2)$ gates by schoolbook arithmetic. Fast multiplication and the precomputed reciprocal of the reversed modulus give the sharper estimate in polynomial coordinates. In the finite replay, the cubic cores had 384 vertices and independence numbers 162 and 161. With 50 positive and 103 neutral blocks, the subdivided graphs had $N=6{,}408$, excesses 80 and 81, and budget excess 80. Of the 19,224 coefficients, only powers $0,3,6,9$ changed, by binary XOR values $7,7,3,3$. Derivation, arithmetic references and finite check

**Cutoff margins for the original writer.** The cutoffs $`s_Y,s_U`$ on a satisfiable and an unsatisfiable member of a mixed pair may differ and may use every label. If $`C_Y\le s_Y`$ and $`C_U\gt s_U+D_N`$, then $`s_U\lt C_U-D_N\le C_Y\le s_Y`$. Compare the two one-variable restrictions of a SAT instance in this way at each step, retain the larger cutoff and verify the completed assignment. A polynomial-time cutoff guaranteeing this additive margin would therefore give $\mathrm P=\mathrm{NP}$.

A fixed multiplicative NO margin $`C_U\gt (1+\gamma)s_U`$, with $`\gamma\gt 0`$, gives two consequences. Deterministically, when the smaller cutoff is at most $`D_N/\gamma`$, enumerate all circuits up to that cutoff on its table. Retain that side if it fits and the other otherwise. When both cutoffs exceed $`D_N/\gamma`$, a wrong ranking on a mixed pair would require $`C_U-s_U\le D_N\lt \gamma s_U`$. The comparisons give a SAT algorithm taking $2^{O((\log N)^2\log\log N)}$ time per step for the schoolbook bound. For the randomized algorithm, permute labels $4,\ldots,N-1$ together in the pair. Each marginal orbit contains at least $(N-4)!/(N6^N)$ equiprobable labelled graphs. Counting gate lists and using injectivity as above gives both minima greater than $N/8$ except with probability $2^{-\Omega(N\log N)}$. A wrong ranking would force $`C_U\le (1+1/\gamma)D_N`$, which is below $N/8$ for large $N$. Amplifying comparisons along the self-reduction and checking the final assignment gives $\mathrm{NP}=\mathrm{RP}$.

Under deterministic ETH, even a NO guarantee $`C_U\gt (1+N^{-1/2+\eta})s_U`$ is impossible for fixed $0\lt \eta\lt 1/2$. For sparse 3-SAT on $v$ variables, keep the pair construction linear before square-root padding. Split each high-occurrence variable into occurrence copies equated by implications around a directed cycle, leaving the fresh $z$ untouched. Connect the occurrence graph to a single universal vertex. This preserves the threshold $m\ge2$ and gives $O(v)$ edges. The path and cap construction adds a common computable shift to the independence threshold and yields cubic order $n=O(v)$. Its trial excess $`t_0`$ has magnitude $O(v)$. In the square-root formula use $`b=100(n+|t_0|+1)`$ positive blocks, so the final order is $N=O(v^2)$. The same four-coefficient correction applies. Deterministic enumeration at $`D_N N^{1/2-\eta}`$ gates costs $2^{O(v^{1-2\eta}(\log v)^3)}$, yielding a $2^{o(v)}$ sparse SAT algorithm. Fixed-perturbation companion, §2 · [Impagliazzo, Paturi and Zane](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf)

<a id="rev5--controlled-writer"></a>


<a id="rev5--the-exact-cutoff-after-adding-one-control-bit"></a>

##### The exact cutoff after adding one control bit

Define the modified total table by $`U_H(b,X,Z)=T_H(X,Z)\oplus(b\land\Delta_N(X,Z))`$. On the constructed pair, $`U_{H_2}(b,X,Z)=U_{H_1}(1-b,X,Z)`$. Complementing the control input is free in the full binary basis since each consuming gate absorbs that polarity. The two modified tables have exactly equal minima. On a mixed pair that common integer lies strictly above the NO cutoff and at or below the YES cutoff. Ranking gives a deterministic SAT algorithm. Conversely, if $\mathrm P=\mathrm{NP}$, decide the graph instance and use a universal synthesis upper bound on YES and zero on NO. The original slice at $b=0$ needs at least one gate because its nonconstant graph polynomial and the coordinate masks give essential inputs of both kinds. Thus an exact polynomial-time cutoff for the **controlled writer** on every supplied labelling exists if and only if $\mathrm P=\mathrm{NP}$. Controlled-writer proof

Complementing original inputs cannot produce the equality used for the control bit. Let $D(X)$ be the field polynomial in $`\Delta_N`$. If $`T_2(X,Z)=T_1(X+c,Z+d)\oplus e`$, comparing coefficients of $Z$ gives $`D(X)=P_1(X+c)+P_1(X)`$. The latter is invariant under translation by $c$. For $c\ne0$, the polynomial $D(X+c)+D(X)$ has degree eight and leading coefficient $`([1]+[2])c\ne0`$, so it cannot vanish at all $`Q\gt 9`$ points. For $c=0$, the claimed identity would give $D=0$. Other transformations that preserve minimum size remain possible.

For the original writer, an exact cutoff promises only $`C_Y\le s_Y`$ and $`s_U\lt C_U`$. When ranking the two cutoffs selects the unsatisfiable side, the four integers satisfy

```math
C_Y\le s_Y\le s_U\lt C_U\le C_Y+D_N .
```

If an exact cutoff exists and $\mathrm P\ne\mathrm{NP}$, this must occur on infinitely many mixed pairs under any fixed polynomial-time synchronized numbering convention. Otherwise the deterministic comparison above decides SAT after finitely many exceptions. If $\mathrm{NP}\ne\mathrm{RP}$, for each fixed $0\lt \eta\lt 1/2$ there are infinitely many mixed pairs where the chain holds, with both minima above $N/8$, on a fraction at least $1/2-\eta-o(1)$ of synchronized random labellings. Otherwise majority vote would select a satisfiable child with sufficient advantage at every step. Computing the signed difference $`C(T_1\oplus\Delta_N)-C(T_1)`$ would suffice to rank the two cutoff slacks exactly, given such a cutoff. The absolute difference bound leaves that signed integer undetermined. Existence of the exact cutoff for this original writer remains open.

<a id="rev5--hard-no"></a>


<a id="rev5--6-which-no-outputs-must-exist-for-any-successful-reduction"></a>

#### 6. Which NO outputs must exist for any successful reduction?

Assume $P\ne NP$ and fix a deterministic polynomial-time many-one reduction from SAT to ordinary MCSP. Let $n$ be the encoded length of a root SAT formula, $p$ the number of essential inputs of an output table, and $s$ its original gate cutoff. For every fixed $`A,b\gt 0`$, infinitely many lengths $n$ admit an **unsatisfiable** root with more than $n^b$ pairwise inequivalent NO outputs at one depth of its restriction tree. They share one essential arity $`p\ge\delta\log_2 n`$ and one cutoff satisfying

```math
C(T)\gt s\gt p-1+A\frac{\log_2 n}{\log_2\log_2 n}.
```

The constant $`\delta\gt 0`$ can depend on the reduction. Equivalence allows removing dummy inputs, permuting and complementing inputs, and complementing the output. The excess in this statement is $s-(p-1)$. With this assumption the guaranteed order of the cutoff itself is $\Omega(\log n)$. The quantifiers allow the root, depth and cutoff to vary with the length and the chosen constants. v43, §5

**Why small excess is decidable.** A circuit with $g$ live binary gates has at most $g+1$ essential inputs. Suppose $p\ge2$. Expand the output by depth-first traversal, visiting a gate’s ordered operands on first encounter. A subsequent encounter with a completed gate ends in a reference. The resulting ordered binary tree has $g$ internal vertices and $g+1$ leaf occurrences. Name primary inputs in order of first appearance. Exactly $p$ leaves introduce new names. Only the remaining $g+1-p$ leaves need identifiers for old inputs or gates. Constants or unary operations can be simplified in a minimum circuit over the full binary basis. A description referring to an unfinished ancestor is invalid.

There are at most $`\mathrm{Cat}_g 16^g 2^{g+1}(p+g)^{g+1-p}`$ descriptions up to input renaming. The factors count tree shapes, gate types, flags on leaves and references. Evaluate each legal description on the complete table. Luks’s polynomial-time truth-table isomorphism algorithm checks whether an input permutation carries the result to the target. Summing over $p-1\le g\le s$, with $e=s-(p-1)\ge0$, gives

```math
2^{O(s+e\log(p+s))}\,\mathrm{poly}(2^p).
```

For $e=O(p/\log p)$ this is polynomial in the essential table length $2^p$. This verifies the polynomial-time regime anticipated by the earlier compressed-enumeration proposal. Reading the original table and deleting dummy variables adds polynomial time in its original length. As a check on the enumeration, v43 compared it with labelled enumeration on three inputs. The sets agreed on all 114 essential functions realizable with at most two gates and all 194 realizable with at most three. The general runtime follows from the description count. Earlier proposal, §2.1 · [Luks, STOC 1999](https://doi.org/10.1145/301250.301427) · v43, §§5 and 9

**Why an unsatisfiable tree must overflow.** Each restriction has a polynomial-length reduction output, so $p=O(\log n)$. Whenever $e\le A\log n/\log\log n$, the exponent above is $`O_A(\log n)`$. Decide these nodes exactly, along with constants, unary functions and cutoffs outside the feasible range. For $p\lt \delta\log n$, the essential table and its normalized cutoff have a polynomial-time SAT encoding of length at most $\sqrt n$ for sufficiently small fixed $\delta$. Decide it recursively. At each depth merge equivalent remaining outputs at equal cutoffs, keeping a representative source restriction for branching. Equivalent outputs have the same answer. Input and output negations can be absorbed into binary gates at the surviving arities.

There are polynomially many arity and cutoff bins after eliminating trivial cutoffs. Set a frontier limit of $n^b$ times a polynomial bound on their number, and accept immediately upon overflow. A satisfiable root retains a satisfiable branch or accepts early. If only finitely many lengths had an unsatisfiable overflow, those exceptions could be hardwired. The procedure would then decide SAT in time $T(n)\le n^{O(1)}(1+T(\sqrt n))=n^{O(1)}$. The contradiction forces an overflowing unsatisfiable root and hence a bin of the claimed size. This counting argument does not locate an overflowing tree. The generator later in this chapter finds a single high-excess NO output under the same assumption. Its index controls the length of the unsatisfiable source formula. Whether it can also control the essential table length for the original reduction remains open. v41, §8

<a id="rev5--eth-hard-no"></a>


<a id="rev5--exponentially-many-inequivalent-outputs-under-eth"></a>

##### Exponentially many inequivalent outputs under ETH

**Theorem.** Assume the Exponential Time Hypothesis (ETH). Fix a correct deterministic polynomial-time many-one reduction $R$ from SAT to ordinary MCSP. There are constants $`a,b\gt 0`$ such that, for infinitely many **variable counts** $v$, an unsatisfiable sparse 3-CNF on $v$ variables has a restriction depth with at least $2^{bv}$ pairwise inequivalent NO outputs. They share the same essential arity $p$ and original gate cutoff $s$, with

```math
C(T)\gt s\gt \frac{av}{\log_2 v},\qquad 2^p\ge bv .
```

The reduction writes only polynomially many rows, so $`p=O_R(\log v)`$. Consequently these outputs require $2^{\Omega(p)}$ gates in their essential arity. Here $v$ counts variables in the root formula. The preceding theorem's $n$ measures its encoded bit length. Completion note, §6

**Proof.** By ETH and sparsification, there are constants $`D,\delta\gt 0`$ for which an algorithm running in $2^{\delta v}\mathrm{poly}(v)$ time cannot decide all 3-CNFs with $v$ variables and at most $Dv$ clauses. Branch on variables in a fixed order and apply $R$ to each visited restriction. Its output length is $`v^{O_R(1)}`$. Remove dummy inputs, decide the constant and unary cases, and accept any cutoff that pays for the elementary disjunctive-normal-form construction on the table. The remaining arities and cutoffs have only polynomially many possible values. [Impagliazzo, Paturi and Zane, sparsification and Corollary 2](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf)

When $`s\le av/\log_2 v`$, enumerate binary gate lists and check every row. There are at most $`2^{O((s+1)\log_2(p+s+2))}`$ descriptions, so this costs $2^{Kav+o(v)}$ per visited node for a fixed $K$. Accept on a true result and discard a false one. At each depth, give equivalent remaining outputs at equal cutoffs a canonical key and keep one source restriction per key. Trying all input permutations and all input and output polarities takes $2^{p+1}p!\mathrm{poly}(v)=2^{o(v)}$ time per table. Sorting the keys merges a whole depth within the same exponential rate.

Accept if a depth contains more than $\lceil2^{2bv}\rceil$ distinct surviving keys. Evaluate leaves directly. A satisfiable root either accepts early or retains a satisfiable representative with a satisfiable child. If only finitely many variable counts admitted an unsatisfiable root exceeding this limit, deciding those sizes by brute force would give a correct algorithm with running time $2^{(2b+Ka)v+o(v)}$. Choose $a,b$ so $2b+Ka\lt \delta$. The contradiction supplies infinitely many unsatisfiable roots exceeding the limit. Every surviving output there is NO. One common arity and cutoff bin must contain at least $2^{bv}$ inequivalent tables for large $v$. At arity $p$ there are at most $2^{2^p}$ Boolean functions, giving the claimed table-length bound.

**Search with an oracle.** On input $1^v$, a polynomial-time procedure with a $`\Sigma_2^P`$ oracle can find a high-cutoff unsatisfiable formula satisfying these cutoff and length bounds on infinitely many indices. Ask whether a 3-CNF of at most $`O_D(v\log v)`$ encoded bits exists whose reduction has the required cutoff and essential arity and whose every assignment fails. A polynomial number of prefix queries recovers one formula when one exists. On successful indices the table has between $bv$ and $\mathrm{poly}(v)$ rows. This locates one qualifying input, without having to identify an overflowing root or enumerate its entire depth. Ordinary polynomial-time generation at the joint bounds $`s\gt av/\log_2 v`$ and $2^p\ge bv$ for the original reduction remains open.

<a id="rev5--no-generators"></a>


<a id="rev5--a-fixed-generator-can-be-defeated"></a>

##### A fixed generator can be defeated

Assume some correct deterministic reduction $`R_0`$ from SAT to MCSP exists. Let a fixed polynomial-time unary generator $G(1^m)$ output only unsatisfiable formulas with $m\le(|G(1^m)|+2)^c$ for a fixed $c$. Its range is decidable in polynomial time by trying all eligible indices. Modify $`R_0`$ to return the fixed NO pair consisting of two-input AND and cutoff zero on this range, and to use $`R_0`$ elsewhere. The result is still a correct reduction and defeats this generator at every length. The same proof handles any fixed finite portfolio of such generators. A generator tailored to the reduction escapes this argument. The following theorem constructs one with growing cutoff excess and a polynomial relation between its index and the length of its source formula. The essential length of the resulting table requires a separate argument.

<a id="rev5--source-honest-generator"></a>


<a id="rev5--a-reduction-dependent-generator-for-unsatisfiable-formulas"></a>

##### A reduction-dependent generator for unsatisfiable formulas

**Theorem.** Assume $\mathrm P\ne\mathrm{NP}$ and fix a correct deterministic polynomial-time many-one reduction $R$ from SAT to ordinary MCSP. For every fixed $`A\gt 0`$ there is a deterministic polynomial-time generator $G$ depending on $R$ and $A$. Every $G(1^n)$ is an unsatisfiable formula of length between $n$ and a polynomial in $n$. For infinitely many $n$, writing $m=|G(1^n)|$, $(T,s)=R(G(1^n))$ and $p$ for the essential arity of $T$, we have

```math
C(T)\gt s\gt p-1+A\frac{\log_2 m}{\log_2\log_2 m}.
```

The length guarantee here concerns the source formula. The theorem leaves open whether the essential table of the original $R$ has $n^{\Omega(1)}$ rows on the successful indices.

**Proof.** Construct a polynomial-time SAT heuristic $H$ that accepts every satisfiable formula. On a formula of length $m$, compute $R$ and delete dummy variables. Handle arities zero and one exactly. Use the exact enumeration proved above when $s-(p-1)$ is at most the chosen threshold, and otherwise accept. For a computable integer threshold one can take

```math
k(m)=\left\lceil B\frac{h}{\max(1,\lfloor\log_2 h\rfloor)}\right\rceil,
\qquad h=\max(2,\lceil\log_2(m+1)\rceil),
```

with any fixed integer $`B\gt A`$. For all sufficiently large $m$ this exceeds the threshold in the theorem. The arity is $O(\log m)$, so enumeration in the range $s-(p-1)\le k(m)$ takes polynomial time by the enumeration bound above. Correctness of $R$ gives the one-sided guarantee. Every false positive of $H$ at sufficiently large length has the asserted strict gate inequalities.

Fix a scale $n$. Use a satisfiability-preserving padding operation that adds tautological clauses, or conjuncts a tautology in the formula encoding. Throughout, pad small formulas to length at least $n$ and at most $\mathrm{poly}(n)$. Guess a formula $F$ of length $n$ and a prefix $u$ of an assignment in a fixed variable order. A polynomial-time test $`W_n`$ accepts the pair when $H$ accepts the padded restriction $`F|_u`$ and either of the following holds.

- The prefix assigns every variable and $`F|_u`$ evaluates to false.
- The prefix leaves a variable unset, and $H$ rejects both padded child restrictions.

An accepting pair certifies that the padded parent is unsatisfiable. In the second case this follows because both children are unsatisfiable. Moreover, $`W_n`$ has a witness at infinitely many scales. Otherwise the polynomial-time algorithm $`F\mapsto H(\mathrm{pad}_{|F|}(F))`$ would decide SAT at all sufficiently large lengths. Indeed, a false positive on an unsatisfiable input yields a witness by following accepted child restrictions until both children are rejected or a false leaf is reached.

Encode candidates for $`W_n`$ in a fixed $\mathrm{poly}(n)$ number of bits. For each binary prefix $v$ of a candidate, the Cook–Levin construction gives a formula $`Q_v`$ expressing that some completion of $v$ passes $`W_n`$. Pad these formulas to length at least $n$. The construction is uniform in $n,v$ and uses the fixed code of $H$. Run $`H(Q_{\varnothing})`$. If it rejects, emit a padded fixed contradiction. If it accepts, follow any child $`Q_{v0}`$ or $`Q_{v1}`$ that $H$ accepts. When both children are rejected, emit $`Q_v`$. Its two children express exhaustive alternatives and both are unsatisfiable, so $`Q_v`$ is a false positive of $H$. At a full prefix, perform the test $`W_n`$ directly. If it passes, emit the padded parent restriction it certifies. If it fails, emit $`Q_v`$, which is again an accepted unsatisfiable formula. The search uses polynomially many calls to $H$. Whenever $`W_n`$ has a witness, $`Q_{\varnothing}`$ is satisfiable and the fallback is impossible. This proves the theorem.

The polynomial-time search uses the constructive SAT refuter technique. The direct argument above supplies the stronger output guarantee needed here because $H$ accepts every satisfiable input. [Chen, Jin, Santhanam and Williams, §5.2](https://arxiv.org/pdf/2203.14379)

**Corollary for a normalized reduction.** Any hypothetical $R$ can be converted to an answer-equivalent reduction $R^+$ for which the generator above also satisfies $2^p\ge n$ at every index, with $p$ now the essential arity of the $R^+$ output. On a source of length $m$, remove dummy inputs. For $p\ge2$ put $`d=\max(0,\lceil\log_2 m\rceil-p)`$, replace $f$ by $`f(x)\oplus y_1\oplus\cdots\oplus y_d`$ and raise $s$ by $d$. Each appended XOR costs one gate. Conversely, fixing the last fresh input to zero in any circuit deletes at least one gate that uses it. All resulting unary functions can be substituted as wires with their polarity absorbed into later full-basis gates, including the output polarity when needed. The surviving function still has at least two essential inputs. Repetition gives $`C(f\oplus y_1\oplus\cdots\oplus y_d)=C(f)+d`$. Thus the original answer and the excess $s-(p-1)$ are preserved. For $p\lt 2$, decide the instance directly, substitute two-input AND with cutoff one on YES or zero on NO, and apply the same padding. The essential table of $R^+$ has between $m$ and $\mathrm{poly}(m)$ rows. Applying the theorem to $R^+$ gives the claim. The normalization changes the writer. For the original $R$, simultaneously obtaining the ETH-scale cutoff and a polynomial relation between the unary index and the essential table length remains open. Both generator results assume a correct reduction as their starting point.

<a id="rev5--benchmark"></a>

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 1](page-1.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 2 of 5 · [Page 3 →](page-3.md)

<!-- navigation:end -->
