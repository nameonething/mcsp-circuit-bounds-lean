# Global evidence at a quadratic ordinary circuit cutoff

Write $`n`$ for the address length, $`N=2^n`$ for the truth table length, and $`s=n^2`$ unless stated otherwise. The circuit basis contains all binary Boolean functions, with free constants and output sign. Three different information models give different answers.

* A universal public-coin interactive proof uses $`\mathrm{poly}(n)`$ communication and a single $`N`$-entry input pass by the verifier.
* For some balanced hard tables, even a randomized interactive verifier with unlimited communication must read $`N^{1-o(1)}`$ ordinary entries in expectation at the exact quadratic cutoff. At any fixed multiplicative margin $`A\ge1`$ the lower bound is $`N^{1/A-o(1)}`$.
* A single fixed deterministic linear sketch from which every instance is to be decided must retain at least $`N-1`$ binary measurements, even with unrestricted proof strings or unbounded decision time. The bound is exact.

The first statement concerns communication, the second ordinary entry queries, and the third arbitrary predetermined parities. All are unconditional. None gives a noninteractive polynomial-time certificate for every hard table.

## Universal interactive verification

For $`s\ge1`$, encode $`s`$ gates using $`B=s(2\lceil\log_2(n+s+2)\rceil+4)`$ bits $`w`$. Per gate choose its truth table and two earlier pointers. Invalid pointer codes denote a constant. Every code is meaningful, and the collection computes exactly the tables of size at most $`s`$. Smaller circuits pad by projections, constants and signed literals are included, and any output sign can be absorbed in the final gate. Write $`x`$ for an address and $`z`$ for the $`s`$ proposed gate values there. The desired claim is

```math
\forall w\in\{0,1\}^B\ \exists x\in\{0,1\}^n,\ z\in\{0,1\}^s:
\quad z\text{ is the correct trace of }w\text{ on }x,\quad z_s\ne T(x).
```

Set $`m=B+n+s`$. Arithmetize the quantifier-free matrix over a finite field $`\mathbb F`$. Each input pointer is a multilinear selector in its own address bits. Index $`a`$ contributes its selected earlier wire value times $`\prod_j(w_j\text{ if }a_j=1,\text{ otherwise }1-w_j)`$. Omit invalid codes. The four opcode bits interpolate the binary truth table at the resulting two selected values. Multiply the $`s`$ equality polynomials $`1-u-v+2uv`$ checking the gate traces, and the disagreement polynomial $`z_s+\widetilde T(x)-2z_s\widetilde T(x)`$. Here the multilinear extension $`\widetilde T`$ is for address bits only. The polynomial agrees with the predicate on all binary inputs and has individual degree at most $`d_0=2s+3`$. A selected data variable appears with degree at most two in any gate factor, and $`\widetilde T`$ is individually affine. Evaluating all gate factors at a supplied field point takes $`\mathrm{poly}(m)`$ operations in addition to evaluating $`\widetilde T`$ once.

Use the standard QBF arithmetization protocol with degree reduction. Multilinearize each of the $`m`$ variables by the operator $`R_i f=(1-X_i)f|_{X_i=0}+X_i f|_{X_i=1}`$. Eliminate the innermost quantified bit. For a universal bit use the product of its two restrictions and for an existential bit use their sum minus their product. This preserves Boolean truth and leaves degree at most two in every remaining variable. Multilinearize all of them and repeat. The top result is a scalar equal to the truth value of the claim over every field. [Lund, Fortnow, Karloff and Nisan](https://lance.fortnow.com/papers/files/ip.pdf) · [Shamir](https://doi.org/10.1145/146585.146609) · [Shen's degree-reduction proof](https://doi.org/10.1145/146585.146613)

Starting from the claimed top value one, undo each operator in reverse. The prover sends the univariate restriction of the preceding polynomial in the bit being undone, with all other current coordinates fixed. The verifier enforces the degree bound and uses its values at zero and one to check the prescribed product, Boolean OR or interpolation equality. The verifier then publicly chooses a fresh uniform field element, using the claimed polynomial there as the new scalar. A false current claim that passes the immediate test means the prover's univariate differs from the true one. The probability that its new value becomes true is at most its degree divided by the field size. There are at most $`O(m^2)`$ steps. The initial $`m`$ multilinearizations have univariate degree at most $`d_0`$. Every subsequent one has degree at most two, and every quantifier has an individually multilinear predecessor. The sum of degree bounds is at most $`m d_0+2m^2+2m`$. Taking a power-of-two field of order greater than three times this sum yields perfect completeness and soundness error at most $`1/3`$, against adaptive unbounded provers. An irreducible polynomial of the required logarithmic degree can be found by deterministic exhaustive search in polynomial time in $`m`$.

Both the total messages, in bits, and the verifier's randomness fit $`O((m^2+m d_0)\log(m+2))`$. The verifier uses $`O(m^2)`$ exchanges, polynomial auxiliary space and $`O(N+\mathrm{poly}(m))`$ field operations. At the final point, evaluate $`\widetilde T`$ in one truth-table pass using the recursion $`(1-a)T_0+aT_1`$ and a depth-$`n`$ stack of partial evaluations. There are $`N-1`$ internal pairs. One may also pre-sample the challenges privately, compute this evaluation upon first receiving the table and reveal the challenges one at a time during interaction. No challenge is visible to the prover before the corresponding message. Thus the same distribution implements a streaming protocol. The final equality is deterministic. Honest prover time is unrestricted. A recorded transcript alone has no such soundness guarantee.

## Nearly full input access is sometimes necessary

Let $`A\ge1`$ be fixed. For every sufficiently large $`n`$ there is a balanced $`n`$-input $`T`$ with $`C(T)\gt A s`$ and a distribution $`\mathcal D`$ entirely on tables of complexity at most $`s`$ such that, at every input $`u`$,

```math
\Pr_{F\sim\mathcal D}[F(u)\ne T(u)]\le
2^{-(1-o(1))n/A}.
```

This sharpens the exponent $`c_0 n/A`$ of the monograph's graph fingerprint by pooling the output lookups at leading constant. At $`A=1`$ the coefficient of $`n`$ is best possible for ordinary row certificates because the full $`N`$ rows always suffice.

For the construction set $`\eta=1/\sqrt{\log n}`$, $`r=\lceil\log(8An\log n)\rceil`$, and $`m_0=n-r-1`$. Set

```math
L=\left\lceil(1+\eta)A s\log(As)/m_0\right\rceil.
```

These $`L`$ active addresses fit among the $`2^r`$ possible $`y`$'s. Choose arbitrary $`p:[L]\to\{0,1\}^{m_0}`$, extending it by zero on the remaining addresses. Use $`T(y,z,b)=b\oplus[z=p(y)]`$. The $`2^{m_0 L}`$ choices give distinct balanced tables. Depth-first circuit encoding bounds the log count at cost at most $`g=\lfloor As\rfloor`$ by $`(g+1)\log(n+g+2)+O(g+\log(g+2))`$, including the expansion tree, all gate opcodes, named leaves and the output choice. This is less than $`m_0 L`$ for large $`n`$. Thus some $`p`$ has the required hardness.

Take $`\ell=\lfloor(1-5\eta)m_0/A\rfloor`$ and use the competitor $`F_H(y,z,b)=b\oplus[Hz=H p(y)]`$ for a uniform binary $`\ell`$-by-$`m_0`$ matrix $`H`$. Equality at a true graph point is exact. A nonzero difference survives all tests incorrectly with probability $`2^{-\ell}`$. It remains to charge the whole circuit.

**One matrix times the input.** Group the $`m_0`$ data bits into blocks of width $`u=\lfloor(\log n)/2\rfloor`$. Generate all XORs in each block using at most $`2^u`$ gates per block. For each of the $`\ell`$ outputs XOR one precomputed subset from each block. The total $`O(n^{3/2}/\log n+\ell m_0/\log n)=O(s/\log n)`$ is $`o(\eta s)`$.

**The multi-output prefix lookup.** For any $`\ell`$-bit data on the first $`L`$ addresses, vanishing beyond, put $`M=\ell L`$, $`k=\lceil2\log\log M\rceil`$ and $`t=\lfloor\log M-5\log\log M\rfloor`$. At these parameters $`k\lt r`$, $`2^k=\Theta((\log M)^2)`$, and $`L\gg2^k`$. Generate all minterms on the low $`k`$ input bits and on the high $`r-k`$ input bits by their prefix trees. For each of $`G=\lceil2^k/t\rceil`$ blocks of low minterms, generate the OR of every subset, at most $`G2^t=O(M/(\log M)^4)`$ gates. For each output and each active high prefix, OR the $`G`$ selected subset values. AND with that high prefix indicator, then OR the active prefixes. The final incomplete prefix is padded with zero. The total main charge is at most $`\ell\lceil L/2^k\rceil(G+1)`$. The high and low minterms cost $`O(2^k+2^{r-k})`$. Together the cost is at most

```math
\frac{M}{\log M}\left(1+O\!\left(\frac{\log\log M}{\log M}\right)\right).
```

Apply this to $`H p(y)`$. Here $`M\le(1-3\eta)s\log(As)`$ for large fixed $`A`$, $`\log M=\log s+O(\log\log n)`$, and $`\log(As)=\log s+O_A(1)`$. Consequently the lookup costs at most $`(1-2\eta)s`$ eventually. The matrix and $`O(n)`$ comparisons, final conjunction and balance bit fit the remaining allowance. Thus every competitor has cost at most $`s`$.

**Randomized interaction and adaptive addresses.** Consider any correct verification protocol whose only access to the individual input table is via ordinary queried bits. Fix a hard $`T`$ above and an honest prover strategy accepting with probability $`c`$. On a random cheap $`F`$ let the cheating prover simulate that same strategy for $`T`$, ignoring its actual cheap input. Couple its coins and the verifier's coins to those on the hard computation and draw $`F`$ independently. Until a queried position differs, both transcripts and all subsequent queries coincide. Conditional on the entire original hard transcript, a union bound gives probability of divergence at most $`2^{-\ell}`$ times its number of queries. If every cheap input and every prover have acceptance at most $`\sigma`$, then

```math
{\mathbb E}[\#\text{ ordinary input queries on }T]\ \ge (c-\sigma)2^\ell.
```

This works with unbounded proof length, arbitrary interaction, and expected rather than worst-case query cost on the chosen hard input. In particular the universal protocol above has optimal exponent $`1+o(1)`$ in its worst-case number of entries read, even though its communication is polynomial in $`n`$. Since $`T`$ was obtained by counting, this yields no deterministic uniform printer of hard tables.

**Quantum entry access.** The same family requires $`\Omega(2^{\ell/2})=N^{1/(2A)-o(1)}`$ coherent oracle queries even with arbitrary quantum proof interaction. Fix and purify the honest hard-input strategy and let it act on cheap inputs as the cheating strategy. At query step $`j`$ of the hard computation, let $`p_j(u)`$ be the squared address mass. Replacing the hard oracle there by the cheap one changes the joint state norm by at most $`2\sqrt{\sum_{u:F(u)\ne T(u)}p_j(u)}`$. The expected change is at most $`2\,2^{-\ell/2}`$ by Jensen. Telescoping the two full evolutions and using the measurement trace-distance bound gives acceptance gap at most $`2q\,2^{-\ell/2}`$ with $`q`$ queries. This uses bounded worst-case $`q`$. [Bennett, Bernstein, Brassard and Vazirani](https://arxiv.org/abs/quant-ph/9701001)

The square-root exponent is attainable on these same promised hard targets with polynomial communication. The prover first supplies a polynomial-size ordinary circuit $`G`$ claimed to compute $`T`$. Such a circuit exists for every displayed graph table, since its whole active map has $`m_0L=O_A(n^2\log n)`$ explicitly storable bits. Check that $`G`$ itself has minimum greater than $`s`$ by the QBF protocol above with an extra trace for its known gate list, giving a verifier of polynomial cost in $`n`$ with no queries to $`T`$. Independently use quantum search for a row at which $`G`$ and the supplied oracle $`T`$ disagree. Searching for an unknown nonzero number of marked rows costs $`O(\sqrt N)`$ oracle calls at constant bounded error, and any reported mismatch can be checked. With an honest equal circuit this equality test always accepts. On every cheap $`T`$, either the candidate circuit computes an easy function or it disagrees with $`T`$ somewhere. Each case is rejected with high constant probability. For arbitrary hard tables one could instead send the entire $`N`$-bit candidate, retaining the query bound at higher communication. [Boyer, Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9605034)

## The exact obstruction for a fixed linear sketch

Let $`E_s^{(n)}\subset\mathbb F_2^N`$ be all $`n`$-input truth tables with at most $`s`$ gates. Write $`\mathbf 1`$ for the all-one truth table. For $`s\ge1`$, suppose at least one function of $`n-1`$ inputs has minimum exactly $`s`$. The group of translations $`d`$ preserving $`E_s^{(n)}`$ is exactly $`\{0,\mathbf 1\}`$.

Indeed this stabilizer is a binary linear space and is invariant under complementing any input coordinate, because signed input changes can be absorbed in the full basis. Therefore it contains every Boolean derivative $`d(x)+d(x+e_i)`$ of each of its members. A nonconstant member gives a nonconstant affine member by choosing a maximum-degree ANF monomial and differentiating in all but one of its coordinates. The surviving linear coefficient in the remaining coordinate is one.

Write this affine member as $`x_i+h_0(x_{-i})`$. For each $`g\in E_s^{(n-1)}`$ extend $`g`$ by ignoring $`i`$. Stabilization says $`x_i+(g+h_0)`$ has size at most $`s`$. If $`h=g+h_0`$ is nonconstant, $`C(x_i+h)=C(h)+1`$. One XOR gives the upper bound. Conversely, fix $`x_i=0`$ in a minimal circuit. A live gate directly reading $`x_i`$ becomes constant or unary and can be bypassed in the full basis with signed wires, since the original output depends on $`x_i`$ and another variable. At least one gate is saved. If $`h`$ is constant its size is already zero. In all cases $`g\mapsto g+h_0`$ therefore injects $`E_s^{(n-1)}`$ into $`E_{s-1}^{(n-1)}`$. The exact-size hypothesis makes the latter strictly smaller, a contradiction. Output sign puts $`\mathbf1`$ in the stabilizer.

The hypothesis holds for $`s=\Theta(n^2)`$ at all sufficiently large $`n`$. Choose $`u=\lceil\log(16s\log(s+2))\rceil`$. Counting circuit descriptions shows that some $`u`$-input function exceeds $`s`$ gates. A path from zero to that table changing one entry at a time changes the circuit minimum by at most $`u`$, since the minterm for that row costs $`u-1`$ gates and a single XOR flips it. Immediately before first crossing $`s`$ the minimum $`g`$ lies in $`[s-u+1,s]`$. For large $`n`$ this function is nonconstant. AND with each of $`s-g`$ fresh variables. Every AND adds exactly one gate by the restriction argument at input value one. The available $`n-1-u`$ fresh variables exceed $`u`$, giving exact minimum $`s`$ on at most $`n-1`$ variables. Dummy coordinates preserve the minimum.

For any fixed linear map $`H:\mathbb F_2^N\to\mathbb F_2^d`$, a decision or a sound-and-complete proof system whose only view of $`T`$ is $`H T`$ must give equal answers on every coset of $`\ker H`$. Thus it can characterize the exact cutoff on every table if and only if $`\ker H\subseteq\{0,\mathbf1\}`$. Its rank must be at least $`N-1`$. Conversely, $`T\mapsto(T(x)+T(0))_{x\ne0}`$ retains $`N-1`$ bits and recovers $`T`$ up to the free output sign, which suffices with unrestricted computation. The same obstruction applies to an externally randomized verifier that only ever learns this *fixed* sketch: any two tables with the same sketch induce identical attainable acceptance probabilities.

At a multiplicative gap, just the all-zero fiber already requires rank at least $`N-O(As\log(n+As))`$. Indeed every member of the kernel gives the same summary as the zero function and must have complexity at most $`As`$ to avoid identifying that easy table with a promised hard one. Counting descriptions at the larger cutoff bounds the kernel dimension.

A fresh or proof-selected global measurement is different. Let $`M_s`$ count the cheap circuits, choose $`|\mathbb F_{2^k}|\gt M_s N`$, and use the digest $`P_T(r)=\sum_{j=0}^{N-1}T_jr^j`$. At every fixed hard $`T`$, some field point $`r`$ has $`P_T(r)\ne P_F(r)`$ for every cheap $`F`$, by the polynomial root bound and union bound. The challenge and response cost $`2k=O(s\log(n+s)+n)`$ bits. The new obligation is to certify that the reported digest lies outside the set of all cheap digests; a deterministic enumeration checker remains superpolynomial in $`N`$ at this cutoff. This illustrates why the fixed-sketch lower bound and a short interactive global proof can coexist.

The companion checker exhausts 1,998 candidate translations over five small exact-cutoff instances, 32,768 Boolean gate-trace evaluations, 1,024 streamed multilinear evaluations, 5,536 padded multi-output lookup coordinates and 32,768 coupled adaptive query paths. These examples check components of the proofs. The asymptotic counting and probability bounds follow from the arguments above.
