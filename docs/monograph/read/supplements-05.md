[Contents](../README.md) · [Verification ledger](../verification.md)

<a id="supplement-05-section-12"></a>

#### 12. Read-once supports from ternary coefficients

At gate count $\tau (H)-1$ the hidden support is a minimum cover and the input–gate wiring is a tree. Every support singleton has positive output because its vertex has a neighbor outside that minimum cover. Normalize each wire by its value at zero. A gate has values 0,1,1 at inputs 00,10,01, respectively, because each child’s singleton can change the final output. Hence all gates are OR or XOR. The next argument applies to any such read-once formula on its essential variables.

Let $`c_{T}`$ be the coefficient of the nonempty squarefree monomial indexed by $T$ in the unique multilinear real polynomial of $F$. For any $T$ containing an ignored vertex it vanishes. For $T$ contained in the support, set other variables to zero and prune zero children in the read-once tree. At each joining node the top coefficient multiplies by $-1$ for OR or by $-2$ for XOR. Thus $`c_{T}^{2}`$ modulo three is exactly the indicator that $T$ is contained in $S$.

From the public evaluations on subsets of $T$, inclusion–exclusion gives a known linear form in the decoder bits equal to $`c_{T}`$ modulo three. Its square lies in the space of the $M^{2}$ ordered products of decoder bits. For the empty subset use the square of the known-positive label on any edge. The same vector of unknown products works for every queried test.

##### 12.1 Keep the whole candidate list polynomial

For $k$ distinct binary points construct $k$ squarefree monomials whose incidence matrix on those points is nonsingular, over any field, and whose degrees are at most $`\log_{2}k`$. Split the last coordinate. Recursively use the union of the two projected sets, then use the intersection multiplied by the last coordinate. Subtract the two values on each doubled point to obtain independence. The recursive basis is monotone under inclusion of point sets and is downward closed. Since it has $k$ members, the degree bound follows.

Merge coordinate blocks in a binary tree. Form every union of candidate supports from the two children. If each list has at most $M^{2}$ members this gives $k\le M^{4}$ distinct tentative supports. Use their separating monomials as tests. Each needs at most $k$ public evaluations. Retain just the incidence signatures in the ternary column space of the decoder-product features. The tentative signatures are independent, so at most $M^{2}$ survive. The true support survives by the coefficient identity. At the root take the smallest candidate cover after direct edge verification.

For a signed read-once witness with support size within a constant of $\tau$ on a bounded-degree graph, only constantly many essential variables can have zero singleton coefficient. Guess them, pin them to zero, recover the remaining support, restore the guessed vertices and verify the cover. The archived checks test the coefficient identity on 6,396 nonempty subsets and independently check 156 separating bases.

<a id="supplement-05-section-13"></a>

#### 13. A sharp obstruction for polynomial images

Let $V$ be the set of common solutions of binary affine-product equations $`a_{i}(x)b_{i}(x)=0`$. A degree-$`D`$ polynomial source is $F(U)$, where $U$ is uniform on any number of independent bits and each output coordinate of $F$ has degree at most $D$. Its min-entropy $h$ means no output point has probability greater than $2^{-h}$.

For every fixed positive degree $D$ and fixed $`\varepsilon \gt 0`$, there are sets $V$ of support entropy at least $`(\log_{2}(3/2)-\varepsilon)n`$ that capture at most $2^{-\Omega (h)}$ of every sufficiently high-entropy degree-$`D`$ source. The constants depend on $D$ and $\varepsilon$. The equations can be constructed in $2^{O(n)}$ time with those parameters fixed.

Use $t=\lceil (1+\delta)n\rceil$ random affine products with a small fixed rational $`\delta \gt 0`$. These fit the monograph’s full weighted budget. The expected number of surviving points is $2^{n}(3/4)^{t}$. We remove all sufficiently large fixed-dimensional affine flats and finitely many types of polynomial images with independent highest-degree coefficients. Avoiding those witnesses controls all input lengths.

Conversely the monograph’s affine-cover theorem gives a $`b`$-dimensional affine flat whenever $`\vert V\vert \gt (3/2)^{n}(4/3)^{b-1}`$. An affine source is available at every positive degree bound. Thus for any prescribed $h(n)\to \infty$ with $h=o(n)$, the supremal support-entropy rate for avoiding these sources, even up to vanishing captured mass, is exactly **$`\log_{2}(3/2)`$**.

##### 13.1 Reduce an arbitrary polynomial image to a finite witness

For degree $e\ge 2$ the $`e`$-fold additive derivative of a degree-$`e`$ map is an alternating multilinear map. On any basis its distinct $`e`$-subsets give the top coefficients. Color each $`s`$-subset of basis vectors by all linear relations among its $\binom{s}{e}$ coefficients, in their ordered positions. A large enough finite hypergraph Ramsey number gives a homogeneous collection of any prescribed constant size. [Ramsey, On a Problem of Formal Logic](https://doi.org/10.1112/plms/s2-30.1.264).

If the relation space is zero, there is an $`s`$-dimensional restriction with all top coefficients independent. Otherwise fix a nonzero relation and one contributing $`e`$-subset. At those $e$ positions vary between two separated basis axes and sum the $2^{e}$ relations. Terms omitting any varied position cancel. The derivative on the $e$ pair-sums is zero. Leave enough intervening axes to carry this out on every $e$ of any prescribed number of pairs. Their span reduces the polynomial degree. Induct to degree one, retaining injectivity on restrictions.

<a id="supplement-05-section-14"></a>

#### 14. Why every high-entropy source has small capture

Fix a parameter count $s$ for a degree-$`e`$ witness. Set $H=\binom{s}{e}$, and let $B$ be the number of monomials of lower degree. Each random ambient affine form pulls back to a uniform polynomial in a linear space of dimension at least $H$, since the top coefficients of the vector-valued map are independent.

There are at most $2^{1+JB}$ scalar degree-$`e`$ polynomials of absolute bias at least $1/3$, for a fixed odd $J$ depending only on $e$. In sign notation, multiply the derivative $g(x)g(x+y)$ by the sign of the mean. Its expectation at every $x$ is $g(x)\vert E g\vert$. A majority of enough random derivatives has error below $2^{-e-1}$ on average, hence some fixed list does. Degree-$`e`$ polynomials have pairwise relative distance at least $2^{-e}$, so the list specifies at most one. Each derivative has degree at most $e-1$.

If a random product $pq$ vanishes on the whole image, at least one of $p,q,p+q$ has absolute bias at least $1/3$, by expanding the indicator of $p=q=1$. The chance is at most $2^{3+JB-H}$. There are at most $2^{n(H+B)}$ parametrizations. Choose $s$ large enough that $\delta H$ dominates the fixed multiple of $B$. Then the expected number surviving all $t$ tests is at most $2^{-n}$. The affine case follows directly by counting the three ways two affine forms can have zero product. The volume indicators on distinct points are pairwise independent. Conditional expectations of the forbidden count and the squared volume deviation give deterministic construction time $2^{O(n)}$, with a constant depending on the fixed parameters.

The Ramsey induction supplies a constant $k$ such that a contained injective polynomial image on $k$ inputs contains a forbidden witness. If the preimage of $V$ under $F$ has density $p$, all points of a random affine $`k`$-cube lie there with probability at least $p^{2^{k}}$, by repeated conditioning and convexity. Any two distinct cube positions are independent uniform points, so their $`F`$-values agree with probability at most $2^{-h}$. A union bound gives $p^{2^{k}} \le \binom{2^{k}}{2}\cdot 2^{-h}$. This yields the capture estimate, also for mixtures whose components each have the given entropy.

For degree two the archive gives a smaller explicit $k$ through an alternating-bilinear derivative argument and a classification of quadratic annihilators of polar rank at least six. For higher fixed degree the constants can be very large. This is an obstruction to representing the varieties by high-entropy polynomial images. A uniform polynomial-time dispersing bit on all the varieties at sublinear entropy is still open.

<a id="supplement-05-section-15"></a>

#### 15. A more efficient restriction for dependent ANDs

In XOR–AND circuits allow arbitrary affine combinations for free and count binary products. Suppose a product $y=A(x)B(x)$, after previous substitutions, feeds the affine input $C(x)+y$ of a subsequent product. For a uniform bit $\sigma$ impose $A(x)B(x)+C(x)+\sigma =0$. The producer becomes affine and the chosen consumer input becomes constant. One rank-two equation linearizes both gates, and any fixed original assignment survives with probability one half.

Across a block of $r$ independent producers and $r$ consumers, suppose one chosen input from each consumer has affine coefficient matrix $M$ on the producers and $M$ is invertible. Fix these $r$ chosen inputs to random bits. Solving $M$ gives affine replacements for all producers. Enforce their $r$ product equations and the consumers become affine. This costs $r$ constraints and preserves each assignment with probability $2^{-r}$. The block must be scheduled so the chosen inputs contain no unresolved earlier consumer output.

Compared to paying for two independent marked products at the same saved-equation count, each usable producer$`/`$consumer pair gains one bit in the lower bound on monochromatic log-volume. In the fully paired regime this yields an asymptotic multiplicative-complexity obstruction of **$`2.302108\ldots n`$** at the monograph’s full budget. The earlier research note gives $2.136736\ldots n$ for general circuits. The stronger number here requires the stated dependency structure.

##### 15.1 What the replay checks

The parity compiler checks actual signed binary gate lists against all 1,728 rows of its small examples and retargets fixed linear families across 76 right-hand sides. It checks all 10,795 rank-two projections at a small three-variable cutoff and tests 7,680 bits of pooled multi-output lookup. The randomized proof has a separate exact Fourier and hash-moment check.

For the wide sketch proof the replay checks local concept classes, graph repairs, ternary coefficients and separating matrices. The source-image programs check fixed-degree tensor cancellations and signed derivative identities, along with the more specific quadratic classifications. Circuit certificates are also tested directly on small XOR–AND networks. The proofs, rather than extrapolation from finite inputs, establish all stated asymptotic bounds.

The gate construction answers the linear specification question. A reduction that writes a particular truth table can still exploit nonlinear structure. For the broader ordinary MCSP hardness question the published conditional nonadaptive reduction uses quasipolynomial time. [Hirahara and Ilango, FOCS 2025](https://www.rahulilango.com/papers/MCSP-Proceedings-2025.pdf).

<a id="supplement-05-section-16"></a>

#### 16. How the gate budget changes the answer

##### 16.1 From polynomially many constraints up to a full table

For any fixed $`\delta \gt 0`$ the synthesis bound $`(1+o(1))d/\log_{2}d`$ holds throughout $n^{1+\delta}\le d\le 2^{n}$. Use the identity if the first hash would require more than $n$ address bits. Now $r,m=O(\log d)$ and the first arithmetic costs $O(n(\log d)^{2})$. Since $d/(\log d)^{3}$ grows with $d$ and already dominates $n$ at the lower endpoint, these gates are uniformly lower order. The rest of the arithmetic costs $`\mathrm{polylog}\,d`$, and the interval and memory estimates from Sections 4–5 apply as written. At $d=2^{n}$ this gives the classical $2^{n}/n$ leading worst-case size.

At large $d$, the field construction can find its two sets of weights by random trials and exact rank tests. Each step has constant success probability. Construct the large field by a quadratic tower, finding a trace-one basis element by repeated squaring. Its degree is $O((\log d)^{4})$, and all rank tests are polynomial in the explicit table length. This gives an expected polynomial-time route. Section 21 gives a deterministic polynomial-time alternative at every rank in the theorem.

##### 16.2 Other cutoffs for ordinary MCSP

For any fixed $`\delta,\rho \gt 0`$ take a gate budget $s\ge n^{1+\delta}$ with $`s \log_{2}s\le (1-\rho)2^{n}`$. The sharp table-specific and randomized adaptive parity bounds remain $`(1+o(1))s \log_{2}s`$. The constructions in Sections 6–9 have overhead polynomial in $\log d$ plus $O(n(\log d)^{2})$, and their residual dimension $d/\sqrt{\log d}$ is still superlinear in $n$. The compact count leaves $`\log_{2}\vert E_{s}\vert \le (1-\rho /2)2^{n}`$ for all sufficiently large $n$, so a uniformly random table is still hard with overwhelming probability.

At the smaller budget $0\le s\le n-2$, consider the XOR of at least $s+2$ input variables. Its exact table-specific certificate rank is **$`s+2`$**.

For the upper bound compare $T(0)$ with $`T(e_{i})`$ along $s+2$ active coordinates. Every agreeing table depends on all those variables and needs at least $s+1$ gates. Conversely take any $q\le s+1$ parity measurements. The syndrome of the target belongs to the binary span of the syndromes of the coordinate functions. At most $q$ basis columns suffice to represent it. XOR those coordinates using at most $\max (0,q-1)$ gates. This easy function agrees with all $q$ measurements. A free output sign covers a complemented target as well.

<a id="supplement-05-section-17"></a>

#### 17. An interactive proof with two table parities

An unbounded prover can establish $`C(T)\gt s`$ with perfect completeness and soundness error below $1/3$. The verifier needs two binary linear measurements of $T$ and $\mathrm{poly} (n,s)$ communication. Each parity has a succinct description and both can be computed in the same pass over an explicit table.

Encode a candidate size-$`s`$ circuit as a polynomial-length bit string $c$, padding shorter circuits and specifying its output wire. Let Valid$`(c)`$ check the code. Let Trace$`(c,x,w)`$ check every gate value and output bit $`w_{\mathrm{out}}`$ in a claimed computation on $x$. These predicates have polynomial-size Boolean formulas. For example, for each gate reference enumerate its possible earlier sources, test the index and use the input or trace bit specified by that index.

Hardness says that for every $c$ there exist $x,w$ such that either $c$ is invalid or Trace$`(c,x,w)`$ holds and $T(x)$ differs from $`w_{\mathrm{out}}`$. The formula contains a single table atom. Over a binary extension field replace AND with multiplication, OR with $a+b-ab$, NOT with $1-a$ and XOR with addition. Replace the table atom by its multilinear extension, evaluated as a weighted sum of table entries.

At an address tuple $r$ the weight of Boolean row $z$ is $`\chi_{z}(r)=\prod_{i:z_{i}=1} r_{i} \cdot \prod_{i:z_{i}=0}(1-r_{i})`$. Write $`\widetilde{T}(r)=\sum_{z} T(z)\chi_{z}(r)`$. At Boolean addresses only the selected weight is one. The matrix of the quantified formula becomes a polynomial $P$ of known degree $D=\mathrm{poly} (n,s)$. With one claimed field value for $\widetilde{T}(r), P$ can be evaluated directly at any point.

##### 17.1 Keep every univariate check short

First multilinearize every variable by replacing the polynomial along that variable with the line through its values at 0 and 1. Then eliminate the innermost variable. The universal operator multiplies the two endpoint values, and the existential operator computes their OR. Multilinearize every surviving variable after each quantifier. These steps preserve Boolean truth. If there are $q$ individual quantified bits, the expression has $J=q(q+1)/2+q$ operators. Each intermediate individual degree is at most $\max (D,2)$. The final expression is one field element, which is one exactly for a hard table.

This is the degree-reduction arithmetization of a quantified Boolean formula. [Shen, IP = PSPACE: Simplified Proof](https://www.lirmm.fr/~ashen/mathtext/ip/1992/ip-pspace-simplified.pdf).

<a id="supplement-05-section-18"></a>

#### 18. Why the two checks suffice

Trace the expression backwards from the claimed final value one. At an operator in coordinate $i$ the prover sends a degree-at-most-$`D`$ univariate polynomial $g$ for its child, with the other coordinates fixed at the current point. The verifier checks the claimed parent value against the prescribed combination of $g(0)$ and $g(1)$. For a multilinearization that combination is the line’s value at the current coordinate.

If the local check passes, the verifier samples a fresh uniform field point a and continues with the child value $g(a)$. Whenever the parent claim is false, a polynomial that passes the local check must differ from the actual child restriction. The probability that the two agree at a is at most $D/\vert F\vert$. Summing over the $J$ steps bounds the chance of losing a false claim by $JD/\vert F\vert$.

At the bottom the prover commits to a field value $v$ for $\widetilde{T}(r)$. Evaluate the public formula using $v$. Then compare two independent random binary coordinates of $v$ against the two actual table parities with weights $`\lambda_{j}(\chi_{z}(r))`$.

A false $v$ passes both comparisons with probability $1/4$, because each $`\lambda_{j}`$ is a fresh uniform binary linear functional on the field. If $v$ is correct, a false bottom claim fails the direct formula check. Take $`\vert F\vert \gt 16JD`$, increasing $D$ to at least two. Total soundness error is at most $1/16+1/4=5/16$. An honest prover with a hard table passes with certainty.

The final address tuple is determined solely by the verifier’s field challenges and the fixed operator order. The verifier can privately sample these challenges and both functionals in advance, compute the two parities in one pass, and reveal challenges only as the protocol requires. The verifier keeps the final functionals, the two measurement masks and their answers private until the prover commits to $v$. Each row weight costs $\mathrm{poly} (n,s)$ work. Reading the explicit table takes $2^{n}\mathrm{poly} (n,s)$ time.

For $s=n^{2}$ the unassisted decision problem needs $`(1+o(1))s \log_{2}s`$ parities. Polynomial interaction brings this down to two for verifying a claim of hardness. A short noninteractive proof with efficient deterministic verification for every hard table is still open.

The replay checks arithmetic transitions for all 16 two-input tables at gate budget zero and exhausts the binary fingerprint tests over an eight-element field. The general soundness bound uses the polynomial root argument above.

<a id="supplement-05-section-19"></a>

#### 19. One table parity cannot give the same guarantee

Continue to count only binary parity measurements of $T$, with no additional access to the table. Allow measurements to depend on the prover’s messages and every previous answer. At the quadratic gate budget a single measurement cannot give perfect completeness and soundness error $1/3$, even with unlimited interaction.

More generally, with any fixed $k$ measurements and perfect completeness, the optimal worst-case soundness error is $2^{-k}+o(1)$. Thus the two measurements used in Section 18 are optimal at soundness $1/3$ for all sufficiently large $n$.

##### 19.1 An easy distribution meeting every short transcript

Choose a field $K$ with $`\vert K\vert \gt n^{2}`$ and binary degree $O(\log n)$. Fix a nonzero binary linear functional $\lambda$. Choose independent uniform elements $`t_{1},\ldots,t_{n},\beta`$. Use the table $`U(x)=\lambda (\beta \prod_{i:x_{i}=1}t_{i})`$. Each realized table has $O(n \log^{2}n)$ gates by conditional multiplication by fixed field elements. Thus it is easy for all sufficiently large $n$.

Take any nonzero parity mask a on table entries. The polynomial $`\sum_{x}a_{x}\prod_{i:x_{i}=1}t_{i}`$ is nonzero because distinct $x$ give distinct squarefree monomials. Its total degree is at most $n$. Averaging the character of the parity over $\beta$ gives zero unless this polynomial vanishes. Its absolute bias is therefore at most $n/\vert K\vert \lt 1/n$. Fourier inversion gives mass at least $2^{-r}-1/n$ to each given affine flat of codimension $r$.

##### 19.2 Simulate the prover for a hard table

Fix a hard table $T$ and one honest prover strategy for $T$. On an easy input, a cheating prover can simulate this strategy. Fix both parties’ coins. The genuine transcript for $T$ imposes at most $k$ independent parity equalities. Any easy table in that same affine flat gives the identical transcript, including all later probe choices. Perfect completeness makes that transcript accepting. Average over the coins and the easy distribution. Some fixed easy table is accepted with probability at least $2^{-k}-1/n$.

Conversely, the protocol in Section 18 can use $k$ independent final functionals and a field with $`\vert F\vert \gt nJD`$. Its error is at most $2^{-k}+1/n$ and its honest prover always succeeds. The communication is polynomial in $n$ for $s=n^{2}$. The finite replay also checks the easy distribution’s Fourier bound directly for all nonzero two-input table masks.

<a id="supplement-05-section-20"></a>

#### 20. How long must a single static proof be?

At $s=n^{2}$, fix any $k\ge 1$ parity queries. With perfect completeness and error $2^{-k}$, the optimal length of a proof given before the verifier draws its coins is **$`(1+o(1))s \log_{2}s`$ bits** when verifier computation is unrestricted. This includes two queries at error $1/4$.

##### 20.1 One proof must survive repeated tests

Let $L$ be the proof length, $c$ the completeness, and $0\lt e\lt c$ the soundness. Fix $0\lt \alpha \lt 1$ and put $`d=\lfloor \alpha s \log_{2}s\rfloor`$. By Section 9 there is one distribution on easy inputs that puts at least $p$ times uniform mass on each affine flat of codimension at most $d$, for some fixed $`p\gt 0`$.

Choose a uniform $`L`$-bit proof. Test it $R=\lfloor d/k\rfloor$ times with independent coins and accept only if all repetitions succeed. On a uniform table the probability of acceptance is at least $(1-o(1))2^{-L}c^{R}$, since almost all tables are hard and each hard table has a valid proof. On each easy table it is at most $e^{R}$. For fixed proof and coins, the accepting leaves are disjoint flats at depth at most $d$. Summing their domination bounds and averaging gives $`L\ge R \log_{2}(c/e)-O(1)`$. Setting $c=1$ and $e=2^{-k}$, then taking $\alpha$ toward one, gives the claimed lower bound.

##### 20.2 A short index selects a common fingerprint

Put $N=2^{n}$ and choose a binary field of degree $m$ with $`2^{m}\gt 4N\vert E_{s}\vert`$, using the compact count from Section 5. For each particular hard table, at most a quarter of the field points collide with any easy table’s polynomial evaluation. A list of $N+1$ independently sampled points misses that table with probability at most $4^{-(N+1)}$. Union over all $2^{N}$ tables. There is one fixed list with a separating point for every hard table.

The proof gives the list index and the claimed field value $v$, using at most $`n+1+m=(1+o(1))s \log_{2}s`$ bits. Check that $v$ is outside the easy range at this point. Compare $k$ independent random binary coordinates of $v$ with the corresponding $k$ actual table parities. A false value passes with probability $2^{-k}$. An honest separating value always passes.

A uniform unbounded verifier can find the first suitable list by exhaustive search. Alternatively its $O(Nm)$ bits can be public advice. Even given the list, the range check here enumerates small circuits. Efficient static verification for all hard tables is still open.

<a id="supplement-05-section-21"></a>

#### 21. A deterministic compiler for dense systems

Use the first hash and weights from Section 3, then the consecutive intervals and single binary row transformation from Section 4. Write $`k=\lceil (\log_{2}(d+2))^{4}\rceil, m`$ for the global field degree, and $K=k+m-1$. Each interval $g$ contributes $`q_{g}\le K`$ independent diagonal rows on binary coordinates $(y,j)$, where $j$ indexes a field bit. They vanish on earlier intervals. Pad coordinates outside the current interval with zeros.

Each local coordinate has $u=O(\log d)$ bits. Apply the deterministic first-fold method again to that local binary system, using $O(\log \log d)$ hash bits and a field of $O(\log \log d)$ binary degree. The pivot search and the univariate determinant tests are polynomial in $2^{u}=\mathrm{poly} (d)$. Expand the folded entries in binary. Each resulting diagonal row space $`V_{g}`$ is still $`q_{g}`$-dimensional, and its new ambient dimension $P$ is only $`\mathrm{polylog}\,d`$. The local multiplier and field weights need $O(\log d \log \log d)$ bits per interval.

One shared binary matrix $R$ of shape $P$ by $\ell$, where $`\ell =K+\lceil \log_{2}(2J+2)\rceil`$ for $J$ intervals, is injective on every known $`V_{g}`$. It can be constructed in deterministic polynomial time.

For random $R$ the expected number of surviving pairs $(g,v)$, with nonzero $`v\in V_{g}`$ and $vR=0$, is at most $J\cdot 2^{K-\ell}\lt 1$. Construct $R$ column by column. Let $`W_{g}`$ be the subspace annihilating the completed columns. Given a partly fixed column, let $`U_{g}`$ consist of vectors in $`W_{g}`$ supported on the fixed coordinates. Let $`U_{0}`$ be its subspace orthogonal to the prescribed bits. The conditional expected number of nonzero survivors of this column in group $g$ is $`(2^{\dim W}-2^{\dim U})/2+2^{\dim U_{0}}-1`$. The remaining columns contribute the same positive factor. Binary elimination computes all three dimensions. Choose each next bit so the total expectation does not increase. The final nonnegative integer is zero.

At each local address combine the appropriate rows of $R$ using its local weight bits as in Section 8. The compressed diagonal blocks retain their rank and the earlier-interval zeros persist. One $`\ell`$-bit word per interval therefore supplies every syndrome. Solve the block system with free coordinates zero for a linear right inverse. The gate cost for the common $R$ and all local calculations is $`\mathrm{polylog}\,d`$. One pooled lookup contains $(1+o(1))d$ bits, including interval seeds. The leading gate count remains $`d/\log_{2}d`$. All compilation steps are now deterministic and polynomial in $2^{n}$.

The archived compiler emits signed two-input gates for any prescribed syndrome. Five test systems gave 282 circuits and 8,580 address checks against the formula above. A second checker evaluated another 72 gate lists one address at a time and verified the original parities and additivity of the right inverse.

<a id="supplement-06"></a>

### 10.6  The exact size of the eight-data multiplexer

[Standalone Markdown edition](../../../research/reports/Exact-size-of-the-eight-data-multiplexer.md)



*The later [one-fixed-datum result](../../../research/reports/Exact-size-with-one-multiplexer-datum-fixed.md) settles the seven-free case recorded as open in Section 6 of this report.*

#### Contents

- [1. The circuit model and the minimum](#supplement-06-section-1)
- [2. What survives when data are fixed?](#supplement-06-section-2)
- [3. Forced wiring near a data input](#supplement-06-section-3)
- [4. Enumerating the two remaining groups](#supplement-06-section-4)
- [5. Restoring a missing datum](#supplement-06-section-5)
- [6. Reproduce the result](#supplement-06-section-6)

<a id="supplement-06-section-1"></a>

#### 1. The circuit model and the minimum

Three selector bits give an address $i$ from 0 to 7. The circuit receives eight independent data bits $`x_{0}`$ through $`x_{7}`$ and must output $`x_{i}`$. A binary tree of seven two-way switches does this in 21 gates. Can sharing signals across switches save one gate?

**Exactly 21 gates are necessary and sufficient.** Count fan-in-two AND and OR gates. Allow free wire inversions, constants, and arbitrary fan-out. In particular, the lower bound covers circuits in which the same intermediate result feeds several gates.

##### 1.1 The 21-gate circuit

One two-way switch computes $(\neg a \land u) \lor (a \land v)$ with three gates. Switch among four pairs using the low address bit, between the resulting pairs using the middle bit, and between the last two values using the high bit. This uses $4\cdot 3+2\cdot 3+3=21$. The replay also checks a second construction that shares four address minterms. Each agrees with the target on all 2,048 input rows.

##### 1.2 Why 20 fails

Fixing any one datum leaves a function requiring at least 18 gates. Fixing any two leaves a function requiring at least 16. In a putative 20-gate circuit these floors force a specific local wiring around every datum. After contracting that wiring, the only surviving candidates have two groups of three active data and a six-gate network on their signals.

The exhaustive catalogue contains 1,200 such wirings. For each one, changing a missing datum has to toggle all 64 rows at its selected address and no others. Two implementations check the permitted interventions. None of the 1,200 wirings can even restore one missing input in the required way.

The proof combines gate elimination with finite case enumeration. The archive includes the structural arguments, source code, all 1,200 records, expected counts and upper-bound controls. The last section gives commands for a short audit and for full regeneration.

<a id="supplement-06-section-2"></a>

#### 2. What survives when data are fixed?

A cofactor fixes some data inputs to zero or one while all three selector bits remain free. The required lower bounds must hold for every choice of fixed addresses and values. Normalize the circuit to AND gates with possibly inverted inputs and output. Remove gates that make a constant or a signed copy of an available wire.

| Free data | Lower bound for every cofactor | Role in the proof |
| --- | --- | --- |
| Five | 13 | Forces the shape of a possible 15-gate six-data circuit. |
| Six | 16 | Forces a neutral private successor after a paired reader. |
| Seven | 18 | Forces a private reader and successor for each datum. |
| Eight | 20 before this last exclusion | The final argument excludes equality at 20. |

##### 2.1 Computing the starting bounds

With two free data there are five input variables. Enumerate signed AND circuits through eight gates, allowing all target input permutations, input signs and output signs. The eight-gate layer has 1,200,765 live wirings and 486,356,960 final evaluations. The catalogue supplies the leaves of a deletion recurrence.

If a free datum has multiple direct readers, force its last reader in a topological ordering to a constant. All its readers simplify, and a consumer of its last reader simplifies too. This saves at least three gates. If each datum has one reader, any proper set $R$ of readers can be forced at its absorbing settings with a saving of at least $2\vert R\vert$ gates. Each reader has a path to the output avoiding the others. Pass a token down such paths. One arriving constant deletes the receiving gate. When two tokens meet, the receiving gate becomes constant and one token continues. The nonconstant output prevents two tokens from terminating there.

For other settings, fix the absorbing matches first, then save at least the one reader for each remaining fixed datum. The recurrence gives initial floors of 13, 15 and 17 for five, six and seven free data. Finite signed-circuit exclusions raise the latter two to 16 and 18. The archive also supplies tight witnesses. Fixing data 0, 2 and 7 to 1, 1 and 0 admits 13 gates. Fixing opposite data 3 and 4 to 1 and 0 admits 16. Adjacent data 6 and 7 fixed to zero also admit 16.

<a id="supplement-06-section-3"></a>

#### 3. Forced wiring near a data input

Assume a $`20`$-gate circuit exists. The $\ge 18$ seven-data floor rules out a multiply read datum. The eight distinct reader gates have the form $`G_{i}=y_{i} \land W_{i}`$, with $`y_{i}=x_{i} \oplus d_{i}`$ and $`d_{i}`$ the setting forcing $`G_{i}`$ to zero. Each reader has an output path avoiding all other readers because its datum remains selectable when they are all forced to zero.

Forcing one reader can remove at most two gates. Its output has exactly one successor, reading $`\neg G_{i}`$. Two successors would both simplify. A positive occurrence of $`G_{i}`$ would make the successor constant and simplify one further gate. The restricted output must still select seven data.

If two readers meet, the shared gate computes $`B=\neg G_{i} \land \neg G_{j}`$. Forcing both readers removes three gates inside the pair. The $\ge 16$ six-data floor allows at most one further gate to disappear. Consequently the pair also has one successor, reading $B$ positively. Every other group input remains selectable.

##### 3.1 Contract closed groups and expose bigger groups

Follow the original gate order. A singleton or pair meeting an independent carrier closes at the receiving gate. Its effect is to clamp the carrier when a guarded group member activates. If two ongoing groups meet, merge them. Stop growing a group when it first reaches size three or four. No interior group wire is accessible from outside the group. A closed group of $r$ data accounts for $2r$ gates. A stopped group accounts for $2r-1$.

At the setting $y=0$, closed groups pass their carrier and stopped groups have zero activation. With $k$ stopped groups this leaves $4+k$ raw gates. With $k=0$ or 1, enumerate every signed selector network and possible output, including wires used only as guards. A changed datum clamps one wire at a nonempty subset of its receiving sockets. Two changed data can require a nested pair of clamps, and either guard can read the other clamp when its physical wire permits. All 28 two-datum tests must pass together.

The zero-group branch covers 300,350 normalized selector circuits. The one-group branch covers 16,991,332. Neither has any surviving placement. Two stopped groups are required.

<a id="supplement-06-section-4"></a>

#### 4. Enumerating the two remaining groups

Let the two stopped groups have sizes a and $b$ in {3,4}. Set the other $r=8-a-b$ data to their absorbing bits. Their closed groups remove $2r$ gates. The resulting circuit meets the known lower bound of $20-2r$. The two remaining groups account for $(2a-1)+(2b-1)$ gates. Subtracting leaves exactly six raw gates in all three cases.

Their formal inputs are the selectors and the two group activations $X$ and $Y$. The first group’s guards can depend only on the selectors and raw wires independent of both flags. The second group’s guards may also depend on the first flag. A raw gate that is constant or a signed copy of an earlier wire on these five independent formal inputs could be deleted in the original restricted circuit, contradicting its lower bound. Gates used only to supply guards remain in the enumeration.

Signed gates are normalized by naming primary inputs in order of first appearance and flipping each first sign to positive. All assignments of selector and flag roles and both flag phases are tried. Among gate orders take one with lexicographically least available unsigned fanin pairs. The search includes every output root and both chronological group orders. The five-input leaf census and deletion recurrence allow 134 baseline tables after all data have been set to their absorbing bits.

At baseline, the output change on toggling one flag, intersected with the signed guard’s true addresses, must be the singleton for its datum. For each compatible disjoint choice of address groups check cross-group pairs, then evaluate every surviving assignment on the complete restricted truth table.

| Group sizes | Address splits passing singleton tests | Wirings passing full evaluation |
| --- | --- | --- |
| 3 and 3 | 44,148 | 1,200 |
| 3 and 4 | 2,048 | 0 |
| 4 and 4 | 256 | 0 |

Across these three cases the run visits 313,693 unsigned topologies, 12,468,915 signed networks and 709,691,292 flag and root trials. The 1,200 records retain all raw edges and all guard identities. Several records may describe equivalent circuits. The exclusion uses coverage of the candidate wirings.

<a id="supplement-06-section-5"></a>

#### 5. Restoring a missing datum

Consider a surviving 16-gate circuit with two triples. Mark the twelve input sockets of the six raw gates, the six individual guard sockets and the final output socket. The available physical wires are the three selectors, the two triple flags, the six raw outputs and a constant. Each reader and each intermediate two-data merge inside a triple has its unique successor within that triple.

Toggle one missing datum while the other stays at its absorbing value. If the missing data belong to one closed pair, the pair activates under just the toggled datum’s guard. If they belong to separate closed groups, the inactive group passes its signed carrier. In either case the intervention clamps one physical wire $v$ to a bit $t$, on a nonempty subset $S$ of its outgoing sockets, when a signed available guard $W$ is true.

To see why this list is complete, trace each branch after the original closing gate through the bypassed inactive operations. It ends at a raw input, a surviving guard or the output. A branch reaching an inactive guard has no effect. The changing datum’s own guard precedes its reader. After the bypasses it is a signed available wire. It cannot tap the private interior of a surviving triple or directly reread an existing datum.

Let $`I_{S}`$ be the change in the output table if the signal is inverted at exactly $S$. The change from a conditional clamp is

```math
I_{S} \land (v \oplus t) \land W.
```

At the missing address this must be one for every assignment of the six free data. At every other address it must be zero.

The checker tries every eligible $v$ and nonempty $S$, both $t$, and both signs of every available $W$. Admitting guards regardless of their raw order includes every legal guard. For each intervention it evaluates all 512 rows. All 1,200 records have zero individually restorable addresses. A separately implemented $`C`$# test also rules out simultaneous restoration for every record. Both implementations accept restoration of addresses 3 and 7 in the positive 21-gate control.

This eliminates the 3-and-3 case and completes the lower bound. The output identity compares full truth tables. Checking it only at the all-absorbing data assignment would leave candidates that a remaining free datum can distinguish.

<a id="supplement-06-section-6"></a>

#### 6. Reproduce the result

##### 6.1 Short audit with Python alone

Unpack the companion archive. From its root run `python -B multiplexer/mux-restore-singletons.py multiplexer/cofactors.bin`. It reads the catalogue as 1,200 records of 27 bytes, checks the selected data and fixed addresses for every record, and evaluates the socket tests. The reported distribution is [(0, 1200)]. Run the same checker with **known21** as its only argument to get the two restorable addresses [3, 7].

##### 6.2 Regenerate the catalogue from gate lists

Run `python -B multiplexer/verify_exact.py`. This compiles the supplied $`C`$# code, rebuilds the five-input leaves and deletion profiles, replays the 19-gate and seven-data exclusions, proves the six-data floor, and runs the full 20-gate exclusion. It compares the final catalogue byte for byte and runs the acceptance controls. The longer run needs the .NET Framework $`C`$# compiler on Windows or mcs with Mono.

The source archive includes the full structural proofs in `multiplexer/mux-exact-proof.md` and the three prerequisite proofs beside it. Retaining the wiring identities in each record matters here. Two circuits with the same output may expose different wires when a missing datum is restored.

With just one datum fixed the exact value is still 18 or 19. A separate optional census rules out all 18-gate candidates having zero or one pair of data readers with a common successor. The remaining cases have two or three such pairs. The archive includes this proof and its separate replay.

##### 6.3 Consequence for larger powers of two

Let $C(D)$ denote the minimum size of the same multiplexer model on $D$ data. In a circuit on $2D$ data, freeze the $D$ entries in one half one at a time. At each step force a last direct reader to a constant. At least that reader and a consumer disappear, or at least two direct readers disappear. Until these restrictions finish the other half has a selectable datum. The high selector is still essential and fixing it to the live half saves at least one more gate. The resulting function on the remaining inputs is the $`D`$-data multiplexer.

Thus $C(2D) \ge C(D)+2D+1$. Starting with $C(8)=21$ and summing gives

```math
C(D) \ge 2D+\log_{2}D+2
```

for every power of two $D\ge 8$. At $D=16$ the resulting lower bound is 38.

The exact count here concerns eight data and three selector inputs in the signed AND$`/`$OR model. Table 1 of Carmosino, Dang and Jackman gives context for asymptotic multiplexer bounds. [STACS 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2026.23).

<a id="supplement-07"></a>

### 10.7  The eight-data multiplexer with one datum fixed

[Standalone Markdown edition](../../../research/reports/Exact-size-with-one-multiplexer-datum-fixed.md)



#### Contents

- [1. The model and the nineteen-gate theorem](#supplement-07-section-1)
- [2. Finding a pair that loses five gates](#supplement-07-section-2)
- [3. Only two kinds of restoration remain](#supplement-07-section-3)
- [4. The circuits that can remain](#supplement-07-section-4)
- [5. Full truth tables rule out restoration](#supplement-07-section-5)
- [6. Which four-data cofactors cost ten?](supplements-06.md#supplement-07-section-6)
- [7. Which five-data cofactors cost thirteen?](supplements-06.md#supplement-07-section-7)
- [8. The complete five- and six-free spectrum](supplements-06.md#supplement-07-section-8)

<a id="supplement-07-section-1"></a>

#### 1. The model and the nineteen-gate theorem

Three selector bits specify an address from 0 to 7. At seven of those addresses, the circuit must return an independent data bit. At the eighth, it must return a prescribed constant. How much does fixing that one input save?

**Every one of the sixteen restrictions has exact circuit size 19.** Gates are binary AND or OR. Wire negations and constants are free, and a wire may feed any number of gates. The full eight-data multiplexer has exact size 21.

##### 1.1 The circuit attaining 19

A normal two-way switch uses three gates to choose between $u$ and $v$ under selector $a$. When $u$ is fixed at zero its output is $a \land v$. When $u$ is fixed at one its output is $\neg a \lor v$. Fixing the other input exchanges the selector phases. The bottom switch containing the fixed datum therefore takes one gate, and the other six switches take three each. The construction checks on all 1,024 rows for every fixed address and value.

Flipping address bits can move the fixed datum to any of the eight addresses. Complementing the output and all data exchanges the two fixed values. These changes cost no gates, so all sixteen restrictions have the same minimum size.

##### 1.2 Why an eighteen-gate circuit would be different

Fixing data to the values that force their first gates to zero saves gates downstream. In an eighteen-gate candidate, every free datum would have just one direct reader and that reader would have just one successor. The first step finds two data whose readers merge and whose joint removal must save five gates. That would leave an optimal thirteen-gate circuit on five free data.

The last step works backwards. Keep the wires of every possible four- and five-data circuit that can remain, then try to reinsert the deleted gates. None of the 309 five-data circuits can regain both missing addresses. A separate check on 72 four-data circuits covers the possibility that the five-data circuit has a less regular wire pattern.

<a id="supplement-07-section-2"></a>

#### 2. Finding a pair that loses five gates

Represent gates as ANDs with signed inputs and output. The direct reader of datum $i$ is $`G_{i} = y_{i} \land W_{i}`$, where $`y_{i} = x_{i} \oplus d_{i}`$ and $`d_{i}`$ is the absorbing value. Every six-free cofactor needs 16 gates. Multiple readers, multiple successors of $`G_{i}`$, or a positive reading of $`G_{i}`$ would allow its removal to save at least three. Hence its unique successor reads $`\neg G_{i}`$. Distinct data have distinct direct readers because all are independently selectable.

##### 2.1 Collect the private reader wires

A group exposes the conjunction $B$ of its members’ negated readers. When $B$ has only one successor and is read positively there, two groups can merge at that gate. If there is just one group, it closes by multiplying the other signed input by $B$. Stop a group when its inhibitor $B$ is used more than once or is read negatively by its unique successor. Its internal wires then have no outside uses.

A closed group can be reassociated into a sequence of singleton operations at the same cost. Each stopped group can use one pair of direct readers followed by singletons. Therefore zero or one stopped groups would give a circuit with at most one common-reader pair. With all data absorbing, those cases have four or five raw selector gates. Exact reconstruction leaves zero witnesses among 300,350 and 16,991,332 normalized cores, respectively.

##### 2.2 Exclude groups of three or more

At least two groups stop. If each contains three or more data, the sizes must be 3 and 3 with one closed singleton, or 3 and 4. Absorb the optional singleton. Both patterns have six raw gates on the selectors and two activity flags. The 1,088 admissible seven-free baseline and address-mask pairs project to 142 distinct baseline vectors.

Of the 134 vectors in the earlier full-multiplexer proof, none yielded a $`3`$-and-4 circuit. Their 1,200 triple-pair wirings could not restore even one missing datum. The eight additional vectors give 16 preliminary triple-pair splits and zero completed wirings. A stopped group must therefore contain exactly two data. Its activation $`A = G_{i} \lor G_{j}`$ costs three gates, and absorbing it removes at least two more.

<a id="supplement-07-section-3"></a>

#### 3. Only two kinds of restoration remain

Five-free cofactors need at least 13 gates. Fixing the two members of the stopped pair in an 18-gate candidate must remove exactly five gates. Three form the activation A. The other two gates connect it to the rest of the circuit. The same accounting applies later to a single reader when one datum and three gates disappear.

| Pattern | Effect when the activation is one |
| --- | --- |
| Two branches | Two gates each read $\neg A$. They clamp two possibly different wires on their respective outgoing sockets. |
| One branch | An AND $K = A \land U$ is followed by a gate reading $\neg K$. This clamps one carrier under the additional signed guard $U$. |

##### 3.1 Why these cases cover every use of A

If A has more than one successor, it can have only two. If one reads A positively it becomes constant when $A = 0$. Its only possible consumer is the other deleted gate, which must then combine signed versions of A and $A \land U$. The result simplifies to a constant, an existing signed wire, or a single AND of A and $\neg U$. A gate was already redundant. Both successors therefore read $\neg A$ and pass their other inputs at baseline.

If the stopped activation has one successor, that gate reads A positively and becomes zero. It has exactly one successor, which reads its negation. Otherwise an extra gate would disappear or the restricted output would be constant. The second gate passes its signed carrier at baseline.

##### 3.2 Allow fan-out and nested uses

Mark a socket for each input of a retained gate and for the final output. Bypassing a neutral gate traces its affected sockets back to a physical wire. When one of two clamping gates originally takes the other as its carrier, assign each socket to the last clamp on its path. The resulting sets are disjoint. Both clamps have fixed outputs when $A$ is one and pass their carriers when $A$ is zero, so this assignment preserves the truth table. An earlier gate with no independent socket would itself be redundant.

<a id="supplement-07-section-4"></a>

#### 4. The circuits that can remain

Each of the remaining five data still has a unique direct reader. If its original reader disappears, it must pass the data literal because the datum remains selectable. Its former unique successor then reads that literal. In the one-branch case the first exterior gate becomes constant, so only the second could pass a surviving datum. Its successor persists.

In the two-branch case, losing both a reader $G$ and its original successor $H$ would give $G = y \land \neg A$ and $H = \neg G \land \neg A$. Then $H = \neg y \land \neg A$ and the original $G$ could have been removed. This leaves a unique direct reader in every case.

##### 4.1 Reduce an irregular five-data reader once more

Call a reader regular when it has exactly one successor, which reads its negation. If a reader in the five-free circuit is irregular, absorbing it saves its own gate and at least two exterior gates. The four-free floor is ten, so exactly three disappear. The same two exterior patterns apply. Every ten-gate four-free circuit has regular readers because a three-free cofactor needs at least eight gates.

##### 4.2 Enumerate all regular possibilities

With $k$ pairs of direct readers sharing a successor, the four-free circuits leave $2+k$ raw selector gates and the five-free circuits leave $3+k$. Each candidate records all connections, including wire identities used by guards. The exact reconstruction checks which output sockets each conditional clamp reaches, enumerates the nesting order of coincident cuts, and checks guard dependencies and acyclicity before evaluating the full truth table.

| Free data | Required size | Zero pairs | One pair | Two pairs | Records |
| --- | --- | --- | --- | --- | --- |
| Four | 10 | 24 | 24 | 24 | 72 |
| Five | 13 | 200 | 77 | 32 | 309 |

The two-pair search can assign the zero-source sockets to the two distinct activity flags before reconstructing the guards. A gate fed an actual literal constant in a minimum circuit would have simplified. All physical zero occurrences in the contracted selector circuit therefore arise from a flag, and the flags partition those sockets. The size counts retain gate identities even when two circuits agree as functions.

<a id="supplement-07-section-5"></a>

#### 5. Full truth tables rule out restoration

For a proposed wire and a nonempty set of receiving sockets, temporarily clamp that signal to either bit. For a two-branch restoration make both clamps at once. Let $\Delta$ be the bitwise change in the cofactor output table over every selector and data assignment.

To restore address $i$, $`\Delta\land W_i`$ must equal its entire address slab. In the one-branch pattern, intersect $\Delta$ with the additional guard $U$ first. A slab contains every assignment of the existing data at address $i$ and no row at another address.

A stopped pair has two member guards. Each one must isolate its own missing address under the same clamp choices and the same common guard. Both guards are earlier than the activity signal they create. Trace their original wires through the bypassed gates to enumerate every possible signed cofactor wire. Existing data primaries and constants are admitted.

| Cofactor circuits | Addresses to restore | One-branch tests | Two-branch tests | Hits |
| --- | --- | --- | --- | --- |
| 72 four-free | 1 | 6,288 | 13,854 | 0 |
| 309 five-free | 2 | 35,362 | 67,436 | 0 |

These counts include interventions that pass the preliminary requirement that every row of at least the requisite number of address slabs changes. The one-branch column then counts choices of common guard. A native checker and an independent Python implementation using integer truth tables obtain identical results. Both patterns have positive controls for adding one and two data.

The first zero rules out an irregular reader in the five-free remainder. The second shows that a regular five-free remainder cannot regain the stopped pair. Every eighteen-gate candidate required such a pair, completing the lower bound. An independent ordinary-gate evaluator also checks the 381 recorded cofactor circuits on 88,320 input rows.

The result also recovers the 21-gate lower bound for the unrestricted eight-data function. Fix a datum at the absorbing setting of its last direct reader. At least that reader and a consumer disappear. The remaining circuit must contain at least 19 gates.
