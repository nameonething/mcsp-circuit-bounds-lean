# Selecting a full-budget quadratic extractor key

The two-field bit in §6.11 of the supplied monograph admits a deterministic key search with the **same field, evaluator, support threshold and degree**. The search uses conditional expectations, elementary polynomial arithmetic and a balanced partition of monomial evaluations. The partition also proves that the original random key gives each color at least one third of every sufficiently large variety with overwhelmingly high probability.

Write \(K=\lceil(102n+50)/50\rceil\), \(L=3(n+1)K\), \(R=16(L+2)\), \(s=8R\), \(k=\lfloor\log_2(s/2)\rfloor\) and \(d=\lceil k/2\rceil\). Take \(F=\mathbb F_{2^m}\) in the monograph's specified polynomial basis, with \(m\) the least \(2\cdot3^j\) at least \(n+R\). A rank-two equation is \(a(x)b(x)+c(x)=0\) for affine binary forms \(a,b,c\). Lists of length at most \(K\), padded with zero equations, have at most \(2^L\) descriptions. The nonvacuous range is \(s\le2^n\). The monograph uses the zero bit otherwise.

For \(x\in\mathbb F_2^n\), let

\[
 \psi_x(Z)=\sum_{\substack{S\subseteq\operatorname{supp}x\\ |S|\le d}}Z^{\sum_{i\in S}2^i}.
\]

The output at \(x\) for key \((\alpha,\beta)\) is the binary dot product of \(\beta\) with the coordinates of \(\psi_x(\alpha)\). Each \(\psi_x\) has degree less than \(2^n\). The monograph's elementary symmetric-function evaluator costs \(O(nd)\) field operations per point. All logarithms below are binary. Put \(H_2(u)=-u\log u-(1-u)\log(1-u)\).

## A regular cover by independent batches

Let \(V\) be any set of \(v\ge s\) distinct cube points and \(1\le t\le R\). There is a polynomial-time algorithm in \(2^n\) that produces \(v\) batches of \(t\) distinct points in \(V\). Every batch has linearly independent polynomials \(\psi_x(Z)\) over \(\mathbb F_2\). Every point appears in exactly \(t\) batches.

To prove this, for \(T\subseteq V\) let \(r(T)\) be its degree-\(d\) monomial evaluation rank, equal to the rank of its formal polynomials. If \(|T|\ge2^k\), then \(r(T)\ge\sum_{j\le d}\binom{k}{j}\ge2^{k-1}\ge R\). Here and below the binomial sum includes the constant. For \(0<|T|<2^k\), put \(h=\lfloor\log |T|\rfloor\). The same bound on \(2^h\) selected points gives \(r(T)\ge2^{h-1}\ge |T|/4\), using \(d\ge\lceil h/2\rceil\). At \(|T|=1\) the rank is one. Consequently

\[
     |T|t\le v\min\{t,r(T)\}. \tag{1}
\]

Indeed this is immediate for \(r(T)\ge t\), and otherwise \(v\ge4t\) and \(r(T)\ge|T|/4\). The underlying Hilbert-function inequality is Corollary 4 of [Golovnev, Guo, Hatami, Nagargoje and Yan](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.41).

Make \(t\) parallel copies of each evaluation row and truncate this linear matroid to rank \(t\). Every subset of copies supported on \(T\) has at most \(t|T|\) elements and rank \(\min(t,r(T))\). By (1), Edmonds' matroid partition algorithm partitions all copies into \(v\) independent classes. Their total size is \(vt\), so each class has exactly \(t\) elements, with no repeated point. Independence queries are ordinary binary row elimination together with the size cutoff. The number of queries is polynomial in the ground-set size and number of classes. All \(v\le2^n\) points and their evaluation vectors can be computed in \(2^{O(n)}\) time per system. [Edmonds, Minimum Partition of a Matroid into Independent Subsets](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf)

If every batch has fraction at least \(\rho\) of each color, summing the counts gives fraction at least \(\rho\) in \(V\), with no loss. In particular, the partition covers small exceptional subsets at exactly the same frequency as all other points.

### The exact support needed for this cover

For \(j\le2^n\), write \(C_d(j)=|\{0\le i<j:\operatorname{wt}(i)\le d\}|\), using the binary expansion of \(i\). The full statement of the same Hilbert-function corollary says that \(C_d(j)\) is exactly the minimum rank of a \(j\)-point set. An initial segment of binary integers attains it. For \(1\le t\le R\) define

\[
 u=\min\{j:C_d(j)\ge t\},\qquad
 S_d(t)=\max\left\{u,\max_{1\le j<u}
               \left\lceil\frac{tj}{C_d(j)}\right\rceil\right\}. \tag{7}
\]

Take the inner maximum as zero when \(u=1\). For *every* \(v\ge S_d(t)\), inequality (1) follows for all subsets of any \(v\)-point set. The same partition gives \(v\) independent \(t\)-point batches with every point used \(t\) times. Conversely, if \(v<u\), some \(v\)-point set has rank below \(t\). If \(u\le v<S_d(t)\), choose \(j<u\) witnessing (7), and extend a minimum-rank \(j\)-point set \(T\) to \(v\) points. Every independent batch meets \(T\) in at most \(C_d(j)\) points, while a regular cover would require average intersection \(tj/v>C_d(j)\). This even rules out fractional mixtures with equal inclusion probabilities. Thus (7) is sharp for regular independent covers of arbitrary sets. The necessity statement concerns this proof method on arbitrary sets.

In the original parameters, \(S_d(t)\le2t\). Let \(q=\lceil\log_2(2t)\rceil\). We have \(q\le k\le2d\), since \(2t\le2R\le2^k\). For \(j\le2^q\), the lexicographic initial segment of length \(j\) lies in the \(q\)-cube. A uniform point conditioned to belong to this segment has probability at least \(1/2\) of weight through \(d\). Indeed, the segment and the weight event are both decreasing coordinatewise, and the full \(q\)-cube has at least half its points at weight through \(d\). Nonnegative correlation of two decreasing events on the cube follows by induction on the number of bits. Condition on the final bit and apply induction within each slice, then use the nonnegative product of the differences of the two conditional event probabilities. It follows that \(C_d(j)\ge j/2\) for \(j\le2t\), proving the advertised bound.

All probability and selection statements below hold at **support \(S_d(t)\)** using their respective batch sizes. For \(n=24\) the exact thresholds are small enough to compute by a short integer scan.

| Guarantee on each color at \(n=24,d=9\) | Batch size \(t\) | First rank-\(t\) size \(u\) | Exact cover threshold \(S_d(t)\) |
| --- | ---: | ---: | ---: |
| Deterministic key, at least \(1/16\) | 5,698 | 5,799 | **5,811** |
| Deterministic key, at least \(1/3\) | 46,216 | 56,378 | **56,388** |
| Uniform random key, at least \(1/3\), failure \(<2^{-1128}\) | 60,032 | 76,296 | **77,687** |

The monograph states support 480,256 at this arity for the same degree, field and keys. Formula (7) uses \(O(t)\) integer operations under \(u\le2t\). It only uses the listed monomials' degree and the chosen batch size.

## Stronger counts from the same random key

Use the regular cover with \(t=R\) separately for every large system. There are at most \(2^{L+n}\) batches in total, counting repeated descriptions. For any fixed \(R\)-bit pattern on one batch, each nontrivial parity of its bits has bias \(<2^{n-m}\le2^{-R}\). Indeed, uniform \(\beta\) kills the signed average unless a nonzero formal binary combination of the \(\psi_x\) vanishes at \(\alpha\). Such a combination has fewer than \(2^n\) roots. Fourier expansion of the point indicator gives probability at most \(2^{-R}+2^{n-m}\le2^{1-R}\) for the fixed pattern. If \(0<\rho<1/2\), at most \(2^{1+H_2(\rho)R}\) patterns have fewer than \(\rho R\) bits of either color. The union bound therefore gives

\[
  \Pr[\ \exists V,\ |V|\ge s,\ 
       \min_i |V\cap h^{-1}(i)|<\rho|V|\ ]
       \ \le\ 2^{L+n+2-(1-H_2(\rho))R}. \tag{2}
\]

For the original \(R=16(L+2)\), every fixed \(H_2(\rho)<15/16\) gives failure \(2^{-\Omega_\rho(L)}\) for sufficiently large \(n\). In particular \(\rho=1/3\) is allowed, and (2) is already less than one throughout the nonvacuous weighted range. At \(n=24\), \(L=3750\), \(R=60032\), \(s=480256\) and the failure bound for \(1/3\) is less than \(2^{-1128}\). It is less than \(2^{-36007}\) for \(1/16\).

One can retune \(R\), keeping \(s=8R\), \(m\ge n+R\) and the same formulas. Each color then occupies at least \(1/2-\epsilon\) on every large \(V\), with failure at most \(2^{-\lambda}\), when \(R\ge(L+n+\lambda+2)/(1-H_2(1/2-\epsilon))\), rounded up. The denominator has order \(\epsilon^2\). This gives support and key length \(O(\epsilon^{-2}(L+n+\lambda))\). Its Boolean degree is at most \(\frac12\log s+O(1)\). The finite cases with \(s>2^n\) are vacuous.

## Deterministic selection inside the original key family

Let \(t\le R\) satisfy

\[
   (1-H_2(\rho))t \ge L+n+2,\qquad L+2n+t\le m. \tag{3}
\]

There is a deterministic algorithm that returns an original-family key with minority at least \(\rho|V|\) on every rank-two \(V\) of size at least \(s\). It uses \(2^{L+t+O(n)}\) bit operations and \(2^{O(n)}\) workspace for the weighted parameters, including a binary field description. All combinatorial choices can use fixed lexical tie-breaking. Condition (3) holds at \(\rho=1/16\) and \(1/3\) if \(t=\lceil(L+n+2)/(1-H_2(\rho))\rceil\), throughout the nonvacuous weighted range. To compute \(t\), one can use a fixed rational slightly above the reciprocal instead; the formulas below state the sharper asymptotic bound via the computable binary entropy.

**Choosing \(\alpha\).** For every batch, form each of its \(2^t-1\) nonzero binary linear combinations \(g(Z)\). All these polynomials are nonzero and have degree less than \(2^n\). Let \(N(\alpha)\) count the combinations vanishing at \(\alpha\), with all multiplicities. A uniform \(\alpha\) satisfies

\[
   {\mathbb E}N(\alpha)<2^{L+n}2^t2^{n-m}\le1. \tag{4}
\]

Fix the \(m\) coordinates of \(\alpha\) successively, each time choosing the half of the current affine subspace with the smaller exact sum of \(N(\alpha)\). The halves have equal cardinality, so conditional expectation cannot increase. The final \(N(\alpha)\) is a nonnegative integer below one. For this \(\alpha\), the vectors \(\psi_x(\alpha)\) have dimension \(t\) in every batch.

Here is an elementary exact oracle for a branch comparison. For a candidate prefix, the possible values of \(\alpha\) form \(A=a+U\), a translate of a known binary linear space in \(F\). The number of distinct roots of \(g\) in \(A\) is

\[
   \deg\gcd\bigl(g(Z),\,S_U(Z)+S_U(a)\bigr),\qquad
   S_U(Z)=\prod_{u\in U}(Z-u). \tag{5}
\]

Nonzero constant \(g\) contributes zero. The second polynomial is squarefree and has exactly \(A\) as its roots. For an ordered basis of \(U\), begin with \(S_{\{0\}}(Z)=Z\). When the next vector is \(w\), update

\[
   S_{U+\langle w\rangle}(Z)=S_U(Z)^2+S_U(w)S_U(Z). \tag{6}
\]

Indeed, the two cosets contribute \(S_U(Z)S_U(Z-w)\), and induction gives that \(S_U\) is additive. For (5), keep (6) only modulo \(g\) while separately maintaining the scalar evaluations at \(a\) and every future basis vector by the same recurrence. Euclidean GCD and schoolbook polynomial arithmetic cost \(2^{O(n)}\operatorname{poly}(m)\) bit operations per combination even when \(\dim U\) is of order \(n^2\).

**Choosing \(\beta\).** Conditional on the resulting \(\alpha\), uniform \(\beta\) gives the exactly uniform pattern on each batch. The initial expected number of batches with fewer than \(\rho t\) entries of a color is at most \(2^{L+n+1-(1-H_2(\rho))t}<1\) by (3). Given a prefix fixing some bits of \(\beta\), iterate through the bad patterns of every batch. For each pattern, solve the remaining linear equations in the unset bits. An inconsistent system contributes zero. A consistent one of rank \(j\) contributes conditional probability \(2^{-j}\). Choose whichever next bit has the smaller sum. With all bits fixed, the number of failing batches is zero. The regular cover then gives the stated relative share.

The number of procedures (5) per prefix is less than \(2^{L+n+t}\); the number of bad patterns per batch in the second stage is at most \(2^{1+H_2(\rho)t}\). Per system one may recompute its regular cover on every prefix, process all batches in sequence and discard it before visiting the next system. Counters have polynomial bit length. This proves the stated time and space. At fixed \(\rho\) for which (3) holds, the leading exponent in units of \(L\) is

\[
     1+(1-H_2(\rho))^{-1}+o(1).
\]

It is below \(2.510\) for \(\rho=1/16\), and below \(13.240\) for \(\rho=1/3\). A direct enumeration of the monograph's key domain includes \(2^{2m}\) pairs, where \(2m\ge32(L+2)+2n\). The new bound still has order \(2^{\Theta(n^2)}\). Uniform polynomial-time choice, or a uniform polynomial-time point evaluator meeting the full target without a key, remains open.

## Vanishing bias with the original quadratic-length key

The original field, key size and degree also suffice for **polynomially vanishing bias** at every fixed superquadratic polynomial support. One key works at all these scales simultaneously, with a uniform polynomial-time point evaluator after preprocessing. In particular, for all sufficiently large \(n\), each color occupies at least \((1-n^{-1/3})|V|/2\) on every weighted rank-two variety of size at least \(n^3\). The stronger estimates below also apply to subexponential support.

For each \(0\le q\le n\), let \(B_q=\sum_{i=0}^{\min(d,q)}\binom qi\), \(j_q=\lfloor\log_2(B_q/L)\rfloor\), and retain scales with \(j_q\ge24\). Write \(B=B_q\), \(j=j_q\) within a fixed scale, and choose

\[
   k'=\lceil 10L/j\rceil,\qquad a=\lfloor4j/9\rfloor.
\]

Except with probability at most

\[
 (n+1)2^{L+n}
 \bigl(2^{-10L/9}+2^{-R+80L/9+8n/9}\bigr), \tag{8}
\]

one original uniform key has

\[
  \left|\frac1{|V|}\sum_{x\in V}(-1)^{h(x)}\right|<2^{-a}
       \quad\text{for every retained }q\text{ and every }|V|\ge2^q . \tag{9}
\]

Here \(V\) ranges over all rank-two systems at the full weighted budget. The bound (8) is \(2^{-\Omega(L)}\) for large \(n\). A deterministic simultaneous selector costs \(2^{O(L)}\) bit operations and \(2^{O(n)}\) working bits. The construction and proof allow \(B\) to exceed the number of field coordinates \(m\).

**Regular cover at each scale.** For \(u\le2^q\), the exact Hilbert bound and positive correlation for the lexicographic prefix in the \(q\)-cube give

\[
   C_d(u)\ge u\,B_q/2^q.
\]

At \(u=2^q\) the bound gives \(B_q\). For \(V\) of size \(v\ge2^q\), every \(T\subseteq V\) therefore has rank at least \(\min(B_q, |T|B_q/v)\), by applying the inequality at \(|T|\) or at \(2^q\). The partition argument with \(B_q\) copies per point gives \(v\) formally independent batches of size \(B_q\), with every point appearing exactly \(B_q\) times. This argument uses the full statement of Corollary 4 at arbitrary sizes.

**Moment bound.** Let \(Z=B^{-1}\sum_{x\in A}(-1)^{h(x)}\) for one such batch \(A\). A nonempty parity of distinct rows has absolute expectation at most \(2^{n-m}\le2^{-R}\) under the original joint key. In the expansion of \(Z^{2k'}\), the tuples in which every row occurs an even number of times number at most \((2k'-1)!!B^{k'}\). Pair the positions and choose one row per pair. All remaining tuples have nonempty odd-multiplicity set. It follows that

\[
   \mathbb E Z^{2k'}\le (2k'/B)^{k'}+2^{-R}. \tag{10}
\]

For \(j\ge24\) we have \(2k'\le L\) in the weighted range (such a scale implies \(n\ge24\)). Since \(B\ge L2^j\) and \(2a\le8j/9\), Markov's inequality bounds \(\Pr(|Z|\ge2^{-a})\) by

\[
 \left(\frac{2k'\,2^{2a}}B\right)^{k'} + 2^{-R+2ak'}
 \le 2^{-10L/9} + 2^{-R+80L/9+8j/9}.
\]

There are at most \(2^{L+n}\) batches per scale, and \(j\le n\). Applying the union bound proves (8). The signed average on \(V\) equals the average of the batch averages by regularity, proving (9).

**Simultaneous deterministic selection.** Use as a nonnegative pessimistic estimator the sum of \((2^a Z)^{2k'}\) over all scales and batches. The calculation proving (8) also bounds its initial expectation by the right-hand side of (8). For large \(n\) this is less than one. Fix first \(\alpha\), then \(\beta\) bit by bit, each time taking the branch with smaller conditional expectation of this same estimator. The final value below one implies (9) for every batch.

To evaluate the estimator efficiently, group the ordered tuples by their odd-multiplicity set \(S\). The number \(w_i(h)\) of length-\(i\) tuples giving a particular set of size \(h\) depends only on \(h\). Start with \(w_0(0)=1\) and all other entries zero. Exposing the last selected row gives

\[
    w_{i+1}(h)=h\,w_i(h-1)+(B-h)\,w_i(h+1),
\]

where out-of-range terms contribute zero. Only \(|S|\le2k'\) occurs, and the recurrence requires only \(0\le h\le i\) at stage \(i\). The character for \(S\) is \((-1)^{\langle\beta,g_S(\alpha)\rangle}\) with \(g_S=\sum_{x\in S}\psi_x\). The empty set contributes one. While \(\beta\) is still uniform and an \(\alpha\)-prefix is fixed, this character's conditional expectation is the fraction of roots of \(g_S\) in that prefix. For \(S\ne\emptyset\) use (5) and (6). Once \(\alpha\) is fixed, the conditional expectation under a \(\beta\)-prefix is zero if any unset coordinate has a nonzero coefficient. Otherwise it is the sign determined by the fixed coordinates.

Since \(B/L<2^{j+1}\) and \(k'\ge10L/j\), the binary logarithm of \(B/(2k')\) is at most \(j+\log_2 j+O(1)\). The number of sets \(S\) to process per batch is at most \((eB/(2k'))^{2k'}=2^{O(L)}\), by the usual binomial bound and \(24\le j\le n\le L\). The denominator contributed by one scale is \(B^{2k'}\), with the root oracle introducing only a common power of two at a given prefix. There are at most \(n+1\) scales and every denominator and their product has polynomial bit length. This permits exact comparisons. Independently recomputing and discarding the cover of each system bounds workspace by \(2^{O(n)}\). The formal batch size never exceeds \(2^n\). The resulting key continues to use \(2m=O(n^2)\) bits.

**Consequences for support.** For \(v\ge n^{2+\eta}\), \(\eta>0\) fixed, take \(q=\lfloor(2+\eta)\log_2 n\rfloor\). The original degree is \(d=\log_2 n+O(1)\). Standard binomial estimates give

\[
  B_q=n^{(2+\eta)H_2(1/(2+\eta))+o(1)} .
\]

The exponent exceeds two, since \(xH_2(1/x)\) equals two at \(x=2\) and has derivative \(\log_2(x/(x-1))>0\). The retained-scale error satisfies \(2^{-a}=O((L/B_q)^{4/9})\). Hence for every

\[
   c<\frac49\bigl((2+\eta)H_2(1/(2+\eta))-2\bigr)
\]

the bias is at most \(n^{-c}\) for all sufficiently large \(n\). At \(\eta=1\) the upper endpoint exceeds \(0.3355>1/3\). If \(v\ge2^{n^\theta}\) for any fixed \(0<\theta<1\), take \(q=\lfloor n^\theta\rfloor\). Now \(\log_2 B_q\ge\log_2\binom qd=\Omega_\theta((\log n)^2)\), giving bias \(2^{-\Omega_\theta((\log n)^2)}\). These are eventual statements. For example, the threshold \(j\ge24\) need not hold in the \(n=24\) finite table above.

With probability \(1-2^{-\Omega(L)}\), the same original key satisfies both (9) and the one-third guarantee of (2) with \(t=R\), by a further union bound. To impose both deterministically, add the indicators of the bad patterns on the smaller \(R\)-point batches to the moment estimator. Each pattern indicator has the exact Fourier expansion \(2^{-R}\sum_{S\subseteq[R]}(-1)^{\langle y,1_S\rangle}\chi_S\). The same prefix root and character computations evaluate it. Even the direct enumeration of patterns and \(S\) uses \(2^{O(R)}=2^{O(L)}\) operations per batch. This combined construction gives a single length-dependent key and retains the same asymptotic preprocessing bounds.

## Exact oracle description for the absolute weighted conclusion

The formal weighted circuit conclusion needs absolute counts \(b\le s\), both polynomial in \(n\), on every \(V\) of size at least \(s\). For a proposed key, failure has the following \(\Sigma_2^{\mathrm P}\) certificate. Guess a padded equation list, \(s\) distinct satisfying rows, a color \(c\), and \(b-1\) potential covering rows; padding repetitions or extraneous rows are allowed. For every \(n\)-bit row \(x\), verify that \(V(x)\land h(x)=c\) implies \(x\) is in the covering list. All tests after the universal quantifier run in polynomial time. When \(b=1\) the covering list is empty. Thus the successful-key predicate belongs to \(\Pi_2^{\mathrm P}\), and asking whether a prefix extends to any successful key belongs to \(\Sigma_3^{\mathrm P}\). Bitwise self-reduction yields a canonical key with polynomially many calls to this oracle. This bound concerns absolute polynomial thresholds. The full relative target used in (2) and (3) compares counts that can be exponential.

## Finite replay

The adjacent checker takes two four-input systems \(x_0x_1=0\) and \(x_2x_3=0\), degree two, \(t=6\), and the field \(F=\mathbb F_{2^{10}}\) given by \(X^{10}+X^3+1\). It verifies all 8,192 subset-density inequalities, four distinct independent six-point batches with regular multiplicities, 4,120 symbolic counts of roots in an affine prefix against direct enumeration, and both sides of all 20 \(\beta\)-branch comparisons using 1,120 counts of individual patterns. The initial means are \(578/1024\) vanishing specializations and \(896/1024\) failing batches, counting the four distinct constraints once each. The chosen key \((928,33)\) gives color counts \((7,5)\) and \((6,6)\). The code also computes (7) for the three \(n=24\) parameter choices and checks the minimum-rank and subset-density predictions on a complete small cube.

For the moment argument it uses twelve formally independent degree-three rows in the same ten-coordinate field, verifies all 20,736 ordered fourth-moment tuples against the parity recurrence, and checks all forty half-prefix sums against exhaustive evaluation on all 1,048,576 keys. This instance exercises the case \(B>m\).
