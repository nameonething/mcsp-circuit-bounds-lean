# Ordinary circuit synthesis from arbitrary parity specifications

All logarithms are binary. An address has $`n`$ bits, the full truth table has $`N=2^n`$ bits, and the circuit basis consists of all binary Boolean gates with free use of constants, signs and previous wires. Let $`A`$ be a binary $`d\times N`$ matrix of rank $`d`$. Each row prescribes one parity of truth-table entries. The synthesis task is to find a circuit whose truth vector $`T`$ satisfies $`AT=b`$.

## The uniform worst-case bound

Fix $`\delta\gt 0`$ and $`B\gt 1+\delta`$. For $`n^{1+\delta}\le d\le n^B`$, every such matrix has

```math
\max_{b\in\mathbb F_2^d}\min_{AT=b} C(T)
      =(1+o(1))\,d/\log d .
```

The error is uniform in the matrix. There is a binary linear right inverse $`b\mapsto T_b`$ for which every output table has the stated upper bound. The addresses, hashes and fields are common to all syndromes of the given matrix. Only the bits of a small memory vary with $`b`$. A deterministic compiler given the explicit measurements takes time polynomial in $`N`$. The leading constant is asymptotic. The small demonstration programs use complete truth-table checks.

## First reduce the address length

Index the columns in binary numerical order and take the greedy independent columns $`p_1\lt \cdots\lt p_d`$. Pick a binary linear hash $`h`$ to $`r\le 2\lceil\log d\rceil+2`$ bits that separates these $`d`$ positions. A random $`r`$-bit projection of multiplication by a nonzero scalar in $`\mathbb F_{2^n}`$ collides on any pair with probability below $`2^{-r}`$. Taking $`2^r\gt d(d-1)/2`$ and testing the scalars finds a suitable hash in polynomial time in $`N`$. If the target length exceeds $`n`$, use the identity.

Work first over $`K=\mathbb F_{2^m}`$ with $`2^m\gt 2nd`$. For weights $`t_1,\dots,t_n`$, write $`u(x)=\prod_{i:x_i=1}t_i`$. In the column indexed by $`y`$ of the folded matrix put

```math
C_{\cdot y}=\sum_{h(x)=y} A_{\cdot x}\,u(x).
```

The determinant on columns $`h(p_1),\dots,h(p_d)`$, in that order, is a nonzero polynomial in the weights. Substitute $`t_i=Z^{2^{i-1}}`$. A term in Cauchy–Binet can now survive only on an independent set of $`d`$ columns occupying the $`d`$ buckets bijectively, and its power of $`Z`$ is the sum of those column indices. If an arbitrary basis has indices $`q_1\lt \cdots\lt q_d`$, then $`p_i\le q_i`$ for every $`i`$. Equality of the two sums forces equality at every position. Thus the unique lowest monomial comes from the greedy basis and has coefficient one. Before the substitution the total degree is at most $`nd`$. Random independent weights in $`K`$ therefore succeed with probability at least $`1-nd/|K|`$.

To choose the weights deterministically, maintain a nonzero univariate minor by using $`Z^{2^{i-1}}`$ on the still-unfixed coordinates. At the next coordinate, temporarily replace its power by an indeterminate $`X`$. The minor is nonzero and its degree in $`X`$ is at most $`d`$. Some $`c\in K`$ preserves a nonzero polynomial in $`Z`$ on setting $`X=c`$. Test the candidates by polynomial arithmetic, or try more than $`d(N-1)`$ values of $`Z`$ in an extension of $`K`$. Its needed bit degree is $`O(n+\log d)`$. The procedure may instead test the full rank at an evaluation point, thereby allowing the particular nonzero minor to change. The existence argument then applies to a minor witnessing the most recent success. All these tests cost polynomial time in the explicit table length. Irreducibles of the needed degrees can be found within this time by testing monic polynomials, or by successive quadratic towers for the testing field.

## Pack binary constraints in short consecutive intervals

Write each column of $`C`$ in a fixed binary basis of $`K`$, giving $`m`$ binary columns per short address $`y`$. Together these columns have binary rank $`d`$. Indeed a nonzero binary row relation on all of them would also be a $`K`$-row relation on $`C`$.

Take an extension $`L/K`$ of binary degree $`\ell=\Theta((\log d)^4)`$, and put $`k=\ell-m-\lceil\log((d+1)(r+1))\rceil-3`$. One can choose $`\ell=m2^j`$ and use a quadratic tower. For all sufficiently large $`n`$, $`k`$ is positive and $`\ell/k=1+o(1)`$. Traverse the short addresses in numerical order. Close an interval when its new columns have increased the span of the preceding columns by at least $`k`$ dimensions. An interval contributes at most $`k+m-1`$ new dimensions. Allow a final shorter interval and absorb any trailing zero gain. Write $`J`$ for the number of intervals, so $`J\le d/k+1`$ and $`J=\Theta(d/k)`$.

Choose an ordered basis of the binary column space by extending the current basis at each interval. A single invertible **binary** row transformation sends these basis columns to successive unit vectors. Partition the rows by the interval where their pivot was added. Rows in block $`g`$ vanish on every earlier interval. On their own interval the $`k_g`$ rows are independent over $`\mathbb F_2`$, as vectors of $`K`$-valued entries. Indeed their binary expansion includes the selected pivot coordinates.

For $`z_1,\ldots,z_r\in L`$ put $`v(y)=\prod_{i:y_i=1}z_i`$, and define

```math
Q_{ig}=\sum_{y\in I_g}(PC)_{iy}v(y),
```

where $`P`$ is the binary row transformation. For any nonzero binary combination of the rows in block $`g`$, the corresponding combination of $`Q_{ig}`$ is a nonzero polynomial. Some coefficient on that interval is nonzero and the squarefree monomials for different $`y`$ are distinct. Its total degree is at most $`r`$. The probability that any such combination in any diagonal block vanishes is at most $`J\,2^{k+m}r/2^\ell\lt 1`$. Choose a common $`z`$ for which the diagonal block values are binary independent in $`L`$. Exhaustive search takes $`2^{O((\log n)^5)}=2^{o(n)}`$ trials in the specified range.

Let $`\lambda:L\to\mathbb F_2`$ be the constant-coordinate functional in a binary basis containing one. The pairing $`(w,v)\mapsto\lambda(wv)`$ is nondegenerate because a nonzero $`v`$ multiplies onto the field. Store one $`H_g\in L`$ per interval. The table is

```math
T(x)=\lambda\big(u(x)v(h(x))H_{g(h(x))}\big).
```

Its transformed syndrome in row $`i`$ is $`\sum_g\lambda(Q_{ig}H_g)`$. The diagonal block of $`k_g`$ independent values defines a surjection from the bits of $`H_g`$ onto $`k_g`$ output bits. Later row blocks vanish on earlier intervals. Solve the blocks from last to first, or solve the entire packed binary system with free variables zero. Either method can be fixed to depend linearly on the syndrome. This proves the right-inverse claim.

## Gate and description counts

The fixed linear hash costs $`O(nr)`$ gates. Compute $`u`$ by $`n`$ conditional multiplications by fixed elements of $`K`$, costing $`O(nm^2)`$ with ordinary binary matrices. Computing $`v`$, multiplying in $`L`$, embedding $`K`$ and taking $`\lambda`$ cost $`\mathrm{polylog}(n)`$. Identify the interval by comparing the $`r`$-bit address against its $`J-1`$ bounds and summing the comparison bits. This costs $`O(J(r+\log J))=o(d/\log d)`$. The initial $`O(n\log^2 n)`$ cost is also $`o(d/\log d)`$.

The data contain $`M=J\ell\le(1+o(1))d`$ bits. An arbitrary $`\ell`$-output lookup on the first $`J`$ addresses, zero afterward, costs at most $`(1+o(1))M/\log M`$. Here is a direct circuit. Use $`a=\lceil2\log\log M\rceil`$ low address bits. Divide their $`2^a`$ minterms into groups of $`t=\lfloor\log M-5\log\log M\rfloor`$. Build the OR of every subset in every group from one previous subset and one new term. These catalogs cost $`O((2^a/t+1)2^t)=o(M/\log M)`$. For each output and active high prefix, OR one catalog entry per group, gate the answer by that prefix and OR over the prefixes. Pad the final prefix by zeros. The main charge is $`\ell\lceil J/2^a\rceil(\lceil2^a/t\rceil+1)`$. Generating the high and low minterms takes $`O(J/2^a+2^a)`$ gates. Since $`J=\Theta(d/(\log d)^4)`$, these terms give the asserted leading constant. This also proves the bound for a non-power-of-two $`J`$.

For the converse, expand a trimmed circuit depth first from its output, giving each gate a name on its first visit. Expand each gate once and refer to an existing name at subsequent visits. A binary tree with $`g`$ internal nodes has $`g+1`$ leaves, each described by a variable, constant or gate name from at most $`n+g+2`$ possibilities. The tree, opcodes and signs need $`O(g+1)`$ bits. The logarithm of the number of tables of size at most $`s`$ is therefore at most $`(s+1)\log(n+s+2)+O(s+\log(s+2))`$. At $`s=(1-\varepsilon)d/\log d`$ this is less than $`d`$ for each fixed $`\varepsilon\gt 0`$ in the theorem's range. Every rank-$`d`$ matrix has $`2^d`$ possible syndromes. At least one escapes this smaller circuit budget.

Prescribing individual table entries is a special case. The result here permits each specified bit to be a parity of arbitrarily many entries. Related work on coordinate specifications includes Andreev and collaborators' partial Boolean function bounds, https://eccc.weizmann.ac.il/report/1996/055/revision/1/download/ . Rank condensation is discussed by Forbes and Guruswami, https://arxiv.org/abs/1411.7455 .

## Consequences for ordinary MCSP

Let $`E_s`$ denote the $`N`$-bit tables with circuit size at most $`s=n^2`$. A parity certificate for a particular $`T\notin E_s`$ is a system of observed table parities whose fiber at $`T`$ is disjoint from $`E_s`$. Its description may depend on $`T`$. The minimum number of independent measurements is

```math
(1+o(1))\,s\log s
```

**for every hard table**, uniformly. The synthesis theorem makes every fiber of any rank $`d\le(1-\varepsilon)s\log s`$ meet $`E_s`$. For smaller ranks outside the synthesis theorem's range extend the independent measurements to the stated rank and solve any consistent extension. For the other direction, a random binary fingerprint of rank at most $`\lceil\log |E_s|\rceil+1`$ separates a fixed $`T`$ from all easy words with positive probability.

There is also a compactly describable fingerprint. In a field with $`r_0`$ binary coordinates encode $`F`$ by $`P_F(Z)=\sum_{x\lt N}F(x)Z^x`$. If $`2^{r_0}\gt N|E_s|/\gamma`$, evaluation at a uniform field point misses every collision between a fixed hard $`T`$ and the easy words with probability at least $`1-\gamma`$. Easy inputs always have a matching easy fingerprint. The field point occupies $`r_0=(1+o(1))s\log s`$ bits for fixed $`\gamma`$, and the fingerprint is $`r_0`$ linear measurements. Horner evaluation in reverse order or a running power in forward order uses one input pass. The decoder can enumerate all small circuits in $`2^{O(s\log s)}\mathrm{poly}(N)`$ time. Efficient deterministic checking that a given fingerprint lies outside this range is still open. A fixed exact linear sketch for all inputs needs $`N-1`$ bits as proved in the preceding companion.

For the zero table, the minimum parity-certificate **codimension for being easy** is instead $`N-(1+o(1))s\log s`$. Any accepting fiber lies inside $`E_s`$, so its dimension is at most $`\log|E_s|`$. Conversely the linear right inverse at $`d=(1-\varepsilon)s\log s`$ supplies a $`d`$-dimensional subspace of easy tables. Test all parities in its orthogonal complement. Taking arbitrary fixed $`\varepsilon\gt 0`$ gives the leading dimension. The table-specific hard certificates, one easy certificate and the exact common sketch use different quantifiers.

Any proof strategy that certifies NO solely by requiring **all** tables agreeing with $`d`$ given linear observations to exceed a gate cutoff must respect the completion bound. A writer selecting one particular total function can still exploit additional structure. An unconditional polynomial-time many-one reduction from SAT to ordinary MCSP remains open.

## Dense specifications and other gate budgets

The circuit-size theorem is uniform on the larger range $`n^{1+\delta}\le d\le 2^n`$ for each fixed $`\delta\gt 0`$. Work in $`\log d`$ rather than $`\log n`$ throughout the estimates. Cap the first address length at $`n`$, using identity when the target length would exceed $`n`$. Thus $`r=O(\log d)`$, $`m=O(\log d)`$, and the remaining costs are $`O(n(\log d)^2)+\mathrm{polylog}d+O((d/k)\log d)=o(d/\log d)`$ uniformly on this range. For the first term, $`d/(\log d)^3`$ is increasing for large $`d`$, and $`n^{1+\delta}/(\log n)^3\gg n`$. The compact count still has $`\log(n+d/\log d)=(1+o(1))\log d`$. At $`d=2^n`$ the statement recovers the usual worst-case leading $`2^n/n`$ scalar size.

For these larger ranks the field construction above gives an expected polynomial-time compiler in the explicit length $`N`$. Randomly choose a pivot-separating hash and first weights, verifying the two rank conditions. The expected number of trials is bounded by a constant for each step. Construct the last extension with a quadratic tower. On each stage an element of absolute trace one exists among the vectors of any binary basis because the finite-field absolute trace is a nonzero binary functional. It can be found by repeated squaring on basis vectors. The initial field degrees $`n,m=O(n)`$ permit deterministic enumeration of irreducibles in $`N^{O(1)}`$ time. The last field degree is $`O((\log d)^4)`$. Choose its product weights independently and check the rank of the packed binary system. The union bound above makes success probability at least $`1/2`$. Its entries, size, field arithmetic and Gaussian elimination are polynomial in $`N`$. Successful tests guarantee correctness. The companion deterministic-dense.md strengthens this to deterministic polynomial time for the full range using local binary folds and a shared matrix chosen by conditional expectations.

Likewise the adaptive-parity theorem holds whenever $`s\ge n^{1+\delta}`$ and $`s\log_2s\le(1-\rho)2^n`$, for fixed $`\delta,\rho\gt 0`$. For $`d=\lfloor c s\log_2s\rfloor`$ with fixed $`0\lt c\lt 1`$, the preliminary and auxiliary generators use only the bounds just given in terms of $`\log d`$. All shared local matrices and local computations take $`\mathrm{polylog}\,d`$ bits or gates. The initial random addressing uses identity when its requested width would exceed $`n`$. The compact circuit count gives $`\log_2|E_s|\le (1+o(1))s\log_2s\le(1-\rho/2)2^n`$ for large $`n`$, so the uniform table is still hard with probability $`1-o(1)`$. The nonadaptive one-point upper bound and the table-specific certificate equality follow throughout this range as well.

At a smaller cutoff the answer can be different even for an individual explicit hard input. Let $`0\le s\le n-2`$ and let $`T`$ be the XOR of at least $`s+2`$ input variables, optionally with a constant added. Its exact table-specific parity-certificate rank is **$`s+2`$**. For the upper bound, use the comparisons $`T(0)+T(e_i)=1`$ on $`s+2`$ active variables. Any agreeing function depends on these $`s+2`$ variables and needs at least $`s+1`$ binary gates. The probes are independent. For the lower bound, take any $`q\le s+1`$ table measurements. The syndromes of the $`n`$ coordinate functions are $`q`$-bit columns. After removing $`T`$'s constant, its syndrome lies in their span and is thus the sum of at most $`q`$ basis columns. The XOR of those coordinates, with the constant restored by the free output sign, has the prescribed syndrome and costs at most $`\max(0,q-1)\le s`$ gates. This rules out a certificate of rank $`q`$.
