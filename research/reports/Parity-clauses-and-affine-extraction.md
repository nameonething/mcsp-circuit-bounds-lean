# Parity clauses and affine extraction

[Monograph contents](../../docs/monograph/README.md) · [Verification ledger](../../docs/monograph/verification.md) · [Proofs and replay](../replays/masked-keys/README.md)

## Contents

- [1. Extraction with few consistency checks](#section-1)
- [2. A flat through a consistent solution](#section-2)
- [3. A random restriction with affine fibers](#section-3)
- [4. Removing the degree restriction](#section-4)
- [5. Entropy and shared parities](#section-5)
- [6. Large separators at sublinear entropy](#section-6)
- [7. A quantitative limit on representation](#section-7)

<a id="section-1"></a>

## 1. Extraction with few consistency checks

A rank-two equation tests a few parities of the input. If many equations reuse the same parities, the clause graph can be complicated even when those parities have few linear dependencies. The number of dependencies gives a sufficient condition for explicit extraction.

**One polynomial-time bit gives each color on at least 30% of every qualifying solution set.** For systems on $n$ bits with $e = o(n)$ independent consistency checks among the distinct parity directions, the required support is $2^{o(n)}$. The bit receives only the input $x$.

Write $`V = A^{-1}(\mathrm{sat}\,F)`$, where $A$ records $m$ distinct affine parity atoms and $F$ is a conjunction of clauses of width at most two. Set $`e = m - \mathrm{rank}\,A`$. Let $`k = \lceil C \log_{2} n\rceil`$ be the affine dimension for Xin Li’s explicit one-bit extractor at error 0.1, and write $s = k + e$. Entropy here means $`\log_{2} \vert V\vert`$. [Li, Theorem 1.7](https://arxiv.org/html/2303.06802v2#S1.SS1).

| Presentation | Sufficient support entropy for 30% |
| --- | --- |
| Arbitrary clause graph | $`O(k + \sqrt{(n + e)s} \log_{2}(2 + (n + e)/s))`$ |
| $O(n)$ distinct clause edges | $`O(k + \sqrt{ns \log_{2}(2 + n/s)})`$ |
| Bounded degree after merging equal variables | $`O(k + s \log_{2}(2 + n/s))`$ |

The estimates hold for $s = o(n)$. Their constants can depend on the fixed edge density or degree. In particular, independent atoms and bounded degree need only $O(\log^{2} n)$ entropy. The estimates in Sections 3–4 give finite constants and include the case of very small support.

The monograph’s full allowance of $\lceil (102n + 50)/50\rceil$ rank-two equations permits linear $e$. Section 7 proves that some legal instances require at least $(0.130986747\ldots - o(1))n$ checks in every parity-clause representation. Selecting a uniform bit for all such systems at sublinear entropy remains open.

<a id="section-2"></a>

## 2. A flat through a consistent solution

Each rank-two test $ab = c$ of affine bits is equivalent to the two forbidden-pair tests $(1 + a)c = 0$ and $a(b + c) = 0$ over the binary field. A pure product $ab = 0$ needs one test. Merge literals with the same linear direction, absorbing constants into their signs. Gaussian elimination gives $`a = n - \mathrm{rank}\,A`$, the kernel dimension, and $`e = m - \mathrm{rank}\,A`$, the codimension of the affine image. Each realized signature has $2^{a}$ original inputs. [Arvind and Guruswami, Sections 1.3 and 2.4](https://doi.org/10.4230/LIPIcs.IPEC.2021.5).

### 2.1 Order the variables from one satisfying signature

Complement the coordinates of a satisfying signature that equal one. The zero signature now satisfies the 2-CNF. Each binary clause is an implication or forbids a pair of ones. A unit forces zero. In the positive implication digraph, identify the variables in every strongly connected component. Delete any component whose upward closure contains a forced zero or a forbidden pair. The $v$ remaining component coordinates map injectively and affinely to the original signatures.

A legal active set $U$ is closed upward under implication. Its minimal components $M$ determine $U$, since their upward closure is $U$. Removing any subset of $M$ preserves upward closure and creates no forbidden pair. This gives a full $`\vert M\vert`$-dimensional affine cube through the chosen solution. Intersect it with the signature consistency conditions. The starting point survives and dimension drops by at most $e$. Lifting back to the input adds $a$ dimensions.

### 2.2 An absolute minority count

Let $B(v,j)$ be the sum of the binomial coefficients $(\binom{v}{i})$ for $0 \le i \le \min (v,j)$, with $B(v,j) = 0$ for $j \lt 0$. At most $2^{a}B(v,t-1)$ inputs have fewer than $t$ minimal active components, because each such component set specifies at most one signature.

If $a \ge k$, both colors occupy at least $0.4\vert V\vert$. If $a \lt k$ and

```math
\vert V\vert \gt 2^{a}B(v, k - a + e - 1),
```

then $V$ contains a $`k`$-flat and each color occurs at least $\lceil 0.4 \cdot 2^{k}\rceil$ times.

For ordinary 2-CNF without extra parity equations, the sharp maximum size at bounded flat dimension follows from the equality of the affine, projection and VC dimensions. Starting a flat at a consistent solution gives the intersection guarantee used here. [Frankl, Gryaznov and Talebanfard, Theorems 7 and 19](https://doi.org/10.4230/LIPIcs.ITCS.2022.72).

<a id="section-3"></a>

## 3. A random restriction with affine fibers

Assume $a \lt k$ and write $\tau = k - a + e$. An affine extractor with fraction $\gamma$ for each color on $`k`$-flats has the same guarantee on every larger flat by partition. In Li’s application $\gamma = 0.4$. This section treats a normalized clause graph of maximum degree at most $D$, with $D \ge 1$.

Choose $0 \lt \delta \lt 1/2$ and set $p = \delta /(4D)$. Write

```math
t = \lceil \max (4\tau, 8 \ln (1/\delta))/p\rceil.
```

Each color occurs at least $\gamma (1 - 2\delta) \max {0, \vert V\vert - 2^{a}B(v,t-1)}$ times.

### 3.1 Expose an independent set of coordinates

Mark each component independently with probability $p$. Retain each marked vertex that has no marked neighbor, obtaining an independent set $I$. For any fixed $I$, partition solutions by their values outside $I$. Every remaining clause fixes at most one of the coordinates in $I$. With the consistency checks imposed, each nonempty cell is affine, and so is its preimage in the original input space.

Take one solution with at least $t$ minimal active components, forming a set $M$. The mean number of marks among them is $\mu = p\vert M\vert \ge \max (4\tau, 8 \ln (1/\delta))$. A binomial lower-tail bound makes the probability of fewer than $\mu /2$ marks at most $\exp (-\mu /8) \le \delta$.

The expected number of marks in $M$ with a marked neighbor is at most $\vert M\vert p^{2}D = \mu \delta /4$, by a union bound over neighbors. Markov’s inequality bounds the probability of more than $\mu /4$ such losses by $\delta$. With probability at least $1 - 2\delta$, at least $\mu /4 \ge \tau$ minimal components belong to $I$.

At the chosen point these $\tau$ directions can toggle independently before imposing the parity checks. Inside its cell they give a flat of dimension at least $a + \tau - e = k$. At most $2^{a}B(v,t-1)$ points have fewer than $t$ minimal components. Averaging over $I$ bounds the total mass in $`k`$-dimensional or larger cells. Applying the extractor separately on each cell gives the displayed count.

Only the proof samples the independent set. Evaluation of the bit uses the original input and Li’s uniform algorithm.

<a id="section-4"></a>

## 4. Removing the degree restriction

Use $\tau, p$ and $t$ from Section 3 with any integer $D \ge 1$. For each color, the bound takes the form $\gamma (1 - 2\delta) \max {0, \vert V\vert - 2^{a}Q}$, where $Q$ is a bound on the number of exceptional signatures.

| Clause graph | Admissible exceptional count $Q$ |
| --- | --- |
| Any graph, $m$ original atoms | $B(m, \lfloor 2m/D\rfloor) B(m,t-1)$ |
| $v$ normalized vertices, $h$ of degree $`\gt D`$ | $2^{h}B(v-h,t-1)$, with $h \le 2E/(D+1)$ for $E$ edges |
| Maximum degree at most $D$ | $B(v,t-1)$ |

### 4.1 Arbitrary graph density

At each nonempty formula, normalize its implication components using a deterministically chosen satisfying signature of the formula. Branch on a vertex of degree above $D$. At least half its distinct neighbors occur in clauses having the same sign on this vertex. Assigning the vertex to falsify that literal forces at least $D/2$ neighbor values, or the branch is empty. Mark this choice 1 and its alternative 0.

Each choice consumes at least one component dimension, each surviving 1 choice at least $D/2$ additional dimensions. Repeating until degree is at most $D$ gives terminal words of length at most $m$ with at most $\lfloor 2m/D\rfloor$ ones. The words are prefix-free. Padding with zeros bounds their number by $B(m,\lfloor 2m/D\rfloor)$. The charts at the leaves are injective affine substitutions, so the consistency codimension stays at most $e$. Sum the bounded-degree estimates over the disjoint cells.

### 4.2 Sparse graphs

Keep the $h$ higher-degree components fixed and sample $I$ on the other $v-h$ vertices. A solution with fewer than $t$ minimal elements outside the fixed set is determined by its $h$ fixed bits and those outside minima. Their union with the active fixed components contains every minimum and has upward closure $U$. This gives the second count in the table without a branching tree.

Setting $\delta = 1/20$ gives a leading fraction 0.36 when $\gamma = 0.4$. A support of at least six times the exceptional count $2^{a}Q$ therefore gives $0.36 \cdot 5/6 = 0.30$ of each color.

<a id="section-5"></a>

## 5. Entropy and shared parities

Take $s = k + e = o(n)$, so $m \le n + e$. If $a \ge k$ there is no exceptional mass. Otherwise $a \lt k$, and the entropy cost of $2^{a}$ is at most $k$. To estimate the binomial sums one may use $`B(m,j) \le 2^{m h_{2}(j/m)}`$ for $0 \le j \le m/2$, where $`h_{2}`$ is binary entropy.

### 5.1 Optimizing the finite estimates

**Any number of clauses.** Take $D = \lceil \sqrt{(n + e)/s}\rceil$. Both $2m/D$ and the threshold $t$ from Section 3 are $O(\sqrt{(n + e)s})$ for fixed $\delta$. The sum of the logarithms of the two binomial sums is $`O(\sqrt{(n + e)s} \log_{2}(2 + (n + e)/s))`$. This is $o(n)$ whenever $s = o(n)$.

**Linearly many edges.** For $E = O(n)$, take $D$ to be the larger of 1 and the ceiling of $`\sqrt{n/[s \log_{2}(2 + n/s)]}`$. The $h$ bits describing high-degree coordinates cost $O(n/D)$. The logarithm of $B(v-h,t-1)$ costs $`O(Ds \log_{2}(2 + n/s))`$. Both are $`O(\sqrt{ns \log_{2}(2 + n/s)})`$.

**Bounded degree.** For constant $D$ the only binomial sum has upper index $O(s)$. The exceptional entropy is $`O(k + s \log_{2}(2 + n/s))`$. For $k = O(\log n)$ and $e = O(\log n)$ this is $O(\log^{2} n)$.

### 5.2 Conditioning common masks

Let $W$ be any $`u`$-dimensional space of input parities. Fix its values and reduce all atom directions modulo $W$, dropping constants and merging coincidences. Gaussian elimination gives the rank and number of surviving distinct directions. Each nonempty slice is an affine chart in the original input space, so the same $`H_{n}`$ applies with its original dimension threshold.

If every slice guarantees at least $`\gamma '(\vert V_{\mathrm{slice}}\vert - B_{*})`$ points of each color, then each color on $V$ has at least $`\gamma ' \max {0, \vert V\vert - 2^{u}B_{*}}`$ points.

For example, occurrences of each independent $`x_{i}`$ may appear either as $`x_{i}`$ or as $`x_{i} + z`$ for one common independent coordinate $z$. The original atom list can have linear excess. Fixing $z$ recovers independent directions on the other coordinates. More generally $u = o(n)$ still permits a sublinear overall entropy threshold when all residual defects are $o(n)$ uniformly.

<a id="section-6"></a>

## 6. Large separators at sublinear entropy

**Grid.** In an $r$ by $r$ array of bits, let each one imply its right and lower neighbors. There are $n = r^{2}$ variables and $2n - 2r$ pure-product equations. Monotone boundaries give exactly ($2r$ choose $r$) solutions, of entropy $2\sqrt{n} - O(\log n)$. The normalized graph has degree four and independent atoms. Each color occupies at least 30% for all sufficiently large $r$.

### 6.1 An irredundant presentation of linear separator width

For even $s$, let $n = s^{4}$ and place the bits in $t = s^{3}$ chains of length $s$. Impose the $n - t$ consecutive implications along the chains, so each chain is a string of zeros followed by ones. The first $s/2$ positions of each chain form a core of total size $N = n/2$.

Take a simple cubic edge expander on $N$ vertices. Assign its vertices uniformly to core positions. Delete edges inside a chain and all but one edge between each pair of chains. For some placement this deletes $O(\sqrt{n})$ edges. Internal edges and pairs of adjacent edges with matching endpoint chains contribute $O(N/t)$ in expectation. Disjoint edge pairs have only two possible matchings, and either matches both chain labels with probability $O(1/t^{2})$. Their total contribution is $O(N^{2}/t^{2})$. [Bollobás, The Isoperimetric Number of Random Regular Graphs](https://doi.org/10.1016/S0195-6698%2888%2980014-3).

Each remaining edge forbids its two bits both being one. This gives fewer than $1.75n$ rank-two equations and maximum degree five. Every exclusion is essential because its two chains can be all ones with all others zero. Every implication has a witness supported on its antecedent alone.

There are at most $(s + 1)^{t}$ solutions. Setting the entire core to zero leaves at least $(1 + s/2)^{t}$ solutions. The entropy is $\Theta (n^{3/4} \log n)$, sufficient for the bounded-degree theorem.

In every order of the presented equations, take the first prefix to see at least half the core vertices. It has seen $N/2$ or $N/2 + 1$. The expander cut still has $\Omega (n)$ crossing edges after the deletions. Each such edge belongs to the suffix and its seen endpoint belongs to both side spans. Degree three gives $\Omega (n)$ distinct shared coordinate directions. Thus the linear-separator criterion in monograph §6.5 requires linear entropy for this list. The present bound gives 30% of each color on its sublinear-entropy support. Alternative equation descriptions can have different separators.

<a id="section-7"></a>

## 7. A quantitative limit on representation

Suppose a nonempty set $V$ has no $`k`$-dimensional affine flat, where $k = o(n)$. In any parity-clause presentation $a \lt k$. The pointwise counting argument in Section 2 uses no extractor and gives $\vert V\vert \le 2^{a}B(n + e, k - a + e - 1)$. If $`\log_{2} \vert V\vert \ge (\rho - o(1))n`$ and $e/n$ tends along a subsequence to $\lambda \lt 1$, the binary entropy bound gives

```math
\rho \le (1 + \lambda) \log_{2}(1 + \lambda) - \lambda \log_{2} \lambda,
```

where $`0 \log_{2} 0 = 0`$.

The right side increases strictly with $\lambda$. Section 6.13 of the supplied monograph constructs full-budget product systems with no $`\lceil \sqrt{\log_{2} n}\rceil`$-flat and entropy at least $`(\log_{2}(3/2) - o(1))n`$. At $`\rho = \log_{2}(3/2)`$ the equality has root $0.1309867472315\ldots$. These systems require $e \ge (0.1309867472315\ldots - o(1))n$ in every representation.

Fixing $u = o(n)$ input parities leaves some slice with at least $\vert V\vert /2^{u}$ points. This slice still avoids the same flat and lives in $n - u$ dimensions. It retains the same asymptotic lower bound on its parity dependency count. The all-system sublinear-entropy problem therefore still needs an argument beyond reducing the number of parity directions in every large slice.

### 7.1 Finite checks

A standard-library Python checker enumerates all 165 nonempty three-variable 2-CNF relations, every satisfying root and every affine slice. It also checks deterministic samples on five, seven and eight bits. It verifies each smaller cube by its point set, affine closure, its intersection dimension and the conditional fibers used in the relative proof.

| Verified structures | Count |
| --- | --- |
| Rooted formulas $/$ nonempty slices | $620 / 23,256$ |
| Pointwise cube intersections $/$ affine fibers | $38,073 / 149,455$ |
| Terminal cells in the degree-reduction trees | 266 |

From `research/replays/masked-keys/parity_clauses`, run `python -B check_parity_clause_extraction.py`. The finite checks concern the combinatorial steps. Li’s extractor guarantee and the asymptotic estimates enter through the proofs.
