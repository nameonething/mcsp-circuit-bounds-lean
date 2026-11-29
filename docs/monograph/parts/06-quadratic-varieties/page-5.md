<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 4](page-4.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 5 of 5 · [The affine record attempt →](../07-affine-record.md)

# Part 6. Quadratic varieties, finite witnesses and explicit extraction

<!-- navigation:end -->

<a id="quad-tracesubspace--finite-witnesses"></a>

#### Finite witnesses

Run **check_trace_subspace.py** beside **check_algebraic_candidates.py**. It checks every point of each displayed flat. Field elements use a polynomial basis and hexadecimal encodings. In the first two rows $`L=\gamma U_r`$. In the last row $`L=\gamma\mathbb F_{128}`$ in a field of size $2^{21}$.

| $n$ | Field modulus | $a$ | $\gamma$ | Flat dimension | Points verified |
| ---: | --- | --- | --- | ---: | ---: |
| 23 | 0x800021 | 0x77a | 0x689c61 | 4 | 16 |
| 31 | 0x80000009 | 0x1b3d | 0x64597e22 | 5 | 32 |
| 21 | 0x200005 | 0x2a3 | 0x21 | 7 | 128 |

The general partition is an existence result. Given a field presentation and fixed $E$, one can find each multiplier by search over at most $2^n$ field elements with polynomial work per trial. The whole partition then takes time polynomial in the full table length, including enumerating its cells. The deterministic polynomial-in-$`n`$ claim above applies specifically to finding the initial seventh-power witness when $3\nmid n$.

<a id="quad-exactfiniteaudit"></a>

### 6.24  Exact finite testing of binary quadratic varieties

The code in quad_audit.py checks the same square-free polynomial functions as the repository’s ordered coefficient arrays: diagonal terms reduce to linear monomials and the coefficients for $(i,j)$ and $(j,i)$ add in $`\mathbb F_2`$. Write $\nu(x)$ for the $D=1+n+\binom n2$ evaluation bits of $`1,x_i,x_ix_j`$ with $i\lt j$. For a table $h$ and minority allowance $j$, let $`M_j(h)`$ be the largest size of a variety with at most $j$ points of one color. Its exact first passing threshold is $`s=M_j(h)+1`$ for extractor count $b=j+1$. At $b=1$ this is the disperser threshold.


<a id="quad-exactfiniteaudit--why-the-search-is-exhaustive"></a>

#### Why the search is exhaustive

For any set $S$, the smallest quadratic variety containing it is

```math
\mathrm{cl}(S)=\{x:\nu(x)\in\mathrm{span}_{\mathbb F_2}\{\nu(y):y\in S\}\}.
```

Indeed all quadratic equations vanishing on $S$ form the orthogonal space to the displayed span. If an arbitrary system cuts out a nonempty variety, it can be compressed to $n$ equations: form $n$ random binary linear combinations of the equations. Each outside point survives with probability $2^{-n}$, and since there are fewer than $2^n$ outside points, some choice preserves exactly the variety. The same holds for the empty set when $n\ge1$ using the constant-one equation. The repository’s gate theorem takes $K=\lceil(102n+50)/50\rceil\ge n$, so every closed set is allowed. For $K\lt n$ the supplied checker rejects the unsupported configuration.

The program visits row sets in descending cardinality, with at most $j$ exceptions to a specified majority color. It computes their binary spans and tests whether any prohibited opposite-colored point belongs to the closure. Once a test succeeds, its closure is a qualifying variety; a larger one would already have been found. It outputs the actual equations, the point mask, and the two exact counts. When the initial equations exceed $K$, the program deterministically projects their syndrome space along vectors unused by the outside points until at most $K$ remain. In three bits it cross-checks against independent closure enumeration by successive intersections of quadratic zero sets.


<a id="quad-exactfiniteaudit--results-at-the-formal-equation-budget"></a>

#### Results at the formal equation budget

| $n$ | $K$ | Field bit | First passing $s$ at $b=1$ | First passing $s$ at $b=2$ |
|---:|---:|---|---:|---:|
| 4 | 10 | $\mathrm{Tr}(x^{-1})$, with inverse of zero set to zero | 9 | 10 |
| 4 | 10 | $\mathrm{Tr}(x^7)$ | 9 | 10 |
| 4 | 10 | $\mathrm{Tr}(x^7+\alpha x^3+x)$ | 10 | 11 |
| 5 | 12 | $\mathrm{Tr}(x^{-1})$ | 15 | 15 |
| 5 | 12 | $\mathrm{Tr}(x^7)$ | 14 | 15 |
| 5 | 12 | $\mathrm{Tr}(x^7+\alpha x^3+x)$ | 15 | 16 |

Here $\alpha$ is the residue of $X$ in the field defined by $X^4+X+1$ or $X^5+X^2+1$. The first two four-bit tables coincide by Frobenius invariance of trace. Each “first passing” entry is exact over all allowed systems, including the positive assertion at every larger threshold.

An independent four-bit census enumerates all 43,192 distinct quadratic varieties. For all 65,536 tables, the best possible threshold at $b=1$ is 8, attained by 1,920 tables. For $b=2$ the best possible threshold is 9, attained by 840 tables. These are separate optima. A scan of all 32 quadratic-term coefficients $a$ in the five-bit family $\mathrm{Tr}(x^7+a x^3+x)$ gives a best joint pair $(14,15)$, attained for example at field element $a=6$ represented as bits and truth word 0xbea56c44.

For the five-bit $\mathrm{Tr}(x^7)$ truth word 0xe25ccf42, the quadratic coefficient masks 0xd6c2, 0x3010 and 0x1800 cut out 13 zero-labeled rows. Two masks 0xea10 and 0x1c00 cut out 14 rows containing just one one. FiveBitWitness.lean uses the imported repository predicates and kernel reduction to verify both failures. The correspondence between that word and the field formula, and the exhaustive positive thresholds, are checked by Python. At these arities the logarithmic correction in the formal gate bound exceeds the main term.


<a id="quad-exactfiniteaudit--a-sum-product-test-family"></a>

#### A sum-product test family

For $`u,v\in\mathbb F_{2^m}`$ test the natural field expression $w=(u+v)uv=u^2v+uv^2$. Every binary coordinate of $w$ is quadratic because Frobenius squaring is binary linear. Setting $w=0$ uses at most $m$ quadratic equations and cuts out $u=0$, $v=0$ or $u=v$, exactly $3\cdot2^m-2$ pairs. Every postprocessing $g(w)$ is constant on this variety, irrespective of the complexity of $g$. In the particular case $g=\mathrm{Tr}$ the entire function is a single binary quadratic, whose larger color class is itself a one-equation variety of size at least $2^{2m-1}$. Expansion claims for independent field inputs do not give uniformity after these permitted constraints.


<a id="quad-exactfiniteaudit--replay"></a>

#### Replay

Run the following with ordinary Python 3.10 or later in this folder.

    python quad_audit.py
    python quad_audit.py --n 5 --candidate x7 --minority 1
    python quad_audit.py --n 4 --table 0x017f --minority 0
    python finite_search.py

The custom table can use any positive arity; the exhaustive row search grows rapidly. Bit $x$ of the integer is the table entry at address $x$, with variable zero the least significant address bit.

<a id="quad-fivebitsearch"></a>

### 6.25  Exact five-input optimum for quadratic varieties

For every $K\ge5$, the smallest attainable threshold $s$ for dispersing all common zero sets of up to $K$ Boolean quadratics in five inputs is **14**. The smallest attainable threshold requiring at least two points of each color is **15**. The function $`\mathrm{Tr}_{\mathbb F_{32}/\mathbb F_2}(x^7)`$ attains both. Its truth word is **0xE25CCF42** in the polynomial basis with modulus $X^5+X^2+1$. The word **0xBEA56C44** also attains both. Bit $i$ of a truth word is its value on the five binary digits of $i$.

| Property | Number of truth tables | Number of orbits under affine input maps and output complement |
| --- | ---: | ---: |
| Both colors on every variety with at least 14 points | 63,678,464 | 4 |
| At least two of each color on every variety with at least 15 points | 303,873,408 | 12 |
| Both properties | 63,662,592 | 3 |


<a id="quad-fivebitsearch--affine-classification-and-independent-verification"></a>

#### Affine classification and independent verification

An affine permutation of the inputs preserves common quadratic zero sets. Output complement interchanges the two color counts. It therefore suffices to examine one truth table from each orbit of $f(x)\mapsto f(Ax+c)+e$ with $A$ invertible and $e$ constant.

Philippe Langevin's classification of Boolean functions gives exactly 206 orbits for this action, viewing functions up to addition of a constant as the cosets of $\mathrm{RM}(0,5)$. His data give the algebraic normal form (ANF) and affine stabilizer size of each coset. The orbit of actual functions has size $2|\mathrm{AGL}(5,2)|/|\mathrm{Stab}|$, where $|\mathrm{AGL}(5,2)|=319{,}979{,}520$. The 206 orbit sizes total $2^{32}$. [Langevin's classification method](https://langevin.univ-tln.fr/project/agl/agl.html) · [Five-input representatives and stabilizers](https://langevin.univ-tln.fr/project/agl/class-1-5.txt)

A second source is Evgeny Alekseev and Lyudmila Kushchinskaya, *On the Properties of Boolean Functions Related to Planar Approximation of the Filter Generator*, section 6 and appendix, CTCrypt 2019 pre-proceedings. Its 210 rows include four pairs identified by an affine input map together with output complement. Each pair consists of balanced functions. The row numbers and hexadecimal words are given below. All 206 orbits occur in the source. Its multiplicities total $2^{32}$ across the 210 rows. The source orders the addresses from zero on the left, so converting its printed hexadecimal words to our bit convention amounts to translating the inputs by $11111$. [CTCrypt 2019 paper and appendix](https://cryptoacademy.gov.ru/upload/iblock/433/impk4y83rvhkbowtlbwgbkf5pj3x7jv7.pdf)

| First source row | Second source row | First word | Second word |
| ---: | ---: | --- | --- |
| 184 | 191 | 000F377F | 00173F3F |
| 186 | 195 | 000F777B | 00177E7E |
| 190 | 192 | 00173D7F | 00173F5F |
| 199 | 205 | 001F377D | 01171FF6 |

The independent **check_five_bit_symmetry.py** computes the number of orbits by Burnside's lemma, distinguishes the 206 orbits represented by the CTCrypt rows via pointed affine-flat invariants, outputs explicit maps for the four pairs, and computes the optimal-class cardinalities by stabilizers. This certifies coverage and counts independently of the two sources' multiplicities.


<a id="quad-fivebitsearch--variety-certificates-and-exhaustive-tests"></a>

#### Variety certificates and exhaustive tests

For a point $x$, let $\nu(x)$ be its 16-bit vector of squarefree monomials of degree at most two, including the constant. For a subset $S$, the common zero set of all quadratics vanishing on $S$ is

```math
\mathrm{cl}(S)=\{x:\nu(x)\in \mathrm{span}\{\nu(y):y\in S\}\}.
```

Thus $S$ is a quadratic variety exactly when it is closed under this operation. Every nonempty closed set admits a presentation by at most five quadratics. Take five uniform independent linear combinations of its defining equations. Every point outside survives with probability $1/32$. Fewer than 32 points lie outside, so some choice eliminates all of them.

For each representative the first certificate names a closed monochromatic set of at least 13 points. The second names a closed set of at least 14 points with at most one point of its minority color. This gives the global lower bounds at $b=1$ and $b=2$. The archive includes 412 witness masks for Langevin's representatives and an independent set of 420 masks for the CTCrypt rows.

For the converse, enumerate all size-$`s`$ subsets with at most $j$ points of one color. If a bad variety of size at least $s$ exists, it contains one such seed, and the closure of that seed stays inside the bad variety. Conversely a closure with at most $j$ points of one color is itself a bad variety of size at least $s$. For each explicit word above, there are 240 seeds for $(s,j)=(14,0)$ and 3,872 for $(15,1)$. Every seed's closure contains at least $j+1$ of both colors.

The checker uses a stored witness to reject a larger threshold when possible and otherwise exhausts all seeds for that threshold. Under the row order of the Langevin database the optimal $b=1$ orbit IDs are 29, 32, 56 and 114. The optimal $b=2$ IDs are 9, 13, 15, 29, 56, 59, 76, 96, 114, 116, 191 and 204. Thus the three joint orbits are 29, 56 and 114. In the CTCrypt numbering they appear at 188, 203 and 209, with representative words **0x00171BFF**, **0x01171BDF** and **0x011F37D6**, respectively as sorted in the CTCrypt source. This lists each set of three without prescribing a mapping between the two source orderings.

Run **check_five_bit_optima.py** with **five_bit_langevin_certificates.csv** and **five_bit_orbit_certificates.csv** beside it. The shared columns are source row, hexadecimal truth word, source multiplicity and the two computed variety masks. Hexadecimal bit $i$ in a mask represents address $i$. The Langevin CSV additionally records the affine stabilizer size and ANF. The Python standard-library checker reconstructs the ANF truth words, verifies every witness and counts every optimal orbit. Run **check_five_bit_symmetry.py** with the CTCrypt CSV and **quad_audit.py** for the independent coverage and stabilizer proof.

<a id="quad-fivebitsymmetry"></a>

### 6.26  Independent five-input symmetry and optimum count

There are **206 orbits** of Boolean functions on five bits under the action $f(x)\mapsto f(Ax+t)+e$, with $A\in\mathrm{GL}(5,2)$, $`t\in\mathbb F_2^5`$, and $`e\in\mathbb F_2`$. The 210 supplied truth words cover all 206. Four pairs of balanced words merge when output complement is included. Counting stabilizers directly verifies the exact number of optimum tables.

| Requirement | Smallest support threshold $s$ achievable at $K\ge5$ | Optimal orbits | Optimal truth tables |
|---|---:|---:|---:|
| Both colors occur on every qualifying quadratic variety | 14 | 4 | 63,678,464 |
| Each color occurs at least twice on every qualifying quadratic variety | 15 | 12 | 303,873,408 |
| Both thresholds above simultaneously | 14 and 15 | 3 | 63,662,592 |


<a id="quad-fivebitsymmetry--burnside-count"></a>

#### Burnside count

The linear group has order $(32-1)(32-2)(32-4)(32-8)(32-16)=9,999,360$. Rational canonical form gives one invertible conjugacy class per divisibility chain of positive-degree, monic, constant-one polynomials with degrees totaling five. The checker enumerates all such chains by polynomial long division over $`\mathbb F_2`$, giving 27 conjugacy classes.

For a companion-block representative $A$, a commuting map is uniquely determined by the images $`v_i`$ of its cyclic generators. Each $`v_i`$ must satisfy $`f_i(A)v_i=0`$. The $`d_i=\deg f_i`$ columns $`v_i,Av_i,\ldots,A^{d_i-1}v_i`$ from each block must collectively form a basis for the commuting map to be invertible. A search over all 32 choices of $`v_i`$, grouped by intermediate subspace, counts the exact centralizer. Weight each representative by the linear group order divided by that centralizer. The weights sum to the linear group order.

For each representative and translation $t$, traverse the cycles of $x\mapsto Ax+t$. If there are $c$ cycles, this transformation fixes $2^c$ truth tables under input action. With an output flip it fixes $2^c$ tables when all cycles have even length, and zero otherwise. Summing over translations this way is conjugacy-invariant since a change of linear coordinates permutes the 32 translations. The two weighted sums and their quotient are

```math
\frac{122{,}232{,}176{,}640+9{,}599{,}385{,}600}{2\cdot32\cdot9{,}999{,}360}=206.
```

The first summand divided by $32\cdot9{,}999{,}360$ gives 382 orbits for input-affine transformations alone.


<a id="quad-fivebitsymmetry--coverage-of-the-supplied-words"></a>

#### Coverage of the supplied words

For a colored cube with a distinguished point $x$, record the bit at $x$, and for each of dimensions 2, 3 and 4 record the histogram of numbers of ones on all affine flats of that dimension through $x$. Sort the 32 resulting point profiles to obtain an input-affine invariant. Taking the lexicographic minimum of this invariant for both output polarities gives an invariant of the full group.

The 210 supplied words give **206 different full-group invariants**. This already proves coverage using the Burnside count. The point signatures before minimizing over output polarity separate all 210 supplied words. All have Hamming weight at most 16, and 38 are balanced. The four full-group collisions below have explicit affine equivalences. Integers in the last two columns encode five-bit vectors in least-significant-bit-first order.

| Supplied indices | First word $f$ | Second word $g$ | $t$ | Columns of $A$ verifying $f(x)=g(Ax+t)+1$ |
|---|---|---|---:|---|
| 184, 191 | <code>000f377f</code> | <code>00173f3f</code> | 30 | 1, 8, 3, 5, 16 |
| 186, 195 | <code>000f777b</code> | <code>00177e7e</code> | 24 | 7, 8, 3, 5, 16 |
| 190, 192 | <code>00173d7f</code> | <code>00173f5f</code> | 23 | 1, 8, 10, 4, 24 |
| 199, 205 | <code>001f377d</code> | <code>01171ff6</code> | 23 | 3, 1, 13, 25, 9 |


<a id="quad-fivebitsymmetry--exact-number-of-optimal-tables"></a>

#### Exact number of optimal tables

The companion CSV supplies one set of at least 13 monochromatic rows and one set of at least 14 rows with minority size at most one for each listed word. The checker verifies that each of these 420 sets is quadratically closed, using the span of the evaluations of all 16 square-free monomials of degrees at most two. It then takes one word from each of the 206 distinct orbits. A displayed witness larger than the baseline immediately rules out optimality. In the remaining cases the full quadratic-closure search computes the largest possible bad variety. Affine input maps and output complement preserve these tests.

For each word attaining either optimum, the checker enumerates every affine frame carrying its pointed profiles to themselves or to those of the complement. It chooses the image of zero, then each of the five independent input directions. Each direction doubles the already tested set; every point on the new half must have the matching profile, including the bit value. A surviving full frame is exactly a stabilizing group element. Distinct frames give distinct elements. Dividing the group order 639,959,040 by the number of frames computes each optimal orbit size independently of the CSV multiplicities.

| Supplied index | Stabilizer size | Orbit size | Optimum attained |
|---:|---:|---:|---|
| 171 | 10 | 63,995,904 | two per color |
| 172 | 16 | 39,997,440 | two per color |
| 174 | 40,320 | 15,872 | one per color |
| 175 | 10,752 | 59,520 | two per color |
| 187 | 768 | 833,280 | two per color |
| 188 | 128 | 4,999,680 | both |
| 201 | 32 | 19,998,720 | two per color |
| 203 | 12 | 53,329,920 | both |
| 204 | 8 | 79,994,880 | two per color |
| 206 | 20 | 31,997,952 | two per color |
| 207 | 384 | 1,666,560 | two per color |
| 208 | 384 | 1,666,560 | two per color |
| 209 | 120 | 5,332,992 | both |

**Replay.** Run <code>python check_five_bit_symmetry.py</code> with <code>five_bit_orbit_certificates.csv</code> and <code>quad_audit.py</code> alongside it. The standard-library script uses the supplied words and two witness masks per row. It reconstructs the classifications and all optimal multiplicities without consulting the CSV's orbit-size column. These are finite exhaustive Python checks. The program takes about two to three seconds on the test machine.

<a id="quad-quadraticfrontier"></a>

### 6.27  From quadratic dispersal to multiplicity, and the limits of fixed test suites

Let $N=2^n$, $D(k)=1+k+\binom{k}{2}$, and $K\ge n\ge1$. A variety is a common zero set in $`\mathbb F_2^n`$ of Boolean polynomials of degree at most two. A threshold-$`s`$ disperser has both colors on every such variety of at least $s$ points. The repository's count extractor requires at least $b$ points of each color on each such variety.

Three conclusions hold at the repository's actual equation budget.

1. A threshold-$`s`$ disperser already has $\Omega(\log^2 s)$ points of each color on every variety of size at least $3s$. More generally, among sufficiently large varieties the minority count grows at least linearly in the variety's size, with coefficient $`(1/8-o(1))\log_2^2(s)/s`$. The $\log^2s$ order at a constant multiple of $s$ is sharp in general.
2. If $s\le A n^3$ for a constant $A$, then for every fixed $`\alpha\gt 0`$ both colors occupy a positive constant fraction of **every** quadratic variety of size at least $2^{\alpha n}$, for all sufficiently large $n$. The same function gives the relative guarantee, including on varieties without a large affine subspace.
3. For any prescribed polynomial number of point sets of size at least $s=\Theta(n^3)$, a single member of a deterministic polynomial-size list achieves a $1/16$ share for each color in all the tests. Every member is itself quadratic and therefore fails full dispersal on a one-equation variety. The same conclusion holds for $2^{\Omega(\log^2 s)}$ predeclared tests using a larger explicit list. This distinguishes strong finite sample performance from the universal property.

The first two statements apply to any genuine disperser. They do not select such a function uniformly. The third constructs the list and a deterministic search procedure given the specified tests.


<a id="quad-quadraticfrontier--exact-predicate-and-closure"></a>

#### Exact predicate and closure

The Lean theorem quantifies over every list of at most $K$ equations; the bound it uses is $102n+50\le50K$. If $s\ge1$ and $4s\le2^t$, every $f$ at Hamming distance strictly less than $b$ from a count extractor $h$ satisfies $`61n\le20C_{B_2}(f)+102t`$. Every nonempty quadratic zero set can be given by at most $n$ equations. For any presentation, $n$ independent uniformly random linear combinations keep a particular outside point with probability $2^{-n}$, and the number of outside points is strictly less than $2^n$. Thus some choice keeps none. The empty set uses the constant-one equation. This permits intersecting with more affine or quadratic conditions in all arguments below. [Lean definitions](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/394c54ac464d51823a5c2a801081b895d94c9444/McspLean/WeightedQuadElim.lean#L553-L571) · [Lean Hamming-ball conclusion](https://github.com/nameonething/mcsp-circuit-bounds-lean/blame/add7a5a1e0fdc75fa4f6e5c463748f44db574db5/McspLean/WeightedQuadElim.lean#L15948-L15962)

Write $`\nu(x)=(1,x_i,x_ix_j:i\lt j)`$, with its evident linear-coordinate ordering. The quadratic closure of $S$ consists of the $x$ for which $\nu(x)$ is in the span of the $\nu(y)$ for $y\in S$. This follows by linear duality. We use the sharp punctured Reed–Muller rank bound: any set of at least $2^\ell$ binary points has degree-two evaluation rank at least $D(\ell)$, for $\ell\ge0$. A full $`\ell`$-flat attains equality. [Golovnev, Guo, Hatami, Nagargoje and Yan on Hilbert functions and degree closures](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.41) · [Ben-Eliezer, Hod and Lovett on binary evaluation rank](https://eccc.weizmann.ac.il/report/2008/080/revision/1/download/)


<a id="quad-quadraticfrontier--sharp-absolute-multiplicity-under-a-constant-change-in-threshold"></a>

#### Sharp absolute multiplicity under a constant change in threshold

Let $V$ be any variety and $A$ the points of either one color in $V$. Choose a uniformly random quadratic $q$ in the linear space of all quadratics vanishing on $A$. For each $`x\notin\mathrm{cl}_2(A)`$ at least one such quadratic is nonzero at $x$, so $q(x)$ is uniform. For every choice of $q$, the legal variety $`V\cap\{q=1\}`$ has just the opposite color and therefore has at most $s-1$ points. Taking expectations gives

```math
|V\setminus\mathrm{cl}_2(A)|\le 2(s-1).
```

Consequently, if $v=|V|\ge T:=2(s-1)+2^\ell$, then the closure of each color has at least $2^\ell$ points. Its quadratic rank equals the rank of the color that spans it. Thus $|A|\ge D(\ell)$. Taking $`\ell=\lfloor\log_2 s\rfloor`$ proves the $3s$ claim. The argument also gives a certificate from a proposed failure: any $x$ outside the hull has an explicit separating quadratic found by Gaussian elimination. Conditional expectation over a basis of the annihilating space finds a quadratic covering at least half the outside points in time polynomial in a supplied full table.

For a size-dependent bound define $U=2T+\lceil\sqrt{2T}\rceil+1$. Any point set $W$ of size $v\ge U$ admits an affine bisection with both parts of size at least $T$. Indeed, averaged over all linear characters, the squared unsigned imbalance equals $v$ by orthogonality. Some linear form has imbalance at most $\sqrt v$ and $(v-\sqrt v)/2\ge T$. At $v=U$, the latter inequality follows from $c(c-1)\ge2T$ for $c=U-2T$, and $v-\sqrt v$ increases thereafter. Bisect recursively until each cell has between $T$ and $U-1$ points. Every cell is the original variety intersected with an affine flat. The number of cells is at least $\lceil v/(U-1)\rceil$. Therefore

```math
\min_{i=0,1}|V\cap h^{-1}(i)|
\ \ge\ D(\ell)\left\lceil\frac{v}{U-1}\right\rceil
\qquad(v\ge T).
```

As $s\to\infty$, take $`\ell=\lfloor\log_2(s/\log_2 s)\rfloor`$. Then $T=(2+o(1))s$, $U=(4+o(1))s$, and $`D(\ell)=(1/2+o(1))\log_2^2 s`$. For a requested absolute radius $b$ one may use the new support threshold

```math
s_b=\max\left(T,\ (U-1)\left(\left\lceil b/D(\ell)\right\rceil-1\right)+1\right).
```

This is $O(s+b s/\log^2 s)$. In particular any polynomial radius is compatible with a polynomial change in support threshold and the logarithmic loss in gate elimination. The repository's iterated radius lemma spends extra polynomials and can multiply the threshold by a factor $n+1$ at each step. [Repository amplification](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/WeightedQuadElim.lean)

**Sharpness on one legal variety.** For sufficiently large $n$, take $s\ge2nD(n)+4$ with $8s\le2^n$. Choose a $`k`$-flat $`U_0`$ with $4s\le2^k\lt 8s$. There is a set $`A_0\subseteq U_0`$ of $O(k^2)$ points meeting every binary quadratic zero set of relative size at least $1/16$ in that flat. One explicit choice is the support of the sum of two independent, sufficiently small constant-bias distributions on $`\mathbb F_2^k`$. Constant-bias sets of size $O(k)$ are explicit. Viola's theorem makes the two-summand distribution fool the signed expectation of every quadratic to within, for example, $1/32$ by using a sufficiently small fixed input bias. The indicator of any quadratic zero system is the average of the signs of the linear combinations of its equations. The distribution then estimates its density to the same additive accuracy and hits every set of density at least $1/16$. [Viola, Theorem 2](https://www.cs.columbia.edu/~viola/papers/d.pdf) · [Ta-Shma, explicit balanced codes](https://www.cs.tau.ac.il/~amnon/Papers/T.STOC17.pdf)

Color $`A_0`$ one and $`U_0\setminus A_0`$ zero. For large $s$, $`|A_0|\lt s/2`$. Independently color the remaining ambient points by fair bits. Every legal $V$ with $|V|\ge s$ either has at least $s/2$ rows in $`U_0`$ or at least $s/2$ outside it. In the first case the restricted variety has relative density greater than $1/16$, so both colors occur. In the second the chance of a monochromatic variety is at most $2^{1-s/2}$. Compression gives at most $2^{nD(n)}$ ambient presentations. The union bound is less than one, so a global disperser with this prescribed flat exists. Its minority on $`U_0`$ has only $O(\log^2 s)$ rows. This proves sharpness of the order at a constant rescaling, including when $s=\Theta(n^3)$. The extension outside the flat is existential.


<a id="quad-quadraticfrontier--constant-relative-minority-on-exponentially-large-varieties"></a>

#### Constant relative minority on exponentially large varieties

We first sharpen the cubic monochromatic-set construction to retain its dependence on density. Fix $C\ge1$ and put $\eta=1/(100C)$. For all sufficiently large $m$, every subset $`B\subseteq\mathbb F_2^m`$ of density $p\ge2^{-\eta}$ contains a quadratic zero set with more than $Cm^3$ points. [Prior cubic construction and quadratic interpolation](page-3.md#quad-cubicthreshold)

Choose a power of two $`D_0=2^d`$ in $`(m/(8\eta),m/(4\eta)]`$. A random affine $`d`$-cube, allowing dependent directions, lies entirely in $B$ with probability at least $`p^{D_0}`$. Here is a direct induction. For fixed first $j$ directions let $g(z)$ indicate that all $2^j$ translates from $z$ lie in $B$. Drawing the next direction and the base point uniformly gives average $g(z)g(z+v)$ equal to $`(\mathbb E_z g)^2`$. Jensen's inequality proves the claim from $j=0$. The probability the $d$ directions are dependent is at most $`D_0/2^m`$ by exposing them in order. Since $`p^{D_0}\ge2^{-m/4}`$, some independent directions give a quotient in which completely contained cosets have density $\rho\ge2^{-m/4-1}$.

In this quotient a space $W$ of dimension at most $m/4+O(\log m)$ can cover every coset by translates of the set of complete cosets. To see this, adding direction $v$ replaces the uncovered set $H$ by $H\cap(H+v)$. Some direction at most squares the uncovered density. After $`j=\lceil\log_2((m+1)/\rho)\rceil`$ steps the remaining density is at most $\exp(-\rho 2^j)\lt 2^{-m}$, hence zero. Choose a complement $Z$ to $W$, of dimension $z\ge3m/4-O(\log m)$, accounting also for the $`d=O_C(\log m)`$ original directions. In $Z$ take the points with at most one nonzero coordinate in each of two nearly equal blocks. Pairwise same-block products being zero defines this grid by quadratics, and its size is at least $z^2/4$. On it every binary labeling is induced by a quadratic: the affine indicators of the allowed symbols in each block multiply to a point indicator. For each grid point choose a translating witness in $W$ for which the coset is complete. Interpolate each coordinate of this witness by a quadratic. The graph of those equations over the grid, pulled back from the quotient, is entirely in $B$. It has at least

```math
D_0 z^2/4\gt (9/512-o(1))m^3/\eta\gt Cm^3
```

points. The construction needs no efficient membership test for $B$ beyond the stated density implication.

Now let $V$ be any legal variety of size $v$, put $`k=\log_2 v`$, and suppose $`s\le C_0 k^3`$, where $`C_0\ge1`$ is fixed. The following argument applies for sufficiently large $k$. Set $`C=2C_0`$, $\eta=1/(100C)$, $`\rho_0=1-2^{-\eta}`$, $`t_0=\lceil 2/\rho_0\rceil`$, and $`\delta_0=\rho_0/(4t_0)`$. Hash into $q=2^m$ buckets with $`m=\lfloor\log_2(v/t_0)\rfloor`$, so the mean number of points per bucket is $`\mu=v/q\in[t_0,2t_0)`$. A uniform affine map has pairwise independent values on distinct points. For each bucket the occupancy has variance at most $`\mu`$, and its probability of being empty is at most $`1/\mu`$. Some affine map $`\pi`$ therefore has fraction of empty buckets at most $`1/t_0`$.

If one color occupies at most $`\delta_0 v`$ rows of $V$, the fraction of buckets meeting it is at most $`\delta_0\mu\le2t_0\delta_0`$. Thus the nonempty buckets containing only the other color have density at least $`1-1/t_0-2t_0\delta_0\ge2^{-\eta}`$. Since $`m=k-O_{C_0}(1)`$, eventually $`Cm^3\ge C_0 k^3\ge s`$. The density construction gives a quadratic variety $W'$ of more than $Cm^3$ clean buckets. The pullback $V\cap\pi^{-1}(W')$ is a legal monochromatic quadratic variety and has at least $|W'|$ points, a contradiction. Both colors must have share greater than $`\delta_0`$. In particular for $s\le A n^3$ and $v\ge2^{\alpha n}$ one may take $`C_0=\max(1,A/\alpha^3)`$. No parametrization of the variety is assumed.


<a id="quad-quadraticfrontier--an-explicit-quadratic-list-that-passes-predetermined-tests"></a>

#### An explicit quadratic list that passes predetermined tests

Let $4\le s\le2^{n-1}$, $`k=\lfloor\log_2(s/2)\rfloor`$, and $1\le r\le D(k)$. There is an explicit list of at most $4D(n)^2 2^{2r}$ quadratic functions, with multiplicities. For **any** $J$ fixed sets of size at least $s$, at least one function has both colors on a fraction at least $1/16$ of each set whenever

```math
8J\,2^{-(1-H_2(1/4))r}\lt 1.
```

Here $`H_2`$ is binary entropy. Since $`1-H_2(1/4)\gt 3/16`$, $8J\lt 2^{3r/16}$ suffices. For $s=\Theta(n^3)$, $J=n^a$ and any fixed $a$, choose $`r=O_a(\log n)`$; the list and its complete enumeration have polynomial size in $n$. Alternatively choose $r=D(k)=\Theta(\log^2 s)$, giving $J=2^{\Omega(\log^2s)}$ and list enumeration in time $2^{O(\log^2 n)}$ for this $s$. This second scale is polynomial in full table length $2^n$.

For the construction, take a $`2^{-r}`$-biased distribution over the $D(n)$ binary quadratic coefficients. An elementary implementation uses $q=2^m$ and two field elements $\alpha,\beta$. For a coefficient-test vector $v$ split its bits into $`m`$-bit coefficient blocks to define $`p_v(X)`$ over $`\mathbb F_q`$. The sampled coefficient mask $c$ is specified by $`\langle c,v\rangle=\langle\beta,p_v(\alpha)\rangle`$, a binary dot product on the right. Choose $m\ge1$ minimally with $(\lceil D(n)/m\rceil-1)2^r\le q$. A nonzero $v$ gives a nonzero polynomial, and averaging over $\beta$ gives zero expectation unless $\alpha$ is a root. Therefore each nonempty parity has absolute bias at most $2^{-r}$. The list has $q^2\le4D(n)^2 2^{2r}$ entries. A field representation can even be obtained by enumerating monic polynomials and checking divisors, in time polynomial in $q$. Each list member is $`h_c(x)=\langle c,\nu(x)\rangle`$. [Alon, Goldreich, Håstad and Peralta on small-bias spaces](https://www.wisdom.weizmann.ac.il/~/oded/p_aghp.html)

In any $`v`$-point test set with $v\ge s$, extract disjoint batches of $r$ independent Veronese rows while the remainder has at least $2^k$ points. The rank bound permits each step. The batches cover at least $v/2$ rows. On a fixed independent batch, every $`r`$-bit pattern is the inverse image of a codimension-$`r`$ affine subspace of coefficients. The Fourier expansion of its indicator has absolute coefficients summing to one; hence each pattern has probability at most $2^{-r}+2^{-r}$. At most $`2\cdot2^{H_2(1/4)r}`$ patterns have either color fewer than $r/4$ times. If a whole test has fewer than $v/16$ of one color, at least half its batches are bad, since the other batches each contribute at least $r/4$ of each color. Markov's inequality on the fraction of bad batches, followed by a union bound over tests, proves the displayed statement.

Nevertheless every member fails the actual disperser property: one of the two single-equation fibers $`h_c(x)=i`$ has at least $2^{n-1}$ points. Thus a predeclared polynomial-size test suite, even if it contains exact legal systems and demands relative balance, cannot certify a table against all legal systems. Given a collection of sets printed in full, one can enumerate the list and select a passing member deterministically. Given polynomially many supplied samples of $s$ distinct points from each variety, the same procedure certifies an absolute minority count of at least $s/16$ on each supplied variety. Relative counts on an entire implicit variety generally require more information. One can enumerate its rows in time polynomial in $2^n$ per system. The result allows adaptive, candidate-specific proofs or tests; for a quadratic table one can recover its coefficients on the weight-at-most-two rows and then test its own fiber.


<a id="quad-quadraticfrontier--literature-boundaries-and-finite-replay"></a>

#### Literature boundaries and finite replay

Dvir, Kollár and Lovett bound intersections with varieties of bounded geometric degree and fixed dimension. A system of many binary quadratics can have exponentially large geometric degree, and the needed coloring must place points of each color in every large binary point set. Guo, Volk, Jalan and Zuckerman assume a sufficiently large field and nondegeneracy in their extractor for images of varieties. A Veronese lift here gives an intersection of a linear subspace with the lifted Boolean cube; its uniform distribution generally does not fill that linear subspace. The November 2026 quadratic-source extractor assumes the source is the image of hidden uniform bits under a quadratic map. None of these hypotheses supplies a general polynomial-cardinality common-zero construction over $`\mathbb F_2`$. [Dvir, Kollár and Lovett](https://arxiv.org/abs/1203.4532) · [Guo, Volk, Jalan and Zuckerman](https://arxiv.org/abs/2211.14497) · [Chandrasekaran, Goodman and Zuckerman](https://arxiv.org/abs/2611.07266)

Li and Zuckerman do construct explicit extractors for binary common-zero sources at sufficiently high linear entropy. Golovnev and Gurumukhani distinguish unrestricted quadratic-variety dispersers from their lower bound for oblivious degree-two decision trees. The preceding results give a stronger consequence of actually attaining the cubic support threshold, and a limitation on fixed finite tests. They leave construction at that threshold open. [Li and Zuckerman, Theorem 2.3](https://eccc.weizmann.ac.il/report/2018/110/download/) · [Golovnev and Gurumukhani](https://arxiv.org/abs/2609.22732) · [Golovnev and Kulikov on quadratic dispersal and circuit lower bounds](https://golovnev.org/papers/weighted.pdf)

Run `python -B check_quadratic.py`. The four-bit audit enumerates all 65,536 point subsets and all 43,192 quadratic closures. It confirms the sharp first threshold eight for the specified table `0x017f` and verifies the closure inequality for both colors on every variety. The projection test checks 21,943 clean-bucket pullbacks across 5,536 colored legal three-bit source varieties. In six bits, 16,050 of 16,384 listed seeds achieve both $1/16$ shares on all 652 predeclared legal tests of size at least 20. The first such seed, $(1,3)$, encodes coefficient mask `0x20c183` and is monochromatic on a 32-point single-equation fiber. This small fixture tests the distinction directly. At $n=1024,s=n^3$, the conservative analytic inequality already covers any prescribed $2^{78}$ tests. [Executable checks](../../sources/rounds-4-7.md#src-round7-quadratic-check-quadratic-py)

<a id="quad-six-bit-example"></a>

### 6.28  Exact quadratic extractor thresholds for a six-bit cubic

Let $`F=\mathbb F_2[z]/(z^6+z+1)`$ and let $`h(x)=\mathrm{Tr}_{F/\mathbb F_2}((z+1)x^7+zx^3)`$. Number field elements by their six polynomial-basis bits, with the constant coefficient in bit 0. Then $h$ has degree 3, has 32 ones, and has truth word `0xc2f161c47adf83b0` with $h(x)$ in bit $x$.

For this table, **every common zero set of quadratics containing at least 24 points meets both colors. Every such set containing at least 26 points meets each color at least twice. Both thresholds are sharp.** They hold for arbitrarily many equations. Each matching example below uses three equations, so the exact thresholds hold for every equation budget $K\ge3$. In particular they hold at $K=14$, the smallest budget satisfying $102n+50\le50K$ at $n=6$. These are finite, candidate-specific results. The gate inequality at this arity and these thresholds gives no positive lower bound. [Repository definitions and theorem](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/WeightedQuadElim.lean)


<a id="quad-six-bit-example--the-boundary-examples"></a>

#### The boundary examples

In the binary coefficient mask of a quadratic, bit 0 selects the constant, bits 1 through 6 select $`x_0,\ldots,x_5`$, and the remaining 15 bits select $`x_ix_j`$ in lexicographic order on $0\le i\lt j\lt 6$. The listed polynomials all vanish on the listed set and their common zero set equals it, as can be checked at all 64 inputs.

| Zero-set mask | Quadratic coefficient masks | Zeros of $h$ | Ones of $h$ |
|---|---|---:|---:|
| `0x390e1e3284205849` | `0x38eb2`, `0x231694`, `0x19ff68` | 23 | 0 |
| `0xc09061c47a4883b0` | `0x6e019`, `0x398742`, `0x245880` | 0 | 23 |
| `0xc01061c47a5b8334` | `0x1ec07d`, `0x398742`, `0x245880` | 1 | 24 |


<a id="quad-six-bit-example--how-the-upper-bounds-are-certified"></a>

#### How the upper bounds are certified

Write $`\nu(x)=(1,x_i,x_ix_j)\in\mathbb F_2^{22}`$ in the same order. For a selected set $S$, the common zero set of all quadratics vanishing on $S$ consists exactly of the inputs $y$ for which $\nu(y)$ belongs to the linear span of $\nu(S)$. This follows by taking the orthogonal complement twice. In particular, a subset of a color class can be contained in a monochromatic quadratic variety exactly when this span contains no opposite-color row. Taking the largest such subset gives the size of the largest monochromatic variety, since taking its closure can never shrink it.

Fix one color and list its 32 elements in increasing input order. The map $`\phi:\mathbb F_2^{32}\to\mathbb F_2^{22}`$ sends each indicator of an individual listed element to its feature row. Both colors give rank 22. A subset $S$ spans a target $w$ exactly when $S$ contains the support of some vector in $\phi^{-1}(w)$. Each target therefore contributes a coset of $2^{10}$ supports. For monochromatic sets, the 32 opposite rows give 32,768 forbidden supports. The checker verifies each representation by direct binary addition of the selected feature rows.

For the two-of-each-color condition, consider a set with exactly one point $z$ of its minority color. Start with $z$ and allow any selection from the 32 majority points. For every other minority point $o$, the selection must span neither $\nu(o)$ nor $\nu(o)+\nu(z)$. This follows by considering the two possible coefficients of $\nu(z)$. There are 62 distinct targets and 63,488 forbidden supports. Monochromatic sets are covered separately by the preceding computation.

For both calculations, split the 32 selectable majority points into two blocks of 16. For each possible right-block cardinality $t$, enumerate every right choice of that size. For a forbidden support $(A,B)$, mark every right choice containing $B$ at index $A$. A left choice $L$ gets the union of marks at all $A\subseteq L$, computed by the binary subset transform. An unmarked right choice exists exactly when $L$ extends to a valid selection with right weight $t$. Maximizing $|L|+t$ thus checks every selection implicitly. Right weights are processed in descending order, and the remaining weights are discarded only if $16+t$ cannot improve the attained maximum. The monochromatic computation also compares this transform directly with span membership on every subset of an 11-point fixture.

Two affine permutations preserve the calculation up to swapping the colors. Each pair below gives the translation $a$ and the six columns $`c_i`$ of $`x\mapsto a+\sum_i x_ic_i`$, in the same six-bit indexing as the truth table.

| $a$ | $`c_0,\ldots,c_5`$ |
|---:|---|
| 9 | 48, 20, 53, 51, 50, 27 |
| 16 | 41, 47, 44, 8, 16, 32 |

The checker verifies bijectivity and the color swap at every input for both permutations. Affine substitution preserves the degree bound and hence preserves the family of varieties. The generated group partitions the possible exceptions into 12 orbits. The exact maximum variety size, including the indicated exception, is as follows.

| Orbit representative | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 14 | 18 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum size | 24 | 24 | 25 | 24 | 24 | 24 | 24 | 24 | 24 | 23 | 24 | 24 |

Taking the largest of these values and the two monochromatic maxima gives 25. Consequently `QuadExtractor K 26 2 h` holds for every $K$, and the 25-point example rules out threshold 25 for $K\ge3$. In particular, changing any single output bit leaves a function meeting both colors on every quadratic variety of at least 26 points.


<a id="quad-six-bit-example--replay"></a>

#### Replay

Run the following commands in this directory with standard-library Python 3.10 or later. Both commands reconstruct the table, recompute the optimizations, verify the examples by direct evaluation, and compare deterministic results with the corresponding JSON. The second command also recomputes the monochromatic maxima. The JSON files record each examined right weight, the maximum compatible left weight, witness equations and point masks.

```console
python -B sixbit_closure.py
python -B sixbit_robust.py
```

<a id="quad-cubecertificates"></a>

### 6.29  Independent certificates from affine cubes

The balanced six-input truth word 0xc2f161c47adf83b0 has exact first passing threshold 24 for one point of each color, and 26 for two points of each color, at every equation budget K ≥ 3. The upper bounds hold for any number of binary quadratic equations. The stored witnesses immediately below both thresholds use three. The word gives the values in increasing binary address order, with the least significant bit at address zero. The companion six-bit enumeration computes it independently from the field trace formula.

For each color separately let A be its 32 addresses. The eight vertices of an affine three-dimensional cube have zero sum under every quadratic evaluation. One way to see this is to parametrize the cube by three bits. Each monomial of degree at most two sums to zero modulo two on the full three-bit domain. Thus if seven vertices of such a cube lie in a quadratic variety, its eighth vertex also lies in the variety. This applies to any common zero set by considering its equations one at a time.

The independent checker enumerates the 1,395 three-dimensional binary linear subspaces of six-space, and all eight cosets of each. For each cube that has seven vertices in A, the remaining vertex has the opposite color. There are 272 different seven-element subsets for each choice of A. A monochromatic variety inside A must omit at least one member of every such subset. Give each of the 32 addresses a Boolean inclusion variable and require at least 24 selections. Include one all-negative clause per seven-element subset. The result has 1,399 clauses and is UNSAT for each color. The two supplied LRAT proofs respectively have 13,366 and 15,233 actions. The checker also verifies the XOR identity on the complete vector of all 22 square-free monomials for each used cube.

For at most one minority point, give each of the other 32 addresses a Boolean inclusion variable and allow at most one to be selected. A 26-point variety must select at least 25 points in A. Seven selected A-vertices of a cube force its opposite-color vertex. In any cube with six A-vertices and two opposite-color vertices, selecting all six and either one of the other two would force the second, exceeding the allowance. Add those clauses and the pairwise constraints for the single minority. There are 272 seven-point relations and 2,288 marked six-point relations per color. The two formulas each have 4,192 clauses. Their respective LRAT proofs have 26,831 and 28,204 actions. Every proposed violating variety would satisfy the corresponding formula. These cube restrictions alone suffice to prove the upper bounds.

CaDiCaL 2.1.2 produced the four certificates. The replay regenerates all clauses and executes the soundness-proved LRAT checker in Lean 4.36.0. The translation from common quadratic zero sets to these necessary cube constraints is the mathematical argument above. Independent exhaustive span calculations and explicit polynomial systems attain the lower sides of both thresholds.

The field formula uses F₆₄ = F₂[z]/(z⁶+z+1) and h(x)=Tr((z+1)x⁷+zx³). This success is finite. If the same coefficients are embedded in F₂ⁿ with 12 dividing n, the subfield F₂^(n/2) contains F₆₄. For x in that subfield the polynomial value is also in the subfield, and its relative trace from a degree-two extension is zero. The function vanishes on this n/2-dimensional binary linear space, which precludes polynomial support thresholds along that extension.

More generally, write E/F for a quadratic extension of finite binary fields and take nonzero a,b in E. If b⁷/a³ lies in F, the trace of a x⁷+b x³ vanishes on the scaled subfield (b²/a)F. Indeed, scaling x by b²/a gives coefficients (b⁷/a³)² and b⁷/a³, both in F. The observation identifies an explicit class of unsuccessful continuations of the tested field formula.

From the extracted release run

    python -X utf8 round7/sixbit/verify_sixbit_lrat.py
    python -X utf8 round7/sixbit/verify_sixbit_lrat.py --minority 1

These commands require Lean 4.36.0 and the saved proofs. They do not need CaDiCaL. The --emit option prints the corresponding DIMACS inputs without running Lean.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 4](page-4.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 5 of 5 · [The affine record attempt →](../07-affine-record.md)

<!-- navigation:end -->
