<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

[← Page 3](page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 4 of 5 · [Page 5 →](page-5.md)

# Part 6. Quadratic varieties, finite witnesses and explicit extraction

<!-- navigation:end -->

<a id="quad-algebraicfrontier--a-necessary-lower-bound-on-boolean-algebraic-degree"></a>

#### A necessary lower bound on Boolean algebraic degree

Write each function as its unique multilinear polynomial on the Boolean cube. Suppose $f$ has degree $d$. For integer $a\ge0$ put

```math
T(a,d)=\sum_{j=0}^{\min(a,d-1)}(d-j){a\choose j}.
```

**Flat extension.** If $`n-a\gt T(a,d)`$, every $`a`$-dimensional affine flat on which $f$ is constant extends to an $`(a+1)`$-dimensional one of the same color. This is the binary-field specialization of the normality argument of Cohen and Tal. The following proof gives the finite inequality used here. [Cohen and Tal, Theorem 1 and §3.1](https://arxiv.org/abs/1404.0654)

Change affine coordinates to write the flat as $`\{(u,0):u\in\mathbb F_2^a\}`$. Multilinear degree cannot increase under this substitution. If the constant color is $c$, expand

```math
f(u,w)+c=\sum_{J\subseteq[a]}u_J\,a_J(w).
```

Each coefficient vanishes at $w=0$, has degree at most $d-|J|$, and is zero identically for $|J|\ge d$. The indicator that all these coefficients vanish is the product of $`1+a_J(w)`$ over the remaining indices. Its degree is at most $T(a,d)$. Every polynomial on $n-a$ bits of smaller degree has even Hamming weight, since each of its monomials does. The indicator is one at zero, so it equals one elsewhere. That nonzero $w$ gives the second parallel copy needed for the extension.

Let $`k=\lceil\log_2 s\rceil\ge1`$, with $K\ge n-k$. An affine $`k`$-flat is cut out by $n-k$ affine equations. Starting at any singleton, the extension rule would construct a monochromatic $`k`$-flat if $`n-k+1\gt T(k-1,d)`$, because the right side increases with the current dimension. Consequently every disperser must satisfy

```math
n-k+1\le T(k-1,d).
```

For $`k=C\log_2 n+O(1)`$ with fixed $`C\gt 1`$, the binomial tail bound applied to $T(k-1,d)$ gives

```math
d\ge\bigl(C H_2^{-1}(1/C)-o(1)\bigr)\log_2 n,
```

where $`H_2`$ is binary entropy and its inverse uses $`[0,1/2]`$. Indeed, for $d/k\le p\lt 1/2$, $`T(k-1,d)\le d\,2^{kH_2(p)}`$. Every fixed $p$ with $`CH_2(p)\lt 1`$ contradicts the necessary inequality for large $n$. At $C=3$, the coefficient is $`3H_2^{-1}(1/3)=0.1844714\ldots`$. This excludes all fixed-degree candidates at polynomial support thresholds, including field traces of powers with bounded binary Hamming weight. The weaker target $s=2^{o(n)}$ permits larger monochromatic flats and has a different degree obstruction.

**Distance from a low-degree candidate.** Put $m=k+T(k-1,d)$ and suppose $m\le n$. For any given degree-$`d`$ polynomial $P$, partition the input cube into the $2^{n-m}$ cosets of a fixed $`m`$-dimensional subspace. The extension proof applied to $P$ restricted to each coset gives a monochromatic $`k`$-flat there. Any target disperser must differ from $P$ on at least one row in each coset, so its Hamming distance from $P$ is at least $2^{n-m}$. For fixed $d\ge2$ and $s=\Theta(n^3)$, this is $`2^{\,n-O_d((\log n)^{d-1})}`$ edits. Cohen and Tal also treat distance from low-degree functions in Corollary 4. [Cohen and Tal](https://arxiv.org/abs/1404.0654)


<a id="quad-algebraicfrontier--a-short-seed-evaluator-of-roughly-half-the-entropy-in-degree"></a>

#### A short-seed evaluator of roughly half the entropy in degree

The construction combines polynomial evaluation as a family of linear hash maps, a punctured Reed–Muller rank bound, and an almost independent coefficient distribution. The published low-degree extractor results give related **random** polynomial bounds. The calculation below also controls the running time per output bit when the degree grows logarithmically. [Alrabiah, Goodman, Mosheiff and Ribeiro, Corollary 1](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.38) · [Golovnev, Guo, Hatami, Nagargoje and Yan](https://arxiv.org/abs/2405.10277)

**Finite parameters.** Let $D=1+n+\binom n2$, $L=KD$, and $\lambda\ge1$. Let $s=2^k$ be the smallest power of two at least $8(L+n+\lambda+3)$, and suppose $s\le2^n$. Set $d=\lfloor k/2\rfloor$. There is an explicitly specified seeded function $`F_\sigma`$ of Boolean algebraic degree at most $d$. Its seed length is $O(s+\log n)$, and each output bit can be computed deterministically in time polynomial in $n+s$, given the seed. The probability is at least $1-2^{-\lambda}$ that, for **every** $V$ with $|V|\ge s$,

```math
\frac1{16}\ \le\ \Pr_{x\sim U_V}[F_\sigma(x)=1]\ \le\ \frac{15}{16}.
```

Here $`U_V`$ is uniform on $V$. Hence a successful seed satisfies the repository predicate with $b=\lfloor s/16\rfloor$. Its certificate of circuit hardness survives fewer than $b$ edits to the whole truth table. For $K$ specified above and $\lambda=O(n^3)$, this gives $`d\le1.5\log_2 n+O(1)`$, $s=\Theta(n^3)$, and $`g\ge3.05n-15.3\log_2 n-O(1)`$.

**Construction.** Choose $`m=\lceil\log_2(n\binom s2+1)\rceil`$ and $q=2^m$. Encode each $`x\in\mathbb F_2^n`$ in successive padded blocks of $m$ bits as the coefficients of $`p_x\in\mathbb F_q[Z]`$. For $`b\in\mathbb F_q`$, the map $`L_b(x)=p_x(b)`$ is binary linear. For every $`s`$-point set $S$, one of these maps is injective on $S$. Each unequal pair rules out at most $\lceil n/m\rceil-1$ field elements by the root bound, and the union of the excluded elements has size below $q$.

For each $b$, introduce the coefficients of a degree-$`d`$ multilinear polynomial $`P_b`$ on $m$ binary coordinates, and let

```math
F(x)=\bigoplus_{b\in\mathbb F_q}P_b(L_b(x)).
```

This has at most $`R=q\sum_{j=0}^{d}\binom mj\le q^2`$ coefficient bits, where a binomial coefficient with $`j\gt m`$ is zero. Since $q=O(ns^2)$, direct evaluation is polynomial in $n+s$. Every term has degree at most $d$ in $x$.

**Rank on $s$ rows.** For $S$ of size $s=2^k$, choose an injective $`L_b`$. Evaluation of all monomials of degree at most $d$ on the $s$ distinct images has binary rank at least

```math
r_k(d)=\sum_{j=0}^{d}\binom kj.
```

This is the sharp rank lower bound for Reed–Muller evaluation on a set of $2^k$ points, achieved by a $`k`$-flat. The evaluation matrix for $`F|_S`$ contains this block of columns, so it has rank at least $`r_k(d)`$, which is at least $s/2$ for our $d$. [Alrabiah et al., §1.2, discussion of Keevash–Sudakov](https://drops.dagstuhl.de/storage/00lipics/lipics-vol353-approx-random2025/LIPIcs.APPROX-RANDOM.2025.38/LIPIcs.APPROX-RANDOM.2025.38.pdf)

**Compressing the coefficient seed.** Over $`E=\mathbb F_{2^\ell}`$, with $`\ell=s+\lceil\log_2 R\rceil`$, draw independent uniform $\alpha,\beta$ and set coefficient $i$ to $\pi(\alpha\beta^i)$ for $0\le i\lt R$, where $\pi$ is any nonzero binary linear coordinate. For every nonempty coefficient subset, its parity has absolute bias at most $R/2^\ell\le2^{-s}$. Indeed, averaging over $\alpha$ kills the parity unless the corresponding nonzero polynomial in $\beta$ vanishes, which has probability at most $(R-1)/2^\ell$. Finite fields of characteristic two admit uniform polynomial-time construction. [Alon, Goldreich, Håstad and Peralta](https://www.wisdom.weizmann.ac.il/~/oded/p_aghp.html) · [Shoup](https://www.shoup.net/papers/detirred.pdf)

For an $`s`$-bit pattern, its inverse image in coefficient space is empty or an affine subspace of codimension $`r\ge r_k(d)`$. The parity-character expansion of its indicator has absolute coefficients summing to one. The seed therefore gives every individual pattern probability at most $`2^{-r}+2^{-s}\le2^{1-r_k(d)}`$. This estimate applies even though the attainable evaluation patterns may form a proper linear subspace.

**Simultaneous density.** Each system can be padded to $K$ quadratic equations, with $2^L$ possible descriptions using the square-free coefficients. For each qualifying variety, cyclically order its points lexicographically and take every consecutive window of $s$ points. Across all systems there are at most $2^{L+n}$ windows. Each point of a fixed variety occurs in exactly $s$ of its windows. A window with fewer than $s/16$ points of either color has one of at most $`2^{1+H_2(1/16)s}`$ patterns. By the individual pattern bound and a union bound the global failure probability is at most

```math
2^{L+n+2-(1/2-H_2(1/16))s}\ \le\ 2^{-\lambda},
```

since $`H_2(1/16)=0.33729\ldots\lt 3/8`$. Averaging the window densities now gives the stated density on the whole variety.

For any desired fixed statistical error $0\lt \delta\lt 1/2$, take $\rho=1/2-\delta$, choose $d$ so $`r_k(d)/s\ge(1+H_2(\rho))/2`$, and take $s$ a power of two at least $`2(L+n+\lambda+2)/(1-H_2(\rho))`$. The same calculation gives $`\Pr_{U_V}[F_\sigma=1]\in[\rho,1-\rho]`$. A binomial tail inequality gives $`d=k/2+O_\delta(\sqrt{k})`$. Exhaustively enumerating seeds and equation systems selects a successful seed deterministically in $2^{O(n^3)}$ time for fixed error and $\lambda=O(n^3)$.


<a id="quad-algebraicfrontier--which-published-results-supply-the-target"></a>

#### Which published results supply the target?

- **High-entropy binary varieties.** Li and Zuckerman extract from degree-$`r`$ varieties at entropy $`(1-1/c_r)n`$, for a constant $`c_r=\Theta(r^2 4^r)`$. Cohen and Tal's transfer from affine dispersers applies with a dimension guarantee that scales like $n/K$ for quadratics when its hypotheses hold. These statements leave the $`K\asymp 2.04n,\ k=O(\log n)`$ regime open. [Li and Zuckerman](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2019.72) · [Cohen and Tal, Theorem 6](https://arxiv.org/abs/1404.0654)
- **A genuinely applicable random low-degree theorem.** Alrabiah et al. give a random degree-$`d`$ polynomial that extracts from degree-2 variety sources for entropy $`k\ge Cd\,n^{3/d}`$, with error $2^{-\Omega(k/d)}$. Taking $d=4$ gives entropy $O(n^{3/4})$, polynomial evaluation per point given the coefficients, and the $3.05n-O(n^{3/4})$ circuit implication. It does not specify polynomial-time deterministic coefficient selection. [Alrabiah et al., §4, variety sources](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.38)
- **The November 2026 quadratic extractor.** Chandrasekaran, Goodman and Zuckerman explicitly extract at polylogarithmic entropy when the source is the *output* $P(U)$ of a quadratic map. Such a theorem directly supplies both colors on a variety that contains the support of one sufficiently entropic quadratic image. For arbitrary common zero sets, the companion BCH-curve argument gives an explicit variety of $2^{n/4}$ points cut out by $3n/4$ quadratics on lengths divisible by four. Overwriting extractor values on it changes every quadratic-image extraction error by at most $(7\cdot2^{-k})^{1/8}$. Thus an extractor with the published type of guarantee can still be constant on this variety. [Chandrasekaran, Goodman and Zuckerman](https://arxiv.org/abs/2611.07266)
- **Quadratic decision trees and larger fields.** Golovnev and Gurumukhani prove lower bounds on oblivious quadratic-query decision trees and identify general quadratic-variety dispersers as a further objective. Guo, Volk, Jalan and Zuckerman extract from certain polynomial images of varieties over sufficiently large fields under geometric hypotheses. The binary common-zero predicate above fixes the field to $`\mathbb F_2`$. [Golovnev and Gurumukhani](https://arxiv.org/abs/2609.22732) · [Guo, Volk, Jalan and Zuckerman](https://arxiv.org/abs/2211.14497)

The deterministic question left by the sampler is concrete. Choose its two field elements in time polynomial in $n$ for every sufficiently large $n$, and prove that its resulting sum of projected lookup polynomials has both colors on every qualifying zero set. Success would instantiate the weighted gate-elimination theorem with an explicit family. The ordinary scalar MCSP reduction in Levin's question would still require a separate hardness argument. Independent gate-elimination methods have already given a $3.1n-o(n)$ unrestricted bound for explicit functions. [Li and Yang](https://doi.org/10.1145/3519935.3519976)

**Finite checks.** The accompanying <code>check_degree_bounds.py</code> enumerates all 32,768 five-input quadratic tables constant on a fixed line and finds a same-color plane extending it in each case. Every one of the 12,870 eight-point subsets of the four-bit cube has degree-two evaluation rank at least seven, and this minimum occurs. On a 20-point subset of $`\mathbb F_{16}^2`$, each of the 4,845 four-point samples is separated by at least ten of the sixteen linear hash maps. The concatenated degree-one feature rank has minimum three. The asymptotic claims above are mathematical proofs and the new sampler has no Lean formalization here.

<a id="quad-candidateattack"></a>

### 6.19  Explicit candidates for quadratic-variety dispersal

Every Boolean coloring on $n$ inputs has a monochromatic quadratic variety of size at least $(1/4-o(1))n^2$. The construction below gives an explicit set of $(1/2-o(1))n^2$ inputs, **every subset of which** is itself a quadratic variety. The companion *The optimal threshold order for quadratic-variety dispersal* uses this interpolation property to improve the universal bound to $\Omega(n^3)$, matching the order of the known existence bound. A second construction gives an exponentially larger obstruction for functions obtained by postprocessing a quadratic extension norm. Its monochromatic variety has no four distinct points in an affine plane.


<a id="quad-candidateattack--the-target-in-the-lean-development"></a>

#### The target in the Lean development

For $N=2^n$, a list $P$ of Boolean degree-at-most-two polynomials defines $`V(P)=\{x:\forall p\in P,\ p(x)=0\}`$. The predicate *QuadDisperser* quantifies over every list of length at most $K$ with $|V(P)|\ge s$ and requires both colors on $V(P)$. The predicate *QuadExtractor* additionally requires **at least $b$ points of each color**. Here $b$ is an absolute count. At $b=1$ the two properties agree. The stored quadratic coefficient matrix allows duplicates and diagonal terms, so canonical squarefree ANFs represent precisely the same functions. [Lean definitions](https://github.com/nameonething/mcsp-circuit-bounds-lean/blob/4d54920b5c50025f35402ede8e4e23fbdc9ef823/McspLean/WeightedQuadElim.lean#L496-L575)

Suppose $102n+50\le50K$, $s\ge1$, and $4s\le 2^t$. If $h$ has the extractor property, every $f$ with truth-table Hamming distance strictly below $b$ from $h$ obeys $`61n\le20\,C(f)+102t`$ over the full binary basis. A threshold polynomial in $n$ would give a loss $O(\log n)$, and preserving the leading coefficient $3.05$ only needs $\log s=o(n)$. Existence follows in Lean for dispersers from $s\le2^n$ and $K(n^2+n+1)+1\lt s$. Golovnev and Kulikov formulated the common-zero-set problem and gave related gate bounds and an existence proof. Their numerical parameters differ from those in the repository. [Lean Hamming-ball theorem](https://github.com/nameonething/mcsp-circuit-bounds-lean/blame/add7a5a1e0fdc75fa4f6e5c463748f44db574db5/McspLean/WeightedQuadElim.lean#L15948-L15962) · [Golovnev and Kulikov](https://www.golovnev.org/papers/weighted.pdf)

In this parameter regime $K\ge n$. On the Boolean cube, every nonempty quadratic variety already has a presentation by at most $n$ equations. If the initial list has length $L$, take $n$ independent uniform binary linear combinations. A point outside the variety has a nonzero $`L`$-bit residual vector, so its probability of surviving is $2^{-n}$. There are fewer than $2^n$ outsiders, giving an expected number of survivors strictly below one. Some list has none. The empty variety uses the constant equation $1=0$ for $n\ge1$. Given an evaluated table of residual vectors, conditional expectation makes the compression deterministic in time polynomial in $N,n,L$. This running time applies to a *given* variety.


<a id="quad-candidateattack--a-quadratic-variety-on-which-every-labeling-can-be-interpolated"></a>

#### A quadratic variety on which every labeling can be interpolated

Choose integers $r,m$ with $r\le 2^m$ and $r+m\le n$. Set any remaining inputs to zero. In $`F=\mathbb F_{2^m}`$ choose distinct tags $`\alpha_1,\ldots,\alpha_r`$. An input consists of bits $`x_1,\dots,x_r`$ and $m$ bits for $d\in F$. Put
```math
\sigma_1(x)=\sum_i\alpha_i x_i,\qquad
\sigma_2(x)=\sum_{i\lt j}\alpha_i\alpha_jx_i x_j .
```
Define $Y$ by the following field equations, reading each as $m$ binary coordinate equations:
```math
d=\sigma_2(x),\qquad
x_i\big(\alpha_i^2+\alpha_i\sigma_1(x)+d\big)=0
\quad (1\le i\le r).
```
Every binary equation has degree at most two. Each active tag is a root of the monic polynomial $`T^2+\sigma_1(x)T+d`$. Distinctness of the tags forces $\mathrm{wt}(x)\le2$. Conversely, the empty support gives $d=0$, a singleton with tag $u$ gives the polynomial $T(T+u)$, and a pair with tags $u,v$ gives $(T+u)(T+v)$. Thus $Y$ contains exactly one lift of every word of weight at most two, and
```math
L:=|Y|=1+r+\binom r2.
```

For any Boolean labeling $h$ on $Y$, a quadratic in $x$ alone interpolates it. Write $`h_0,h_i,h_{ij}`$ for its values on the lifted empty, singleton and pair supports. Take constant coefficient $`h_0`$, linear coefficients $`h_i+h_0`$, and mixed coefficients $`h_{ij}+h_i+h_j+h_0`$. Evaluation verifies the three cases. To cut out any subset of $Y$, adjoin the interpolated equation that vanishes on the desired rows. Compression gives at most $n$ scalar equations.

It follows that every coloring of the ambient cube has a monochromatic variety of cardinality at least $\lceil L/2\rceil$. More generally, for $b\ge1$ take all points of the majority color in $Y$ and up to $b-1$ of the minority color. This gives the necessary condition
```math
s\gt \min\big(L,\lceil L/2\rceil+b-1\big)
\quad\text{for }\mathrm{QuadExtractor}(K,s,b,h),\ K\ge n .
```
For large $n$ take $`m=\lceil\log_2 n\rceil`$ and $r=n-m$. Then $L=n^2/2-O(n\log n)$.

The construction is asymptotically optimal *for the size of such an interpolation set*. If every subset of a set $Y'$ in the cube can be realized by quadratic equations, then for each $y\in Y'$ a presentation cutting out $`Y'\setminus\{y\}`$ contains at least one quadratic equal to one at $y$ and zero on the other points. The quadratic evaluation map on $Y'$ therefore spans every unit vector, implying $|Y'|\le1+n+\binom n2$. The larger monochromatic varieties in the companion proof use entire cosets over these interpolation points, which raises the lower bound to cubic order.


<a id="quad-candidateattack--a-norm-fiber-that-escapes-affine-plane-tests"></a>

#### A norm fiber that escapes affine-plane tests

Let $q=2^m$, $`E=\mathbb F_{q^2}`$ and $`F=\mathbb F_q`$. For any map $`H:F\to\{0,1\}`$ consider $h(x)=H(x^{q+1})$ on $n=2m$ bits. For any $c\ne0$, the fiber
```math
V_c=\{x\in E:x^{q+1}=c\}
```
has $q+1$ elements by cyclicity of $E^\times$ and surjectivity of the norm. It is a common zero set of $m$ Boolean quadratics. Indeed $x\mapsto x^q$ is binary linear, multiplication is bilinear, and the norm takes values in the $`m`$-dimensional subfield. The candidate is constant on $`V_c`$ for **every** choice of the outer map. Thus even $s=2^{o(n)}$ cannot work for this family along the even arities. Changing the output on at most $b-1$ points there still leaves fewer than $b$ points of the other color.

In addition, every nonzero sum of two distinct elements of $`V_c`$ has just one unordered representation within $`V_c`$. If $`x,x+t\in V_c`$ with $t\ne0$, subtraction of the norm equations gives $x^qt+xt^q=t^{q+1}$. On dividing by $t^{q+1}$ we have $u+u^q=1$ for $u=x/t$, while $uu^q=c/t^{q+1}$. Consequently $u$ is a root of $U^2+U+c/t^{q+1}$. The only possible roots are the pair $u,u+1$. A binary affine plane would give two different pairs with the same sum. This supplies a large allowed variety containing no affine subspace of dimension two. The Sidon property of these conics is classical. [Sidon sets and affine conics](https://www.sciencedirect.com/science/article/pii/S0097316524001407)

There is a separate obstruction for a single trace monomial, even if it does not factor through the norm. Write $`h(x)=\mathrm{Tr}_{E/\mathbb F_2}(a x^e)+\ell(x)`$ with $a\ne0$, fixed positive integer $e$, and $\ell$ affine. If $\gcd(e,q+1)=1$, raising to the $`e`$th power permutes $E^\times/F^\times$. Choose $\gamma\ne0$ so that $a\gamma^e\in F^\times$. On the $`m`$-dimensional binary space $\gamma F$, the trace term vanishes because $E/F$ has degree two. Some level set of $\ell$ there is an affine variety of at least $2^{m-1}$ points. For every fixed $e$, the coprimality condition holds for infinitely many $m$ by taking $m$ a multiple of the order of $2$ modulo the odd part of $e$ (all $m$ work when the odd part is $1$). For $e=7$, the powers of $2$ modulo $7$ are $1,2,4$, so all $m$ work. For the polynomial-size target there is also a broader obstruction from Cohen and Tal: any fixed-degree Boolean polynomial of degree $d\ge2$ is constant on some affine space of dimension $`\Omega_d(n^{1/(d-1)})`$. [Cohen and Tal](https://arxiv.org/abs/1404.0654)


<a id="quad-candidateattack--a-positive-guarantee-for-the-seventh-power-trace"></a>

#### A positive guarantee for the seventh-power trace

For $n\ge4$ let $`h(x)=\mathrm{Tr}_{\mathbb F_{2^n}/\mathbb F_2}(x^7)`$. Define
```math
T_n=\sqrt{N+4(N-1)\sqrt N}.
```
For **every** list of quadratic equations and its zero set $V$, each color appears at least $`(|V|-T_n)/2`$ times. In particular $`s\ge\lceil T_n+2b\rceil`$ suffices for the extractor property. Sharper lower bounds on the second-order nonlinearity of this trace monomial are known. The elementary derivation here shows how the correlation estimate feeds into the Lean property. [Gao, Kan, Li, Xu and Wang](https://arxiv.org/abs/2309.11229)

Fix any quadratic Boolean polynomial $Q$. For every nonzero direction $a$, the derivative $h(x+a)+h(x)$ has quadratic part
```math
\mathrm{Tr}\big(Bx^3+Cx^5\big),\qquad B=a^4+\sqrt a,\quad C=a^2 .
```
This follows by binomial expansion in characteristic two and $`\mathrm{Tr}(ax^6)=\mathrm{Tr}(\sqrt a\,x^3)`$. Adding the derivative of $Q$ changes only the affine part. For a point $z$ in the radical of the polar bilinear form, the trace pairing against every second input vanishes. Writing its coefficient via the inverse Frobenius and raising to the fourth power gives
```math
C^4z^{16}+B^4z^8+B^2z^2+Cz=0.
```
Since $C\ne0$, at most $16$ elements satisfy this equation. Hence the polar rank is at least $n-4$. For a quadratic function $g$ with radical of size $d$, squaring its unnormalized character sum gives magnitude squared at most $Nd$. Indeed each nonradical direction has an affine derivative with nonzero linear part, whose signed sum is zero. Consequently every nonzero derivative of $h+Q$ has absolute sum at most $4\sqrt N$. Applying the same differencing identity to $h+Q$ gives
```math
\left|\sum_x(-1)^{h(x)+Q(x)}\right|^2
\le N+4(N-1)\sqrt N.
```
Finally, the indicator of any common zero set is the average of the phases $`(-1)^{\sum_i\lambda_i p_i(x)}`$ over all binary coefficient vectors $\lambda$. Each exponent is quadratic. The unrestricted correlation sum for each phase is bounded by $`T_n`$, so the signed imbalance on $V$ obeys the same bound.

This is a polynomial-time point evaluator. One can choose the field representation uniformly in polynomial time in $n$ using deterministic finite-field construction in fixed characteristic, then use ordinary squaring, multiplication and trace. The guarantee is at threshold $O(N^{3/4}+b)$, too large for the desired gate constant. In fact a proof using only a uniform bound on individual quadratic correlations and the triangle inequality hits a square-root barrier for **every** Boolean output. Parseval for the $N$ linear characters gives at least one unnormalized correlation of magnitude $\sqrt N$ or larger. A sufficient bound below $s$ on all individual magnitudes would require normalized correlation below $s/N$. For polynomial $s$ this is $2^{-n}\mathrm{poly}(n)$, below the unavoidable $2^{-n/2}$. A sharper argument could exploit cancellation among phases or additional information about the zero set. [Shoup on deterministic field construction](https://www.shoup.net/papers/detirred.pdf)


<a id="quad-candidateattack--reproducible-exact-finite-checks"></a>

#### Reproducible exact finite checks

Run **check_algebraic_candidates.py** in this directory with Python 3.10 or later. It uses only the standard library. In the norm experiment all ambient points are checked for membership, the coordinate ANFs are checked through a Boolean Möbius transform, and all unordered sums within the fiber are checked for collisions.

| Ambient $n$ | Scalar norm equations | Exact norm-one fiber size | Distinct pair sums |
| --- | ---: | ---: | ---: |
| 6 | 3 | 9 | 36 |
| 8 | 4 | 17 | 136 |
| 12 | 6 | 65 | 2,080 |
| 16 | 8 | 257 | 32,896 |

At $r=8,m=3,n=11$, the lifted weight-two set has 37 elements. The seventh-power trace using the polynomial modulus $X^{11}+X^2+1$ is zero at 20 and one at 17. The checker finds seven scalar quadratics whose common zero set is *exactly* the 20 zero-colored points, verifying all 2,048 inputs. Its linear-combination masks, relative to the uncompressed residuals defined in the script, are **e414c39, 892e022, 6632004, 68a4000, a500000, 9c00000, 8000000** in hexadecimal. This refutes the finite candidate at $s=20,b=1$ and every legal $K$ for the gate theorem at $n=11$. It leaves larger $s$ undecided at that arity.

The same checker compares the derivative polar matrices of the trace against the stated linearized polynomials for **all** nonzero directions at $n=5,6,8$. The rank histograms are $`\{2:15,4:16\}`$, $`\{2:14,4:49\}`$ and $`\{4:21,6:234\}`$, respectively. At $n=5$ it additionally enumerates all quadratic phases up to output complement and obtains maximum absolute correlation $20$ out of $32$. The finite work checks these constructions and their equations. The all-arity claims follow from the proofs above.

The interpolation variety and its uncompressed equations have descriptions of size polynomial in $n$. The finite checker uses explicit truth tables and runs in time polynomial in $N$ on the fixed norm and lift experiments (the additional complete phase check is only performed at $n=5$). This provides a necessary threshold and targeted counterwitnesses. A uniformly chosen point evaluator with the extractor property at $s=\mathrm{poly}(n)$ remains to be constructed.

<a id="quad-curvefibertests"></a>

### 6.20  Artin–Schreier point-fiber labels on quadratic varieties

Let $`F=\mathbb F_{2^n}`$, let $`\mathrm{Tr}_F`$ denote its absolute trace, and set $0^{-1}=0$. For each $a\ne0$ consider

```math
f_a(x)=\mathrm{Tr}_F(x+a/x).
```

Every coefficient $a$, including ones chosen independently at every input length, fails the polynomial-support quadratic disperser condition at all sufficiently large **even** lengths. A norm fiber gives a monochromatic quadratic variety of size at least $2^{n/2-1}+1$. At five inputs, the exact first passing thresholds for the untwisted label $a=1$ are 17 for one point of each color and 19 for two. The best joint pair within this 31-member family is $(15,15)$.


<a id="quad-curvefibertests--the-genus-one-curve-and-the-bit"></a>

#### The genus-one curve and the bit

For $x\ne0$, the equation $y^2+y=x+a/x$ has two solutions precisely when $`f_a(x)=0`$. The linear map $y\mapsto y^2+y$ has kernel $`\{0,1\}`$ and image equal to the trace-zero subspace. At $x=0$ we use the stated totalization. Put $Y=xy+a$. Multiplication by $x^2$ and simplification give $Y^2+xY=x^3+a^2$. This is the ordinary binary elliptic curve model $E(a^2)$. The projective cubic is nonsingular for $a\ne0$ and has the rational point $`[0:1:0]`$ at infinity. Thus the point-fiber interpretation comes from a genus-one curve. A global point count only determines the total number of zeros of the bit. [Ahmadi and Granger, §2, Lemma 2.1](https://arxiv.org/pdf/1104.3882)


<a id="quad-curvefibertests--two-obstructions-at-even-input-lengths"></a>

#### Two obstructions at even input lengths

Let $n=2m$, $q=2^m$, and $`E=\mathbb F_q\subset F`$. Its $q$ points form a flat of binary dimension $m$, defined by $m$ binary linear equations.

1. **Arbitrary rational degree over the subfield.** Let $r\in E(X)$, and assign each pole in $E$ a value in $E$. For every $x\in E$, the totalized $r(x)$ belongs to $E$. Its relative trace from $F$ to $E$ is $r(x)+r(x)^q=0$. Hence $`\mathrm{Tr}_F r(x)=0`$ throughout this flat. This argument permits the degree, the number of poles and their locations to change with $m$. For $r=x+a/x$ with $a\notin E$, the restriction to the subfield is instead exactly balanced. On $E$ it equals $`\mathrm{Tr}_E((a+a^q)/x)`$, and inversion with zero fixed is a permutation.
2. **Every twist of the genus-one trace label.** For $c\in E^\times$ consider $`V_c=\{x\in F:x^{q+1}=c\}`$. The norm maps $F^\times$ onto $E^\times$ with kernel of size $q+1$, so $`|V_c|=q+1`$. Since $x\mapsto x^q$ is binary linear, the $m$ coordinates of $x x^q=c$ over an $`E`$-basis over $`\mathbb F_2`$ are binary quadratic equations. On $`V_c`$ inversion equals $x^q/c$. Invariance of absolute trace under the $`q`$-power gives

```math
f_a(x)=\mathrm{Tr}_F\big((1+(a/c)^q)x\big)\qquad(x\in V_c).
```

Intersecting $`V_c`$ with the majority color of this linear form gives a monochromatic variety on at most $m+1$ equations, with at least $q/2+1$ points. For $a\in E^\times$, taking $c=a$ gives all $q+1$ points of a fiber in color zero. Thus, even with a coefficient outside the subfield, the curve label fails <code>QuadDisperser K s</code> whenever $K\ge m+1$ and $s\le q/2+1$.

There are broader classes of twists subject to the same bound. On $`V_c`$, both $x$ and $x^{-1}$ are binary linear functions of $x$, and Frobenius powers preserve binary linearity. Thus the absolute trace of any Laurent polynomial with arbitrary coefficients restricts to a binary polynomial of degree at most two whenever every nonzero exponent $e$ has at most two ones in the binary expansion of $|e|$. Its majority class on $`V_c`$ is cut out by one additional quadratic equation.

Likewise, if $B:F\to F$ is an invertible binary affine map, $A:F\to F$ is binary affine, and $`Q:F\to\mathbb F_2`$ is binary quadratic, consider $`Q(x)+\mathrm{Tr}_F(A(x)/B(x))`$. The preimage $`B^{-1}(V_c)`$ again has $q+1$ points and is cut by $m$ quadratics. On it, $A(x)/B(x)=A(x)B(x)^q/c$, so the entire bit has degree at most two there. Its majority class again has at least $q/2+1$ points and uses at most $m+1$ equations. This includes arbitrary full-field fractional linear numerators and nonconstant affine-linear denominators. Odd prime arities, rational functions with more general full-field pole configurations, and general algebraic-geometric evaluation codes require other arguments.


<a id="quad-curvefibertests--exact-finite-counts"></a>

#### Exact finite counts

Bit $i$ of the integer representation is the coefficient of $X^i$. The moduli are $X^4+X+1$ and $X^5+X^2+1$. Each table entry gives the least $s$ for which *every* common zero set of at most $K=\lceil(102n+50)/50\rceil$ quadratics and cardinality at least $s$ contains at least $b$ points of each color. All 46 nonzero coefficients were searched individually.

| $n$ | $K$ | $s$ for $b=1$ | $s$ for $b=2$ | Coefficients $a$, decimal |
|---:|---:|---:|---:|---|
| 4 | 10 | 9 | 10 | 1, 2, 3, 4, 5 |
| 4 | 10 | 10 | 11 | 8, 9, 10, 11, 12, 13, 14, 15 |
| 4 | 10 | 11 | 13 | 6, 7 |
| 5 | 12 | 15 | 15 | 2, 4, 13, 16, 27 |
| 5 | 12 | 15 | 17 | 3, 5, 7, 8, 10, 12, 14, 17, 19, 21, 23, 24, 26, 28, 30 |
| 5 | 12 | 17 | 17 | 6, 9, 11, 15, 18, 20, 22, 25, 29, 31 |
| 5 | 12 | 17 | 19 | 1 |

For $a=1$, the four-input table is <code>0x6a3c</code> with eight ones. The row masks <code>0x95c3</code> and <code>0x95c7</code> give varieties with color counts $(8,0)$ and $(8,1)$. The five-input table is <code>0x62584540</code> with ten ones. The masks <code>0x85859a3f</code> and <code>0x05a5aaff</code> give counts $(16,0)$ and $(17,1)$. In the canonical order consisting of the constant, the linear monomials, and lexicographically ordered square-free pairs, the five-input witness systems have coefficient masks $(\mathtt{0xe510},\mathtt{0x4200})$ and $(\mathtt{0x8110},\mathtt{0x4200})$.

**Replay.** Run <code>python check_curve_fibers.py --direct</code> beside <code>quad_audit.py</code>. The script uses the exact quadratic closure search and verifies $`f_{a^2}(x^2)=f_a(x)`$. It also verifies the subfield color counts and the norm-shell identity at all points and twists for $n=4$. Omitting the flag uses Frobenius-equivalent representatives to shorten the search. These finite counts and the general obstructions are independent of the gate bound’s logarithmic loss, which makes the bound numerically vacuous at four and five inputs.

<a id="quad-imagebridge"></a>

### 6.21  Quadratic varieties can avoid every high-entropy quadratic image

Chandrasekaran, Goodman and Zuckerman construct a deterministic polynomial-time extractor for distributions $Y=F(U)$ where $U$ is uniform on any binary cube and each output coordinate of $F$ has Boolean degree at most two. Their Theorem 1.3 requires $`H_\infty(Y)\ge\log^C n`$ and gives $`H_\infty(Y)^{\Omega(1)}`$ output bits with inverse-polynomial statistical error. It applies directly when, up to an invertible affine change, a variety contains a graph $(u,Q(u))$ on at least $\log^C n$ free bits with every coordinate of $Q$ quadratic. The graph distribution is injectively parametrized and has exactly that many entropy bits. The construction evaluates a bit in polynomial time in the ambient dimension $n$. [Chandrasekaran, Goodman and Zuckerman, Theorem 1.3 and Definitions 1.1–1.2](https://arxiv.org/html/2611.07266v1#S1)


<a id="quad-imagebridge--a-quadratic-variety-with-small-overlap"></a>

#### A quadratic variety with small overlap

**Theorem.** For every $m\ge1$, an explicit variety $`V_m`$ on $n=4m$ bits, defined by $3m$ binary quadratic equations, has $2^m$ points and the following properties.

1. A quadratic map with image in $`V_m`$ takes at most four distinct values. Four is attained whenever $m\ge2$.
2. For every quadratic image source $Y$, write $`p=\Pr[Y\in V_m]`$ and $`c=\sum_y\Pr[Y=y]^2`$. Then
   $`\displaystyle p^8\le 7c \le 7\cdot2^{-H_\infty(Y)}.`$
   In particular, a source of min-entropy at least 11 places strictly less than half its mass in $`V_m`$. The same upper bound on $p$ holds for every mixture whose components each meet the entropy bound.

Let $`L=\mathbb F_{2^m}`$ and identify its elements with $m$ bits in a polynomial basis. Put
```math
V_m=\{(x,x^3,x^5,x^7):x\in L\}.
```
In coordinates $(x,y,z,w)$ its equations are $`y=x\,x^2`$, $`z=x\,x^4`$ and $`w=y\,x^4`$. Frobenius powers are binary linear, and field multiplication is binary bilinear. Each displayed equality gives $m$ quadratic equations. The first coordinate makes the graph injective. Equations and membership tests are uniform in $m$. Shoup provides a deterministic polynomial-time algorithm to construct the modulus in characteristic two. For arbitrary ambient $n$, take $m=\lfloor n/4\rfloor$ and force the remaining coordinates to zero. [Shoup, *New Algorithms for Finding Irreducible Polynomials over Finite Fields*](https://www.shoup.net/papers/detirred.pdf)

**Short additive relations.** Suppose an even number $t\le8$ of distinct curve points sums to zero, with $`t\gt 0`$. For their underlying field elements $`x_j`$ the power sums $`p_a=\sum_j x_j^a`$ vanish for $a=1,3,5,7$. Squaring gives $`p_2=p_4=p_6=0`$, and parity gives $`p_0=0`$. The $t$ equations of exponents $0,\ldots,t-1$ place the all-ones vector in the kernel of the square Vandermonde matrix at distinct $`x_j`$. Its determinant is nonzero. Consequently, in any zero-sum multiset of eight curve points, every value occurs an even number of times.

**Exact containment.** Every additive third difference of a degree-two map $F$ vanishes. Thus the outputs on every additive 3-cube XOR to zero. If all outputs belong to $`V_m`$, the preceding property makes every output-fiber indicator have zero third differences, hence Boolean degree at most two. Indeed, taking derivatives in three distinct coordinate directions rules out every multilinear monomial containing these directions. Every nonzero degree-at-most-two Boolean polynomial has relative weight at least $1/4$. Fix all variables outside a highest-degree monomial. Its coefficient stays one, so some assignment of its at most two variables yields one for each fixing. The disjoint nonempty fibers therefore number at most four. Conversely, a function mapping two input bits bijectively to any four chosen curve points has coordinate degree at most two.

**Approximate containment.** Draw $`U,H_1,H_2,H_3`$ independently and uniformly in the hidden seed space. For any set $A$ of density $p$, the probability that all vertices $`U+\sum_i\omega_iH_i`$ lie in $A$ is at least $p^8$, including degenerate cubes. To see this, denote the all-in probability for $j$ directions by $`D_j(A)`$. We have $`D_0(A)=p`$ and $`D_j(A)=\mathbb E_H D_{j-1}(A\cap(A+H))`$. The mean density of this intersection is $p^2$, so Jensen's inequality inductively gives $`D_j(A)\ge p^{2^j}`$.

Apply this to $`A=F^{-1}(V_m)`$. When all eight outputs lie in the variety, each output occurs evenly, giving at least four unordered pairs of equal outputs. For every two distinct cube positions, their hidden inputs are independent and uniform because their coefficient vectors $(1,\omega)$ are linearly independent. The expected number of equal output pairs is therefore $28c$. It follows that $4p^8\le28c$. Finally, $`c\le \max_y\Pr[Y=y]`$.


<a id="quad-imagebridge--consequence-for-using-an-image-extractor"></a>

#### Consequence for using an image extractor

For an $`\varepsilon`$-extractor bit, one eligible source with $`\Pr[Y\in V]\gt 1/2+\varepsilon`$ suffices to disperse $V$. The preceding exponentially large variety rules out this argument. It also rules out a conclusion based solely on the extraction guarantee. Given an explicit quadratic-image extractor, redefine its output to be zero on $`V_m`$. Coupling with the original output shows that, at source min-entropy $h$, statistical error rises by at most $(7\cdot2^{-h})^{1/8}$. At $`h\ge\max(\log^C n,16\log_2 n)`$ the modified function is still an explicit image extractor with inverse-polynomial error and is constant on $`V_m`$. The specific unmodified extractor's behavior on $`V_m`$ remains undetermined. The curve has entropy $n/4$ as a uniform variety source, while its supported quadratic image sources have at most two bits of entropy.


<a id="quad-imagebridge--every-fixed-image-degree"></a>

#### Every fixed image degree

For image degree $d\ge1$, take $B=2^d$ blocks over $L$ with odd powers $x,x^3,\ldots,x^{2B-1}$. This uses $n=Bm$ bits and $(B-1)m$ quadratic equations. To generate a new odd exponent $2j+1$, write $j=2^a r$ with $r$ odd and impose $`y_{2j+1}=x\,y_r^{2^{a+1}}`$. The earlier block $`y_r`$ is available. Odd power sums, their Frobenius powers and parity again exclude every nonempty even zero-sum subset of size at most $t=2^{d+1}$. On a random $`(d+1)`$-cube, exact containment forces every fiber indicator to have degree at most $d$, hence weight at least $2^{-d}$. This bounds the image size by $2^d$, attained for $m\ge d$. Approximate containment gives $p^t\le(t-1)c$ because each all-in cube contributes at least $t/2$ equal pairs among $\binom{t}{2}$ possible pairs. The ambient entropy rate of the uniform variety source is $2^{-d}$. The degree-one moment-curve case is the Sidon construction used by Chattopadhyay, Goodman and Gurumukhani. [Chattopadhyay, Goodman and Gurumukhani, §5.1](https://arxiv.org/html/2309.11019#S5.SS1)

The graph map itself is a degree-at-most-$`(d+1)`$ map of the $m$ seed bits. Each $x^j$ is a product of as many binary-linear Frobenius powers as there are ones in the binary expansion of $j$, and $j\lt 2^{d+1}$. Thus the entire uniform variety is an image source of the next degree, with entropy $m$. For $`m\gt d`$, this gives an explicit strict separation between degrees $d$ and $d+1$ on common-zero sets of quadratic equations.

The explicit construction is also uniform for growing $d$ when measured in the ambient length $n=2^dm$. For example $m=2^d$ gives $n=4^d$ and $|V|=2^{\sqrt n}$. Every map of degree at most $`\tfrac12\log_2 n`$ whose image lies in $V$ still has at most $\sqrt n$ outputs. For any $d\lt n$, a universal disperser for degree-$`d`$ images cannot work at entropy $d$ or less, since a uniform law on any $2^d$ points of its larger color class can be generated by $d$ uniform bits with coordinate degree at most $d$. Thus exact supported-source transfer fails here even for logarithmically growing image degree.

The companion checker enumerates all XORs of sets of one through four curve points. For $m=4$ it finds $16,120,560,1820$ distinct sums respectively. For $m=5$ it finds $32,496,4960,35960$. A zero-sum set of size $2r\le8$ would give two distinct $`r`$-subsets of the same sum. Run `python work/round4/disperser/check_image_bridge.py` from the workspace root.

<a id="quad-shortseed"></a>

### 6.22  A polynomial-length seed for the exact Lean extractor parameters

Use the square-free monomials $`1,x_i,x_ix_j`$ for $i\lt j$ in $n$ bits, so $D=1+n+\binom n2$. Set $K=\lceil(102n+50)/50\rceil$. Write $\lambda\ge1$ for a confidence parameter, $L=KD$, and $s=8(L+\lambda+4)$. Assume $s\le2^n$ and put $b=s/4$. There is an explicitly specified, polynomial-time seeded bit evaluator $`h_{\alpha,\beta}(x)`$ with $O(n^3+\lambda)$ seed bits such that

```math
\Pr_{\alpha,\beta}[\mathtt{QuadExtractor}\ K\ s\ b\ h_{\alpha,\beta}]\ \ge\ 1-2^{-\lambda}.
```

For fixed $\lambda$ or $\lambda=O(n^3)$ the good members give the repository's $3.05n-O(\log n)$ gate bound for every function within fewer than $b=\Theta(n^3)$ truth-table edits. A single uniform polynomial-in-$`n`$ deterministic choice of good seeds is the missing step. The sampler's random bits are chosen once for the entire function. This is a finite-source specialization of the classical small-bias construction. [Alon, Goldreich, Håstad and Peralta](https://www.wisdom.weizmann.ac.il/~/oded/p_aghp.html)


<a id="quad-shortseed--evaluator-and-proof"></a>

#### Evaluator and proof

Let $m$ be the least power of two at least $n+s$. Work over $`F=\mathbb F_{2^m}`$, representing elements in a fixed binary basis. Take independent uniform $\alpha,\beta\in F$. Interpret $x$ as an integer between 0 and $2^n-1$. The output is the ordinary binary dot product of the vector $\beta$ with the vector for $\alpha^{x}$, using $\alpha^0=1$. Repeated squaring takes $O(n)$ multiplications to evaluate any requested output bit. The seed consists of $2m\lt 4(n+s)$ bits.

A uniform basis can be built by a quadratic tower. Start at $`\mathbb F_2`$ with $c=1$ of absolute trace one. Extend the current field by a root $u$ of $X^2+X+c$; the trace-one criterion makes it irreducible. The new $cu$ again has absolute trace one because its relative trace is $c$. Recurse $`\log_2m`$ times. Arithmetic of each extension uses a fixed constant number of operations in the preceding one, hence polynomial time in $m$. This removes any need for unprovided field advice.

For any nonempty set $J$ of addresses, the parity of its outputs, averaged as a sign over the seeds, is the probability that $`\sum_{x\in J}\alpha^x=0`$. For a nonzero field vector the average over $\beta$ is zero. The polynomial is nonzero of degree below $2^n$, so this average is at most $2^{n-m}\le2^{-s}$. Fourier-expanding the indicator of any prescribed pattern on any fixed $s$ addresses now bounds its probability by $2^{-s}+2^{-s}$. This uses the normalized indicator expansion; no extra factor $2^s$ occurs in this pointwise bound.

There are at most $2^L$ systems of up to $K$ quadratic equations, after padding each with zeros. From each system with at least $s$ solutions take its first $s$ in lexicographic order. Patterns with fewer than $b$ zeroes or fewer than $b$ ones number at most $`2\cdot 2^{H_2(1/4)s}`$. The binary entropy $`H_2(1/4)\lt 13/16`$, so the failure probability over all systems is at most

```math
2^{L+2-(1-H_2(1/4))s}\lt 2^{-\lambda}.
```

On success both colors occur at least $b$ times in each chosen subset, hence on the entire corresponding variety. The repository then applies with $`t=\lceil\log_2(4s)\rceil`$ and absolute Hamming distance $\lt b$. Its conclusion is $61n\le20g+102t$, retaining the logarithmic loss.

A deterministic baseline enumerates the seeds and all equation systems, directly counts the colors on all $2^n$ points and returns the first good seed. This takes $2^{O(n^3+\lambda)}$ time including verification, polynomial factors absorbed. It supplies a reproducible selection rule with a much higher running time than the requested uniform polynomial-time family.


<a id="quad-shortseed--why-a-global-correlation-bound-stops-early"></a>

#### Why a global correlation bound stops early

Let $H(x)=(-1)^{h(x)}$. The indicator of any common zero set is the average of the sign phases of the binary span of its defining quadratics. Bounding every phase correlation in absolute value by $B$ thus bounds $`|\sum_{x\in V}H(x)|`$ by $B$. Parseval on the affine phases alone forces at least one correlation of magnitude $\ge2^{n/2}$ for every Boolean $h$. Consequently this particular uniform absolute bound and triangle inequality can never certify both colors below the square-root scale. Rank-dependent cancellation between the phases or a different proof can evade this limitation.

<a id="quad-tracesubspace"></a>

### 6.23  Monochromatic partitions for fixed-exponent trace polynomials

Fix a finite nonempty set $E$ of positive integers and put $D=\max E$. For any arity $n$, coefficients $`a_e\in F=\mathbb F_{2^n}`$ and bit $c$, consider

```math
h(x)=c+\mathrm{Tr}_{F/\mathbb F_2}\Big(\sum_{e\in E}a_ex^e\Big).
```

There is a constant $`\eta_E\gt 0`$ such that, at every sufficiently large arity and for every choice of coefficients, the whole cube partitions into monochromatic affine flats of dimension at least $`\lfloor\eta_E n\rfloor`$. In particular, these candidates fail the repository's requirement on zero sets of quadratics at every subexponential threshold. The failure persists under a quantitative number of truth-table edits. This statement permits a new field basis and coefficients at each arity. Bounded numerical exponents are the hypothesis.


<a id="quad-tracesubspace--a-structured-monochromatic-flat"></a>

#### A structured monochromatic flat

Choose a field generator $\theta$ of degree $n$, and let $`U_m=\mathrm{span}_{\mathbb F_2}(1,\theta,\ldots,\theta^{m-1})`$ for $1\le m\le n$. Write $w(e)$ for the number of ones in the binary expansion of $e$. If

```math
T_E(r)=\sum_{e\in E}w(e)\,[e(r-1)+1]\lt n,\qquad 1\le r\le n,
```

then some nonzero $\gamma\in F$ makes $h$ constant on the $`r`$-dimensional space $`\gamma U_r`$.

Indeed, impose on $\gamma$ the binary equations $`\mathrm{Tr}(a_e\gamma^e\theta^j)=0`$ for $e\in E$ and $0\le j\le e(r-1)$. Each equation has degree at most $w(e)$ in the binary coordinates of $\gamma$, because $\gamma^e$ is the product of $w(e)$ Frobenius transforms, each binary linear. The indicator of their common zero set is the product of one plus each equation. Its multilinear degree is at most $`T_E(r)\lt n`$. Its Hamming weight is even since each monomial of degree below $n$ has even weight. The indicator is one at zero, so it is one at a nonzero $\gamma$ too. Every $`u\in U_r`$ is a binary polynomial in $\theta$ of degree at most $r-1$. Hence $u^e$ is a binary combination of $\theta^j$ for the imposed indices. All terms of $h(\gamma u)-c$ vanish.


<a id="quad-tracesubspace--partition-of-the-entire-cube"></a>

#### Partition of the entire cube

Set $`d=\max_{e\in E}w(e)`$ and

```math
A=\sum_{j=1}^D j\,w(j),\qquad \eta_E=(A+1)^{-d}.
```

In a cell $`z+\lambda U_m`$ with $\lambda\ne0$, write the input as $z+\lambda v$. After the binomial expansion, $h(z+\lambda v)$ is a constant plus the trace of a polynomial in $v$ of numerical degree at most $D$ and with zero constant term. Take $r=\lfloor m/(A+1)\rfloor\ge1$. Apply the preceding parity proof to this translated polynomial, restricting the coordinates of the unknown multiplier $\gamma$ to $`U_{m-r+1}`$. The number of free coordinates is $m-r+1\ge Ar+1$, and the sum of the equation degrees is at most

```math
\sum_{j=1}^D w(j)[j(r-1)+1]\le Ar .
```

Some nonzero $\gamma$ therefore works. Products of polynomials of degrees at most $m-r$ and $r-1$ have degree at most $m-1$, so $`\gamma U_r\subseteq U_m`$. In the initial cell there is a monochromatic flat $`z+\lambda\gamma U_r`$.

Partition the cell by *all* cosets of $`\lambda\gamma U_r`$. If the Boolean degree on the parent cell is $\delta\ge1$, the degree on every child is at most $\delta-1$. In coordinates on $`U_m`$ let $g(v)=h(z+\lambda v)$. For any $`t\in U_m`$ the expression $g(t+v)+g(v)$ has degree at most $\delta-1$, and $g(v)$ is constant for $`v\in\gamma U_r`$. This proves the degree drop on the child indexed by $t$. Each child still has the form $`z'+\lambda' U_r`$ with $\lambda'\ne0$, so the argument repeats. Stop on a constant cell. The initial degree is at most $d$, and after at most $d$ steps the dimension is at least $\lfloor n/(A+1)^d\rfloor$. This proves the claimed partition when that floor is positive. The parallel-coset degree drop is also used in Cohen and Tal's partition for general low-degree polynomials. The stable field-basis shape of the cells here yields a linear dimension in this class. [Cohen and Tal, Theorem 2 and Claim 3.2](https://eccc.weizmann.ac.il/report/2013/145/revision/1/download/)

For $`k=\lceil\log_2 s\rceil\le\lfloor\eta_E n\rfloor`$, divide each monochromatic cell into affine $`k`$-flats. The result partitions the cube into $2^{n-k}$ legal varieties of size $2^k\ge s$. Each has a presentation by $n-k$ affine equations. Every function $H$ with the repository's $\mathrm{QuadExtractor}(K,s,b,H)$ property for $K\ge n-k$ must differ from $h$ on at least $b$ positions in each flat. Thus

```math
d_{\mathrm H}(H,h)\ \ge\ b\,2^{\,n-\lceil\log_2 s\rceil}.
```

This applies to all $s=2^{o(n)}$ eventually. At a power-of-two threshold, $b/s$ is a lower bound on the fraction of changed positions. An arbitrary affine change of input coordinates preserves the result.


<a id="quad-tracesubspace--sharper-bound-for-the-seventh-power-trace"></a>

#### Sharper bound for the seventh-power trace

Let $h(x)=\mathrm{Tr}(a x^7)$ with $a\ne0$. At all sufficiently large arities there is a linear zero flat of dimension at least $n/7-O(1)$. This includes prime arities. Ben-Sasson and Kopparty proved nonconstancy of the same cubic on affine spaces of dimension above $2n/5+10$ for odd $n$ and on spaces satisfying a subfield condition more generally. [Ben-Sasson and Kopparty, Theorem 2.6](https://www.math.toronto.edu/swastik/affine-disperser.pdf)

If $3\nmid n$, the seventh-power map permutes $F$ since the multiplicative order of $2$ modulo $7$ is three. Choose $r=1+\lfloor(n-2)/7\rfloor$ for $n\ge2$. The span of $1,\theta,\ldots,\theta^{7(r-1)}$ has dimension at most $7(r-1)+1\lt n$. Choose a nonzero element $\xi$ in its orthogonal complement for the field trace pairing, and solve $a\gamma^7=\xi$. Then $h$ vanishes on $`\gamma U_r`$. With the field representation given, both linear algebra and the seventh root via modular exponentiation take deterministic polynomial time in $n$.

If $3\mid n$, set $q=2^{n/3}$, $`F_0=\mathbb F_q`$, and $`V=\ker\mathrm{Tr}_{F/F_0}`$, so $|V|=q^2$. For all $q\ge64$, the multiplicative coset $a(F^\times)^7$ intersects $V$. To see this, take a multiplicative character $\chi$ of order seven on $F^\times$. For each $1\le i\le6$, expansion of the indicator of $V$ by the $q$ additive characters indexed by $`F_0`$ gives

```math
\left|\sum_{v\in V\setminus\{0\}}\chi^i(v)\right|
\le (q-1)q^{-1}\sqrt{|F|}\lt q^{3/2}.
```

The trivial additive character contributes zero. Each other term is a Gauss sum of magnitude $\sqrt{|F|}$, as follows by squaring it. In the double sum set $x=ty$ for nonzero $x,y$. The inner sum over $y\ne0$ is $|F|-1$ for $t=1$ and $-1$ otherwise, and the sum of a nontrivial multiplicative character over $t\ne0$ is zero. Averaging the seven multiplicative characters now gives

```math
|V\cap a(F^\times)^7|\ge (q^2-1-6q^{3/2})/7\gt 0 .
```

Choose $a\gamma^7$ in the intersection. For $`u\in F_0`$, transitivity of the field trace gives $`\mathrm{Tr}_{F/\mathbb F_2}(a\gamma^7u^7)=0`$, so $`\gamma F_0`$ is a zero flat of dimension $n/3$. In this case the count supplies an existence proof. Sampling the relative trace kernel and testing seventh-power membership succeeds with probability bounded below by a constant as $q$ grows.

The entire cube for the seventh-power example partitions into monochromatic affine flats of dimension at least $n/14-O(1)$. If $L$ is the zero flat above of dimension $r$, the restrictions to all its translates have degree at most two, by the same translation argument. On each translate, choose a totally isotropic subspace for the quadratic polar form of dimension at least $\lceil r/2\rceil$. Such a subspace is obtained by taking the radical and one vector from each hyperbolic pair of a symplectic basis. On cosets of this subspace the quadratic is affine. Cutting each affine function at its two values yields monochromatic cells of dimension at least $\lceil r/2\rceil-1$. The preceding edit-distance inequality therefore holds throughout this broader range of $k$.

<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->

---

[← Page 3](page-3.md) · [Contents](../../README.md) · [Verification ledger](../../verification.md) · Page 4 of 5 · [Page 5 →](page-5.md)

<!-- navigation:end -->
