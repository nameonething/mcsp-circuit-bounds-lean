# Beyond four gates per input via anisotropic cubic-kernel cutwidth ($`s_n \gt 4.6177n`$)

[Portable rational replay](../replays/anisotropic-cutwidth/check_cutwidth_bound.py) · [Verification ledger](../../docs/monograph/verification.md#anisotropic-cutwidth) · [Part 7 affine record analysis](../../docs/monograph/parts/07-affine-record.md) · [Minimum-circuit $`4n`$ analysis](minimal-circuit-4n-analysis.md)

**Scope and provenance.** In [Part 7](../../docs/monograph/parts/07-affine-record.md) and [`minimal-circuit-4n-analysis.md`](minimal-circuit-4n-analysis.md), local top-down gate elimination with potential $`W = s + 4q + 6I`$ stops strictly at $`4n - O(\log n)`$ (Mishra and Santhanam, 2026) unless combined with a global circuit-minimality or topological invariant. McGuire, Schlesinger, and Williams (2026) bypassed local top-down casework by reducing circuit size of sumset extractors to the **cutwidth** of simple, triangle-free, $`2`$-connected cubic kernels, obtaining $`4.6155432392n`$. Assigning **anisotropic weights** $`(p, q) = (41/59,\ 30/41)`$ to unmatched and matched edges of the universal covering tree increases that coefficient to $`\gt 4.6177n`$. *(For external context, as of December 2026 the public [CircuitBreaker](https://www.yukon.org/circuitbreaker) leaderboard lists $`5.0872n`$ for an explicit family in $`\mathrm{P}`$ and $`5.1336n`$ in $`\mathrm{NP}`$, alongside a provisional superlinear claim awaiting full review. The monograph's local gate-elimination question remains distinct and open.)*

---

## 1. Statement of the bound

**Theorem 1.** *Let $`f_n : \mathbb{F}_2^n \to \mathbb{F}_2`$ be Xin Li's explicit polynomial-time one-bit sumset extractor with extraction error $`1/8`$, and let $`s_n = C_{B_2}(f_n)`$ denote the minimum number of unrestricted two-input Boolean gates computing $`f_n`$ with unbounded fan-out. For every sufficiently large integer $`n`$,*

```math
s_n \gt 4.6177\, n.
```

Li's sumset extractor ([ECCC TR23-023, Theorem 7.13](https://eccc.weizmann.ac.il/report/2023/023/revision/1/download/)) is uniformly computable in polynomial time and guarantees that for independent $`n`$-bit sources $`X, Y`$ of min-entropy $`\ge c \log_2 n`$, $`f_n(X \oplus Y)`$ is $`(1/8)`$-close to uniform; in particular, $`f_n`$ disperses affine subspaces of dimension $`O(\log n)`$.

---

## 2. From circuit size to cubic-kernel cutwidth

For a vertex ordering of a graph $`H`$, the **cutwidth** $`\mathrm{cw}(H)`$ is the minimum, over all linear orderings of $`V(H)`$, of the maximum number of edges crossing any prefix cut. A *kernel* in the reduction of [McGuire, Schlesinger, and Williams](https://github.com/rrwilliams0/circuit-lb-4.6155n/blob/main/proof.md) is a simple, triangle-free, $`2`$-connected $`3`$-regular graph. Their kernel-to-circuit reduction shows that if for every $`\eta \gt 0`$ there exists $`C_\eta`$ such that every $`h`$-vertex kernel $`H`$ satisfies

```math
\mathrm{cw}(H) \le (\kappa + \eta) h + C_\eta,
```

then

```math
\liminf_{n \to \infty} \frac{s_n}{n} \ge 1 + \frac{1}{2\kappa}.
```

*Proof sketch of the reduction:* Expanding a pruned $`s`$-gate circuit on $`b`$ read inputs with binary fan-out copy vertices yields a directed wire graph of cycle rank $`s - b + 1`$, whose $`2`$-connected cubic kernels have at most $`2(s - b + 1)`$ vertices. An ordering of wire-graph cutwidth $`w`$ compiles into a read-once branching program of size $`O((s + n) 2^w)`$, whereas the sumset-extractor property forces $`\ge 2^{n - O(\log n)}`$ edges (any monochromatic combinatorial rectangle of size $`\ge n^c \times n^c`$ would yield two independent $`(c \log_2 n)`$-entropy sources on whose sum $`f_n`$ is constant).

---

## 3. Matched-edge local split cost and universal covering transfer

By Petersen's theorem, every bridgeless cubic kernel $`H`$ admits a perfect matching $`\mathcal{M}`$. Assign distinct real scores to the $`h`$ unmatched edges, and at threshold $`\theta`$ mark each unmatched edge with $`1`$ if its score has been reached and $`0`$ otherwise. At a matched edge $`uv \in \mathcal{M}`$ with incident unmatched marks $`(a, b)`$ at $`u`$ and $`(c, d)`$ at $`v`$, let $`D(a, b, m) = \mathbf{1}_{\neg(a = b = m)}`$ indicate whether $`\{a, b, m\}`$ contains both $`0`$ and $`1`$, and choose $`m \in \{0, 1\}`$ minimizing split endpoints:

```math
F(a, b, c, d) = \min_{m \in \{0, 1\}}\bigl(D(a, b, m) + D(c, d, m)\bigr).
```

1. **Submodularity and cut charging:** Since $`D`$ has Hamming-weight profile $`(0, 1, 1, 0)`$, $`D(a, b, m) + D(c, d, m)`$ is submodular on $`\{0, 1\}^5`$, and minimizing out $`m`$ preserves submodularity on $`\{0, 1\}^4`$ with monotone tie-breaking in $`(a, b, c, d)`$. Placing each vertex into the prefix once at least two of its three incident edges are marked charges every cut edge to a split endpoint's unique minority edge, bounding every prefix cut by $`\sum_{uv \in \mathcal{M}} F_e + 18`$.
2. **Covering-tree Gram comparison:** Let $`\rho : T \to H`$ be the universal covering map from the infinite $`3`$-regular tree with lifted matching $`\widetilde{\mathcal{M}}`$. Given an isomorphism-invariant unit vector $`k_{\tilde e}`$ of bounded radius on $`V(T)`$ for each lifted unmatched edge $`\tilde e`$, define $`K_e(w) := \bigl(\sum_{\rho(z) = w} k_{\tilde e}(z)^2\bigr)^{1/2}`$ on $`V(H)`$. Then $`\|K_e\|_2 = 1`$, and fiberwise Cauchy–Schwarz yields

```math
\langle K_e, K_f \rangle \ge \langle k_{\tilde e}, k_{\tilde f} \rangle
```

for all six off-diagonal pairs among the four unmatched edges around any matched edge $`uv \in \mathcal{M}`$. Adding an independent $`\tau`$-weighted Gaussian perturbation ($`0 \lt \tau \lt 1`$) makes scores almost surely distinct while preserving covariance dominance.

---

## 4. Exact anisotropic tree correlations at $`(p, q) = (41/59,\ 30/41)`$

Assign factor $`p = 41/59`$ to each unmatched tree edge and factor $`q = 30/41`$ to each matched tree edge. Notice the exact algebraic identity

```math
p^2(1 + 2q^2) = \frac{1681}{3481}\left(1 + \frac{1800}{1681}\right) = \frac{1681 + 1800}{3481} = 1.
```

At center $`x \in V(T)`$, assign weight $`p^i q^j`$ to every vertex $`z`$ at distance $`i + j \le R`$ reached via $`i`$ unmatched and $`j`$ matched edges, and normalize to unit norm $`X_x`$. Tracking squared mass by last-edge type gives the $`2 \times 2`$ transfer matrix

```math
\begin{pmatrix} p^2 & q^2 \cr 2p^2 & 0 \end{pmatrix},
```

whose eigenvalues are $`1`$ and $`p^2 - 1`$ because $`p^2(1 + 2q^2) = 1`$. Thus sphere masses converge to a positive constant, the radius-$`R`$ squared norm grows as $`\Theta(R)`$, and telescoping prefix probabilities $`\bigl(\prod_{t=1}^\ell a_t^2\bigr)/(1 + a_\ell^2)`$ gives the exact $`R \to \infty`$ two-center inner product along a path with $`(i, j)`$ edge counts:

```math
\phi(i, j) = p^i q^j \left(1 + i\,\frac{1 - p^2}{1 + p^2} + j\,\frac{1 - q^2}{1 + q^2}\right).
```

Taking $`k_{uv} = (X_u + X_v) / \|X_u + X_v\|_2`$ on each unmatched edge $`uv`$ (with limiting pre-normalized squared norm $`L = 2 + 2\phi(1, 0)`$), the two within-side correlations $`\mu`$ and four cross-side correlations $`\nu`$ around a matched edge evaluate to exact rationals with denominator $`59^2 = 3481`$:

```math
\mu = \frac{1 + 2\phi(1, 0) + \phi(2, 0)}{L} = \frac{3319}{3481}, \qquad
\nu = \frac{\phi(0, 1) + 2\phi(1, 1) + \phi(2, 1)}{L} = \frac{3000}{3481}.
```

---

## 5. Outward-rounded rational integral certificate and shell optimality

By Gaussian comparison for symmetric submodular costs, increasing off-diagonal correlations and shifting the common threshold away from zero both decrease $`\mathbb{E}[F]`$; Chebyshev concentration across $`J`$ normal quantile bins transfers the zero-threshold tree expectation $`M`$ uniformly to all prefix cuts at width $`(M/2 + \xi)h + C_\xi`$, giving $`\liminf_{n \to \infty} s_n / n \ge 1 + 1/M`$.

Writing $`Q(t)`$ for the four-variate positive-orthant probability at correlations $`(\mu, t)`$, expanding $`8F(a, b, c, d) = 9 - 3(wx + yz) - (wy + wz + xy + xz) + wxyz`$ in $`\{\pm 1\}`$ spins and applying Plackett's derivative identity yields

```math
M = 1 - 2A + 2\left(\frac{1}{4} + \frac{A}{2}\right)^2 - B + \frac{2}{\pi^2}\int_0^\nu \frac{\arcsin(r(t))}{\sqrt{1 - t^2}}\,dt,
\qquad
r(t) = \frac{t(1 - \mu)}{1 + \mu - 2t^2},
```

where $`A = \arcsin(\mu)/\pi`$ and $`B = \arcsin(\nu)/\pi`$. Because $`r(t)`$ increases monotonically on $`[0, \nu]`$ with $`0 \le r(t) \lt 1/10`$, [`check_cutwidth_bound.py`](../replays/anisotropic-cutwidth/check_cutwidth_bound.py) encloses the integral between exact rational left and right sums over $`16{,}384`$ subintervals (using `math.isqrt` at scale $`10^{14}`$, $`r + r^3/6 + 3r^5/40 \le \arcsin r \le r + r^3/6 + 3r^5/40 + r^7/(1 - r^2)`$, and Machin's $`\pi`$ bounds):

```math
0.2764100204 \le M \le 0.2764118240, \qquad
4.6177902436 \le 1 + \frac{1}{M} \le 4.6178138491.
```

Since $`4.6177902436 \gt 4.6177`$, $`s_n \gt 4.6177n`$ holds for all sufficiently large $`n`$. Scanning the critical locus $`p^2(1 + 2q^2) = 1`$ further confirms that $`(41/59,\ 30/41)`$ ($`\approx 4.617802`$, improving on the isotropic $`p = q = 1/\sqrt{2}`$ value $`4.615543`$ by $`+0.00226`$) lies within $`6 \times 10^{-6}`$ of the continuous two-parameter peak ($`\approx 4.617808`$ near $`p \approx 0.6953`$).

---

## 6. Reproducing the verification

~~~sh
python -B research/replays/anisotropic-cutwidth/check_cutwidth_bound.py
~~~
