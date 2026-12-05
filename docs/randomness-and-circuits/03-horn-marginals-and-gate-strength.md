# Part IV (Chapters 7–11): Horn Marginals, Gate Strength, Local Privacy, and Weak Bias

Previous: [`02-descriptions-and-quadratic-slices.md`](02-descriptions-and-quadratic-slices.md) · Index: [`README.md`](README.md) · Next: [`04-planar-counting-and-shared-wires.md`](04-planar-counting-and-shared-wires.md)

---

<a id="dispersal-horn"></a>

## Chapter 7. Rank-Two Dispersal and Horn Majorities

1. **Bipartite Parity Balance (`[1/3, 2/3]`):** For any nonempty constraint system whose variable set partitions into two sides with all constraints crossing between sides and **no isolated solutions** (every model has a Hamming-distance-$`1`$ model neighbor), the fraction of models of even parity lies unconditionally in $`[1/3, 2/3]`$ (tight on single `NAND` $`\{00, 01, 10\}`$).
2. **Rank-Two Affine-Slice Dispersal:** On a system of rank-two equations $`a_i b_i = \ell_i`$ where the homogeneous right-hand sides have rank $`h`$ and the homogeneous factor directions have count $`p`$ and rank $`r`$ ($`u = n - h - r`$, $`c = p - r`$), $|V| \gt 2^{h+u}\binom{p}{\le k - u + c - 1}$ forces a $`k`$-dimensional affine flat inside $`V`$ (dispersed by Xin Li's explicit $`O(\log n)`$-dimension affine extractor when $`h = o(n)`$ and $`p \le n - h + o(n)`$).
3. **Occurrence-3 Bipartite Horn `PromiseBPP` Encoding:** Any $`g`$-gate randomized circuit on $`m`$ coins compiles into an unweighted bipartite Horn 2-CNF $`H`$ of maximum variable occurrence $`3`$ (`D = 5g`, $`M = 2^t`$) with exact model count $`\#H = 2^m M^D`$, polynomial-time bijective seed indexing, and designated-literal bias $`(1 - 2/M)^D \mu`$.

---

<a id="pairwise-horn"></a>

## Chapter 8. Local Influence in Pairwise Horn Marginals

Consider two-layer Horn formulas where each witness $`w`$ guards at most two core literals ($`w \Rightarrow \ell_1`$, $`w \Rightarrow \ell_2`$), giving core assignment $`x`$ weight $`2^{b(x)}`$.
- **Degree $`\Delta \le 6`$ (Deterministic FPTAS):** Removing a core bit exposes child log-odds derivatives bounded by $`\max_{p \in (0,1)} \frac{p(1-p)}{1+p} = 3 - 2\sqrt{2} \lt \frac{7}{40}`$. With $`\le 5`$ children per internal search level, log-odds intervals contract by $`\le 5 \cdot \frac{7}{40} = \frac{7}{8} \lt 1`$ per level, yielding a deterministic FPTAS for $`Z`$ and additive marginal solver.
- **Degree $`\Delta = 7`$ (Tree Bistability):** Alternating $`4`$ and $`3`$ ferromagnetic/antiferromagnetic witness guards per $`6`$-child tree level satisfies strict rational barriers $`T(v(11/10)) \lt v(11/10)`$ and $`T(v(11/5)) \gt v(11/5)`$, driving the root marginal below **$`0.437`$** (`686128968/1573632649`) or above **$`0.610`$** (`134217728/219983849`) from arbitrarily distant leaf boundaries.
- **Degree $`\Delta \le 672`$ (`PromiseBPP`-Hardness):** Combining $`k = 32`$ normalized $`4`$-mask Horn `NAND` cells ($`M = (u+u^4)(u+u^2)^2(u+1)`$) with deterministic $`256`$-permutation Pippenger voter bundles and $`40`$-permutation coin blocks encodes every `BPP` computation with $`\le 672`$ witness incidences per core bit (while purely attractive $\mathrm{MTP}_2$ encodings cannot realize a two-input `NAND` channel).

---

<a id="gate-strength"></a>

## Chapter 9. Gate Strength, Approximation, and Exact Counting

For the normalized witness `NAND` gate with repetition parameter $`u = 2^k`$ ($`D = 1 + u^3`$, $`\theta = \frac{u-1}{u+1}`$), adding one output witness $`w \Rightarrow \text{out}`$ yields $`Z_{\text{marked}} = Z(1 + p)`$.
1. **Strength $`k = 1`$ ($`u = 2`$):** Decomposing the gate into five deterministic rules (`0, 1, NOT-left, NOT-right, NAND`) with weights $`\bigl(1, u^2 - u + 1, u(u-1), u(u-1), (u-1)^3\bigr)/D`$ gives expected parent branching $`2\theta = 2/3 \lt 1`$ and a fully polynomial deterministic approximation scheme (`(8/9)^K` queue decay)—yet **exact** recovery of $`Z_{\text{marked}}`$ at $`u = 2`$ (degree $`\le 21`$) is **`#P`-complete** via tensor-product Lagrange interpolation to the virtual ideal-`NAND` point $`(t, v, z) = (5, 9/4, 18/25)`$!
2. **Strength $`k = 2`$ ($`u = 4`$):** Factoring the gate through binary channels $`J`$ ($`\eta_J \le 9/25`$) and $`B`$ ($`\eta_B \le 73/100`$) yields relative-entropy path contraction $`\rho = \frac{73}{100}\bigl(1 + \frac{9}{25}\bigr) = \frac{1241}{1250} \lt 1`$, deciding any fixed gap in deterministic polynomial time across arbitrary wire sharing and depth.
3. **Strength $`k = 3`$ ($`u = 8`$):** Iterating $`f(x) = \frac{512 - 112x - 343x^2}{513}`$ satisfies outward-rounded $`160`$-level bit restoration $`f^{160}(0.36) \lt 0.291502`$ and $`f^{160}(0.62) \gt 0.876811`$ with two-level wiring-variance multiplier $`K(2/3)K(1) = \frac{166005140}{191850201} \lt \frac{9}{10}`$, uniformly encoding all of `BPP` (and forcing Lee–Yang partition-function zeros onto $`[\frac{1}{2}, \frac{7}{9}]`$).

---

<a id="global-correlations"></a>

## Chapter 10. Global Correlations in Noisy Circuits

- **Local Cut Invisibility (`W/200` Wires):** Combining Shamir secret sharing over $`\mathbb{F}_{2^m}`$ with a deterministic linear code + noisy parity formulas produces a width-$`W`$ strength-$`3`$ circuit layer where **every** subset of $`\le W/200`$ wires has joint distribution *identical* under $`0`$ and $`1`$ payloads (defeating all degree-$`\le W/200`$ polynomial moment summaries), while a common logarithmic-depth suffix decodes the hidden bit to $`\le 0.301`$ vs. $`\ge 0.849`$.
- **Ancestral Covariance Enclosure & 7-Gate Separator:** Doob martingale increments bound wire covariance by $`|\mathrm{Cov}(X_a, X_b)| \le C_{ab} = \min\!\bigl(\frac{1}{4}, \sum_i s_i H_{ia} H_{ib}\bigr)`$ in $`O(s^2)`$ operations. On a $`7`$-gate strength-$`3`$ shared-coin separator (`r` and `r ^ b`), all four cut marginals are independent of $`b`$, while exact acceptance is $`\frac{1943015243537096}{2877874456177233} \approx 0.6752`$ ($`b = 0`$) vs. $`\frac{749636847236096}{2877874456177233} \approx 0.2605`$ ($`b = 1`$), certified immediately upon pinning the single shared coin.

---

<a id="weak-bias"></a>

## Chapter 11. Independent Weak Biases and Hidden Parity

Give gate $`v`$ independent private `NAND`/`NOR` bias $`t_v`$ ($`\mathbb{E}[s_{\text{out}} \mid a, b] = -(s_a + s_b)/2 - t_v(1 - s_a s_b)/2`$), and set $`H = \sum_{v=1}^G t_v^2`$.
- **Bounded $`H`$ (`P` Algorithm):** By Parseval and parity symmetry ($`|\widehat{f}(S)| \le 2^{-(|S|-1)/2}`$ for $`|S| \ge 1`$), the degree-$`\gt d`$ Walsh tail has squared mass $`\le \sum_{j \gt d} e_j(t_1^2, \dots, t_G^2) \le \sum_{j \gt d} H^j / j!`$. Reverse topological spin substitution truncated at degree $`d = O_B(1)`$ decides the `BPP` gap in $`(G+2)^{O(d+1)}` = \mathrm{poly}(G)$ deterministic time whenever $`H \le B`$. *(Example: on $`9`$-gate two-level ternary majority at $`t = 1/3`$ where $`H = 1`$, exact spin bias is $`13117/19683`$ and order-$`3`$ truncation gives $`95/144`$ with squared tail bound $`8331094/387420489`$.)*
- **Vanishing Power-Law Bias (`PromiseBPP` Amplifier):** Using $`E = \lceil 72j/t \rceil`$ sweeps of $`D(a,b) = \mathrm{Maj}(a,b,R)`$ across a $`K = s^2`$-site Gabber–Galil torus expander ($`\lambda_2 \le 5\sqrt{2}`$) simulates each `NAND` to error $`\delta`$ in $`O(t^{-2}\log^2(2/\delta))`$ gates (matching the KL data-processing lower bound $`\Omega(t^{-2}\log(1/\delta))`$ up to one log factor), making every $`t \le G^{-1/2+\varepsilon}`$ ($`0 \lt \varepsilon \lt 1/2`$) `PromiseBPP`-hard!

Next: [Part IV (Chapters 12–14) — Planar Max-Cut, Weak Formulas vs. Sharing, and Input Exploration](04-planar-counting-and-shared-wires.md)
