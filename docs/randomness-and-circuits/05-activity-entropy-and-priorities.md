# Part IV (Chapters 15–18), Part V & Appendices: Activity, Entropy, Routing, and Priorities

Previous: [`04-planar-counting-and-shared-wires.md`](04-planar-counting-and-shared-wires.md) · Index: [`README.md`](README.md)

---

<a id="private-activity"></a>

## Chapter 15. Private Gate Activity and the Critical Rate $`a = 1/2`$

Charging $`V = \sum_v t_v^2 I_v`$ only at gates receiving unequal inputs (`I_v = 1`), let $`\mathbb{E}_0`$ denote expectation under all-fair selectors ($`P_0`$) and $`d(u) = \frac{1}{2}\bigl((1+u)\ln(1+u) + (1-u)\ln(1-u)\bigr)`$.
- **Above & At Critical Rate (`P` Algorithm):** Under $`\mathbb{E}_0[e^{aV}] \le M`$, analytic continuation of the damped moment $`A(z) = \mathbb{E}_0[F L_z e^{-szV}]`$ from $`z = 0`$ to $`z = 1`$ across overlapping Taylor disks decides the gap in deterministic polynomial time whenever $`a \ge \kappa(\tau) := d(\tau)/\tau^2`$ (for fixed bias cap $`|t_v| \le \tau \lt 1`$) and whenever **$`a \ge 1/2`$** for vanishing max bias (the endpoint $`a = \kappa(\tau)`$ / $`a = 1/2`$ follows via Doob's maximal inequality on the likelihood martingale $`N_j = \ln L_{1,j} - B_j`$).
- **Below Critical Rate (`PromiseBPP`-Hardness):** For every fixed $`0 \lt a \lt \kappa(\tau)`$ (and every $`0 \lt a \lt 1/2`$ even at common bias $`t \le G^{-1/2+\varepsilon}`$), stopped unary walks / monotone interval guards guard a full `BPP` computation while keeping $`\mathbb{E}_0[e^{aV}] \le M`$ bounded.

---

<a id="fixed-moment-gap"></a>

## Chapter 16. The Exact Moment Budget $`M_* = 3/2`$ and Phase-Transition Audit

Fix subcritical rate $`0 \lt a \lt 1/2`$ and promised signed gap $`g \in (0, 1)`$, with vanishing max bias $`\max_v |t_v| \to 0`$. Define
```math
x_0 \;=\; 2a, \qquad b \;=\; \frac{-\ln(1 - g)}{1 - 2a}, \qquad M_* \;=\; (1 - g)^{-2a/(1 - 2a)}.
```
At the standard `BPP` gap $`g = 1/3`$ and rate $`a = 1/4`$, the exact moment cutoff is **$`M_* = 3/2`$**:
1. **Strictly below $`M_*`$ (`P`):** For every fixed $`M \lt M_*`$, tilting $`P_0`$ to the guide law $`Q`$ with bias $`u_x = \tanh(x\,\mathrm{atanh}\,u)`$ ($`0 \lt x \lt 2a`$) satisfies Hölder's inequality $`R(M) = M^{-(1-2a)/(2a)} \gt 1 - g`$, allowing damped continuation around $`Q`$ to decide the gap in `P`.
2. **At $`M_* = 3/2`$ (`PromiseBPP`-Hard):** Combining one coarse initial step of vanishing bias $`t`$ with a fine reflected random walk of bias $`\mu = t^8`$ concentrates $`L_T`$ near $`1 - g = 2/3`$ while keeping $`\mathbb{E}_0[e^{V/4}] \le 3/2`$, uniformly reducing every `BPP` language! (With homogeneous common bias $`t \le G^{-1/2+\varepsilon}`$, any fixed $`M \gt 3/2`$ suffices.)
3. **8-Site Manuscript Audit (`9/16` vs. `5/8`):** On the $`8`$-site cyclic pairing `11110000` ($`Z = 4`$ ones, $`j = 3`$ `11`-pairs, $`m = 2`$ mixed pairs) at $`t = 1/2`$, the true conditional expected density after one positive-comparison layer is $`3/8 + (2/8)(3/4) = \mathbf{9/16}`$, whereas `10101010` ($`m = 8`$) gives $`3/4`$ and a density-only drift formula gives $`5/8`$—isolating why boundary-transition counts must be controlled; the stopped-walk proof establishes the exact fixed-bias rate $`\kappa(t) = d(t)/t^2`$ unconditionally.

---

<a id="entropy-gap"></a>

## Chapter 17. Deterministic Decision at the Reverse-Entropy Boundary $`\ln(3/2)`$

Let $`\ell = -\ln(1 - g)`$ ($`\ell = \ln(3/2)`$ at $`g = 1/3`$) and $`D = D_{\mathrm{KL}}(P_0 \Vert P_t) = -\mathbb{E}_0[\ln L]`$.
- **At & Below $`D \le \ell`$ (`P` Algorithm):** Setting $`c = 1 - g`$ and $`y = \ln(L/c)`$ ($`y \ge -B`$ where $`B = O(N)`$ in explicit description length $`N`$), the global quadratic minorant $`e^y \ge 1 + y + \alpha y^2`$ ($`\alpha = (e^{-B} - 1 + B)/B^2 \ge \Omega(1/N)`$) expands via degree-$`7`$ spin polynomials under $`P_0`$. Either $`\mathbb{E}_0[y^2]`$ is inverse-polynomially large—forcing target mass strictly past the `1/2` threshold—or $`L`$ concentrates near $`c`$ so low-degree approximation decides the gap **even at exact equality $`D = \ln(3/2)`$**! (For vanishing bias, mean activity $`\mathbb{E}_0[V] \le B_0 \lt 2\ell`$ also lies in `P`.)
- **Exponentially Close Above $`\ell`$ (`PromiseBPP`-Hard):** Dyadic interval-walk guards of circuit bit-length $`N`$ encode every `BPP` language within
```math
\ell \;\lt\; D_{\mathrm{KL}}(P_0 \Vert P_t) \;\le\; \ell + 2^{-N^\eta} \qquad (\forall\,\eta \lt 1/2),
```
while simultaneously satisfying **$`\frac{1}{2}\mathbb{E}_0[V] \le \ell`$** via the fourth-order gate saving $`\lambda(u) \ge u^2/2 + u^4/4`$!
- **Inverse-Gaussian Limit at $`\mathbb{E}_0[e^{V/4}] \le 3/2`$:** Adding $`\mathbb{E}_0[(W + 2\ell)^2] \ge \varepsilon`$ ($`W = \ln L - V/4`$) puts the exact-$`3/2`$ moment boundary in `P`, whereas $`\mathbb{E}_0[(W + 2\ell)^2] \to 0`$ forces $`V`$ under $`P_0`$ to converge to the inverse-Gaussian law $`\mathbb{E}[e^{s V_\infty}] = \exp\!\bigl\{2\ell\bigl(\frac{3}{4} - \sqrt{\frac{9}{16} - 2s}\bigr)\bigr\}`$.

---

<a id="routing-entropy"></a>

## Chapter 18. Optimized Two-Gate Routing $`D_2`$ and the $`2^{-\kappa\sqrt{N}}`$ Serial-Guard Law

Allow the reference law $`Q_a`$ to optimize routing probabilities $`a_v \in [0, 1]`$ on up to **two** gates whose mixed events are mutually exclusive ($`\mathbb{E}_0[I_i I_j] = 0`$). By exact two-gate additivity $`D(a_i, a_j) = D_i(a_i) + D_j(a_j) - D(P_0 \Vert P)`$ and 1-D convex minimization ($`Z = (1 - q) + q e^{-D_{\text{pay}}}`$, $`\beta^* = q e^{-D_{\text{pay}}} / Z`$), define $`D_2 = \min_{|S| \le 2,\,\text{excl.}} D_{\mathrm{KL}}(Q_a \Vert P)`$:
1. **Algorithmic $`D_2`$ Horizon (`P`):** $`D_2 \le \ell + 2^{-CN}`$ is decided in deterministic polynomial time (including automatic detection of support-excluded target atoms when $`\beta^* \in \{0, 1\}`$). *(Exact example: at $`q = 3/4`$ and positive payload gate $`4/5`$, $`Z = 17/20`$, $`\beta^* = 12/17`$, $`a_* = 5/17`$, $`D_2 = \ln(20/17) \lt \ln(3/2)`$, certifying acceptance $`29/40`$ vs. $`11/40`$.)*
2. **Near-Linear Exponential Closeness (`PromiseBPP`):** Three-check endpoint guards encode every `BPP` language within
```math
0 \;\lt\; D_2 - \ell \;\le\; 2^{-N^\eta} \qquad (\forall\,0 \lt \eta \lt 1).
```
3. **Architectural Square-Root Law Under All-Fair Reference $`P_0`$:** Calibrated $`m`$-step serial guards achieve $`\ell \lt D_{\mathrm{KL}}(P_0 \Vert P) \le \ell + 2^{-\kappa_g\sqrt{N}}`$ (`PromiseBPP`-hard), and *every* serial guard with separately written rational biases obeys the matching bit-length tradeoff $`N \ge \sum_{j=1}^s \log_2 z_j = \frac{s(s+1)}{2} - O_g(s)`$, forcing
```math
\max\!\bigl\{2^{-m},\, \mathbb{E}_0[y^2]\bigr\} \;\ge\; k_g\,2^{-\sqrt{2N}}.
```

---

<a id="research-directions"></a>

## Part V. Research Priorities, Practical Payoffs, and Appendices

### 1. Why Pause Direct Entropy Tightening & Three Focused Next Theorems
Moving $`D_2 - \ell`$ even closer to zero refines guard calibration without exposing the payload computation on the exponentially rare reference-surviving branch. Three concrete problems offer clean, falsifiable mathematical targets:
1. **Reliable Weak-Gate Parity at $`t = 1/\lceil\sqrt{\log_2 n}\rceil`$: Close $`\Omega(n \log n)`$ vs. $`O(n \log^2 n)`$** (Ch. 13).
2. **Four-Address Half-Free / Half-Parity Multiplexer Lower & Upper Bounds** extending the exact $`3^8 = 6{,}561`$ three-address census (`21` gates full, `19` with one fixed datum; Part III §3.3).
3. **Shared-Wire Gap Decision at Common Bias $`0 \le t \le (\log_2 G)/\sqrt{G}`$** (Ch. 11 & Ch. 13).

<a id="weak-gate-practical"></a>

### 2. Practical Implications of Solving Project 3
A polynomial-time gap decider for $`t \le (\log_2 G)/\sqrt{G}`$ yields a **$`2^{O(\sqrt{S\log S})}`$ deterministic worst-case simulation** for any size-$`S`$ `BPP` circuit (beating $`2^{\Theta(S)}`$ seed enumeration whenever $`m = \Theta(S)`$), giving zero-error worst-case verification for symbolic Polynomial Identity Testing (Schwartz–Zippel) as a deterministic complement to repeated Monte Carlo testing ($`249`$ runs achieve error $`\lt 10^{-6}`$ by Hoeffding).

<a id="worked-lab"></a>
<a id="glossary"></a>

### 3. Executable Lab & Verification Scope (Appendices A–B)
All finite tables and rational certificates across Chapters 1–18—including the $`73{,}728`$-window synchronization audit, $`C_6`$ (`60` undirected labelings) vs. $`2K_3`$, the two-gate $`D = \ln(3/2)`$ transcript check (`(0,0),(1,0),(1,1)` masses `1/2, 1/4, 1/4` vs. `1/6, 1/6, 2/3`), the `11110000` (`9/16`) vs. `10101010` (`3/4`) circle audit, `#W[1]` $`K_{3,3}`$ matching extraction, and $`D_2`$ routing (`29/40`, `1021/1280`)—are replayed from scratch in [`research/replays/randomness-and-circuits/check_randomness_monograph.py`](../../research/replays/randomness-and-circuits/check_randomness_monograph.py).
