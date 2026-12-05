# How Much Does Randomness Buy?

*A companion course and 18-chapter research monograph on $`\mathrm{P}`$ versus $`\mathrm{BPP}`$, Boolean circuits, and the cost of describing a computation*

This directory contains the GitHub-native multi-page edition of the 18-chapter companion monograph investigating how deterministic circuit descriptions, algebraic slice counting, local constraint marginals, planar Max-Cut Pfaffians, weak private gate selectors, and relative-entropy / activity budgets govern bounded-error randomized computation ($`\mathrm{P}`$ vs. $`\mathrm{BPP}`$) alongside the Minimum Circuit Size Problem (`MCSP`).

- **Executable verification suite:** [`research/replays/randomness-and-circuits/check_randomness_monograph.py`](../../research/replays/randomness-and-circuits/check_randomness_monograph.py)
- **Unified MCSP & BPP roadmap:** [`research/proofs/unified-mcsp-bpp-monograph-and-roadmap.md`](../../research/proofs/unified-mcsp-bpp-monograph-and-roadmap.md)
- **Main MCSP Lean monograph:** [`docs/monograph/README.md`](../monograph/README.md)

---

## Structure & Reading Routes

| Part | File | Coverage |
|---|---|---|
| **I–III** | [`01-foundations-and-toolkit.md`](01-foundations-and-toolkit.md) | Opening lessons from first principles, first-reading overview of all 18 thresholds, mathematical toolkit (Gauss sums, Walsh/Fourier characters, Pfaffians, KL/pinsker/martingale bounds), 24-symbol 128-bit synchronization table, $`3^8 = 6{,}561`$ multiplexer census, and MCSP context |
| **IV (Ch. 1–6)** | [`02-descriptions-and-quadratic-slices.md`](02-descriptions-and-quadratic-slices.md) | Anchored grammar cutoffs (Ch. 1), hard truth tables in cycle words & $`6`$-query decoding (Ch. 2), hardness assumptions & product-parity simulation (Ch. 3), quotient-rank $`K = \mathrm{rank}[A\;B] - \mathrm{rank}\,A`$ & 4-vertex path cubic reductions (Ch. 4), SoS expander obstructions (Ch. 5), and gate-error inner-product filtering (Ch. 6) |
| **IV (Ch. 7–11)** | [`03-horn-marginals-and-gate-strength.md`](03-horn-marginals-and-gate-strength.md) | Bipartite $`[1/3, 2/3]`$ parity balance & Horn 2-CNF majorities (Ch. 7), degree-$`6`$ contraction vs. degree-$`7`$ tree bistability & $`672`$-guard encoding (Ch. 8), strength-$`1/2/3`$ witness gates & `#P` virtual NAND interpolation (Ch. 9), $`W/200`$ local privacy vs. ancestral covariance bounds (Ch. 10), and weak-bias $`H = \sum t_v^2`$ expansion vs. torus amplification (Ch. 11) |
| **IV (Ch. 12–14)** | [`04-planar-counting-and-shared-wires.md`](04-planar-counting-and-shared-wires.md) | Planar-plus-one-reference Max-Cut, $`2^{O(f)}`$-face Pfaffians, $`\frac{3}{2\cdot 64^k}`$ common-filter optimality & $`(64/13)^k`$ query lower bounds (Ch. 12), weak-gate formulas ($`\Theta(N^{\log_2(1-t)})`$) vs. shared-wire compilers & parity bounds (Ch. 13), and $`\mathbb{E}[K] \le 1 + 3q + 50H`$ input exploration vs. `#W[1]` $`k`$-matching hardness (Ch. 14) |
| **IV (Ch. 15–18), V & App.** | [`05-activity-entropy-and-priorities.md`](05-activity-entropy-and-priorities.md) | Private activity rate $`a = 1/2`$ & damped analytic continuation (Ch. 15), exact moment cutoff $`\mathbb{E}_0 e^{V/4} = 3/2`$ & 8-site audit (Ch. 16), reverse-entropy endpoint $`D_{\mathrm{KL}}(P_0 \Vert P_t) \le \ln(3/2)`$ & inverse-Gaussian limit (Ch. 17), optimized two-gate routing $`D_2`$ & $`2^{-\kappa\sqrt{N}}`$ serial-guard law (Ch. 18), three next-step research projects, practical PIT implications, and Appendices A–B |

---

## Thresholds Across All Eighteen Chapters at a Glance

| Chapter | Model & Parameter | Deterministic Tractable Regime | `PromiseBPP` / Counting / Oracle Barrier |
|---:|---|---|---|
| **1–2** | Anchored SLP grammar word (`K = 3073`) | Consecutive $`2K_3`$ copies: $`O(\log |w|)`$ gates | Permuted single cycle $`C_N`$: $`\ge \lfloor N/4 \rfloor`$ gates; $`6`$ nonadaptive table queries decode substrings |
| **3–4** | Algebraic circuit quotient rank $`K`$ | Exact count in $`2^K \mathrm{poly}`$ (`P` for $`K = O(\log n)`$) | Tape-wise agreement forces $`K \ge t\log_2(4/3) - O(1)`$; 4-vertex path encodes arbitrary cubics |
| **5–6** | Real SoS degree $`2d`$ / gate-error filter | Word-aligned $`\mathbb{Z}/4\mathbb{Z}`$ solver in `P`; density-$`1/2`$ filter keeps bias $`2^{1-g}\mu`$ | SoS interval is $`[0,1]`$ whenever $`6(d+1)\Delta \lt hN`$; constant-gap filter requires degree $`\Omega(\log g)`$ |
| **7–8** | Pairwise Horn witness degree $`\Delta`$ | Bipartite parity in $`[1/3, 2/3]`$; FPTAS & marginal scheme for $`\Delta \le 6`$ | $`\Delta = 7`$ tree bistability ($`\lt 0.437`$ vs. $`\gt 0.610`$); `PromiseBPP`-hard at $`\Delta \le 672`$ |
| **9–10** | Witness repetition strength $`k \in \{1,2,3\}`$ | $`k = 1`$ additive FPTAS; $`k = 2`$ (`u = 4`) gap in `P` ($`\rho = 1241/1250 \lt 1`$) | Exact $`k = 1`$ count is `#P`-complete; $`k = 3`$ (`u = 8`) is `PromiseBPP`-hard & hides bits from $`\le W/200`$ wires |
| **11** | Private NAND/NOR selector budget $`H = \sum t_v^2`$ | `P` for bounded $`H \le B`$ via truncated spin substitution | `PromiseBPP`-hard at common bias $`t \le G^{-1/2+\varepsilon}`$ ($`\forall \varepsilon \gt 0`$) via $`O(t^{-2})`$ torus sweeps |
| **12** | Planar + 1-reference Max-Cut ($`f`$ faces) | Exact $`2^{O(f)}\mathrm{poly}`$ Pfaffian solver; single coefficient in `P` | $`8k+1`$-gate pair agrees through degree $`2k`$; max filter density $`\frac{3}{2\cdot 64^k}`$; $`\ge \frac{(64/13)^k}{3(8k+1)}`$ queries |
| **13–14** | Weak-gate formulas vs. shared wires | Formula gap in `P` at $`|t| \le C/\log_2(G+1)`$; seed $`O(q + H + \log(1/\eta) + \log\log m)`$ | 1-NAND formula error $`\Theta(N^{\log_2(1-t)})`$; exact $`H = k - 1`$ prob or $`H = 0`$ Walsh coeff is `#W[1]`-hard |
| **15–16** | Activity $`V = \sum t_v^2 I_v`$, moment $`\mathbb{E}_0 e^{aV}`$ | `P` at rate $`a \ge 1/2`$ (vanishing bias) and at $`a = 1/4`$, fixed $`M \lt 3/2`$ | `PromiseBPP`-hard for $`0 \lt a \lt 1/2`$ and **at exact budget $`\mathbb{E}_0 e^{V/4} \le 3/2`$** |
| **17–18** | Reverse entropy $`D(P_0 \Vert P_t)`$ & two-gate $`D_2`$ | `P` for $`D(P_0 \Vert P_t) \le \ln(3/2)`$ and $`D_2 \le \ln(3/2) + 2^{-CN}`$ | `PromiseBPP`-hard at $`0 \lt D_2 - \ln(3/2) \le 2^{-N^\eta}`$ ($`\forall \eta \lt 1`$) and $`D(P_0 \Vert P) \le \ln(3/2) + 2^{-\kappa\sqrt{N}}`$ |
