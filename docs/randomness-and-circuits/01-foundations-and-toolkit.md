# Parts I–III: Foundations, Toolkit, and MCSP Context

Back to index: [`docs/randomness-and-circuits/README.md`](README.md)

<a id="foundations"></a>

## 1. Foundations: Circuits, Spins, Random Tapes, and Relative Entropy

### 1.1 Circuits vs. Formulas and Gate Bases
A Boolean function $`f \colon \{0,1\}^n \to \{0,1\}`$ assigns one output bit to each $`n`$-bit input string. Over the full binary basis $`B_2`$, all $`2^4 = 16`$ two-input operations have unit gate cost; in the signed `AND`/`OR` basis, wire inversions are free while each two-input `AND` or `OR` costs one gate. A **circuit** is a directed acyclic graph whose internal nodes reuse intermediate wires freely (arbitrary fan-out), whereas a **formula** is a tree in which every gate output has fan-out $`1`$. When gates carry private random selectors, sharing a wire propagates the *same* sampled bit along every outgoing branch, whereas unfolding into a formula resamples independent noise on each copy.

### 1.2 Random Tapes, Spins, and Three Distinct Computational Tasks
Fix the external input $`x`$ to a randomized computation with $`m`$ independent fair coin bits $`r \in \{0,1\}^m`$. Its **acceptance probability** is $`p = \Pr_r[C(r) = 1]`$, and under the spin encoding $`s_b = (-1)^b \in \{+1, -1\}`$ its **signed bias** is
```math
\mu \;=\; \mathbb{E}[s_{\text{out}}] \;=\; \Pr[\text{out} = 0] - \Pr[\text{out} = 1] \;=\; 1 - 2p.
```
Under the standard `PromiseBPP` gap ($`p \le 1/3`$ vs. $`p \ge 2/3`$), we have $`|\mu| \ge 1/3`$, so any deterministic additive estimate of $`p`$ with error strictly below $`1/6`$ (or of $`\mu`$ with error strictly below $`1/3`$) decides the promise by comparing against $`1/2`$ (respectively $`0`$). Throughout the monograph, three computational tasks exhibit sharply separated complexities:
1. **Tape-wise agreement:** Approximating $`C(r)`$ on almost every individual random tape $`r`$ (which can require linear algebraic rank even when the underlying language is trivial).
2. **Exact tape / witness counting:** Computing $`2^m p`$ or an exact marked partition function $`Z_{\text{marked}}`$ to the last bit (which is `#P`-hard or `#W[1]`-hard even in weak-gate and zero-bias regimes where additive approximation is easy).
3. **Promised gap decision:** Distinguishing $`p \le (1 - g)/2`$ from $`p \ge (1 + g)/2`$ (the true requirement for $`\mathrm{P} = \mathrm{BPP}`$).

### 1.3 Three Probabilistic Gate Models
1. **Clean randomized circuit:** Deterministic gates over $`\mathbb{F}_2`$ (`XOR` = addition, `AND` = multiplication, `NOT` $`u = 1 + u`$) driven by $`m`$ independent fair primary input bits.
2. **Horn witness-weighted gates (Chapters 7–10):** Core variables $`x`$ coupled to auxiliary witness bits $`w`$ via Horn implications $`w \Rightarrow \ell`$. An assignment enabling $`b(x)`$ witnesses admits $`2^{b(x)}`$ completions, turning uniform model counting on a two-layer Horn formula into a Gibbs distribution on core traces.
3. **Private `NAND`/`NOR` selector gates (Chapters 11–18):** Each physical gate $`v`$ independently chooses `NAND` with probability $`(1 + t_v)/2`$ and `NOR` with probability $`(1 - t_v)/2`$ ($`t_v \in [-1, 1]`$). On equal signed inputs ($`00`$ or $`11`$), `NAND` and `NOR` agree deterministically (`1` on `00`, `0` on `11`); on mixed inputs ($`01`$ or $`10`$), output `1` has probability $`(1 + t_v)/2`$. At $`t_v = 0`$, the gate is equivalent to choosing one parent uniformly at random and negating it: $`\mathbb{E}[s_y \mid a, b] = -(s_a + s_b)/2`$.

### 1.4 Relative Entropy and Private Gate Activity
For a reference transcript law $`Q`$ and target transcript law $`P`$ with likelihood ratio $`L = P/Q`$ on $`\mathrm{supp}(Q)`$, the reverse relative entropy is
```math
D_{\mathrm{KL}}(Q \Vert P) \;=\; \mathbb{E}_Q\!\left[\ln \frac{Q}{P}\right] \;=\; -\mathbb{E}_Q[\ln L].
```
In the private-selector model, let $`I_v \in \{0, 1\}`$ indicate that gate $`v`$ receives unequal signed inputs on a transcript. While $`H = \sum_v t_v^2`$ charges every physical gate unconditionally, the **realized private activity**
```math
V \;=\; \sum_v t_v^2 I_v
```
charges *only* gates whose inputs actually disagree on that run.

---

<a id="toolkit"></a>

## 2. Mathematical Toolkit

- **Quadratic Gauss Sums over $`\mathbb{F}_2`$:** Every quadratic Boolean phase $`(-1)^{Q(x)}`$ on $`n`$ fair bits can be evaluated exactly in $`O(n^3)`$ operations by eliminating coupled pairs $`x_1 x_2 + x_1 A + x_2 B + D \mapsto 2(-1)^{D + AB}`$ (`0` if a nonzero affine residual remains at the end, or $`\pm 2^{-r/2}`$ where $`r`$ is the alternating polar rank).
- **Walsh–Fourier Expansion & Parseval:** For $`f \colon \{\pm 1\}^m \to \mathbb{R}`$, $`f(s) = \sum_{S \subseteq [m]} \widehat{f}(S)\prod_{i \in S} s_i`$ with $`\sum_S \widehat{f}(S)^2 = \mathbb{E}[f^2]`$. Under independent biases $`\mathbb{E}[s_i] = t_i`$, $`\mathbb{E}[f] = \sum_S \widehat{f}(S)\prod_{i \in S} t_i`$.
- **Planar Ising / Dimer Pfaffians (Fisher–Kasteleyn):** On any plane subcubic graph with edge weights $`A_e(1 + x_e s_u s_v)`$, every marked-spin correlation $`Z_T = \sum_s (\prod_{v \in T} s_v)\prod_e w_e(s_u, s_v)`$ reduces via vertex-gadget expansion and Kasteleyn orientation to a skew-symmetric determinant / Pfaffian computable in deterministic polynomial time.
- **KL Contraction, Pinsker, and Martingale Stopping:** Binary divergence $`D_{\mathrm{bin}}(p \Vert q) \ge 2(p - q)^2`$ controls total variation; Doob's optional stopping and maximal inequalities control hitting probabilities of likelihood and population martingales.

---

<a id="project-context"></a>

## 3. Anchored Synchronization, Tagged Matchings, and the Multiplexer Census

### 3.1 The 24-Symbol 128-Bit Self-Synchronizing Code
Chapters 1 and 2 analyze binary encodings of graph-to-grammar reductions (Casel et al.; Chen) over a $`24`$-symbol source alphabet ($`7`$ vertex digits, $`7`$ separator digits, star, mark `#`, $`2`$ punctuation symbols, and $`6`$ delimiters). Each symbol maps to a fixed $`128`$-bit block (`32` hex digits, verified exhaustively in [`check_randomness_monograph.py`](../../research/replays/randomness-and-circuits/check_randomness_monograph.py) across all $`24 \times 24 \times 128 = 73{,}728`$ circular codeword-pair bit windows): the $`64`$-bit boundary marker (last $`32`$ bits of block $`a`$ followed by first $`32`$ bits of block $`b`$) occurs **exclusively** at offset $`96`$ and uniquely identifies the ordered symbol pair $`(a, b)`$.

### 3.2 Rectangle Covers vs. Direct Address Circuits (`64` vs. `11`)
On a triangle-free simple graph with $`m`$ edges and minimum vertex cover $`\tau`$, the $`2 \times 2`$ tagged edge-incidence matrix $`\begin{pmatrix} D \lor A & D \cr A & D \end{pmatrix}`$ has exact combinatorial rectangle-cover partition number $`m + \tau`$. Yet on a matching of $`m = 2^r`$ disjoint edges ($`A = 0`$, $`\tau = 2^r`$), the table simplifies to $`[e = f] \land (\neg b \lor c)`$ and has **exact** circuit size $`2r + 1`$ ($`r`$ equality gates, $`1`$ tag gate, $`r`$ `AND`s). At $`r = 5`$ ($`32`$ edges), combinatorial rectangles certify $`64`$, whereas the exact minimum circuit uses **$`11`$ gates**.

<a id="multiplexer-census"></a>

### 3.3 Complete Eight-Data Multiplexer Specialization Census ($`3^8 = 6{,}561`$)
Over the signed `AND`/`OR` basis with unrestricted wire sharing and free constants/inversions, the exact minimum gate count of the $`3`$-address, $`8`$-data multiplexer under all $`3^8 = 6{,}561`$ partial constant specializations ($`k`$ free data inputs and $`8 - k`$ data slots fixed to $`0`$ or $`1`$) is:

| Free data $`k`$ | Labeled choices $`\binom{8}{k}2^{8-k}`$ | Exact minimum signed `AND`/`OR` gate distribution |
|---:|---:|---|
| `0` | `256` | `0 (8), 1 (24), 2 (64), 3 (30), 4 (104), 5 (8), 6 (18)` |
| `1` | `1,024` | `3 (208), 4 (96), 5 (384), 6 (208), 7 (112), 8 (16)` |
| `2` | `1,792` | `5 (168), 6 (432), 7 (704), 8 (288), 9 (200)` |
| `3` | `1,792` | `8 (544), 9 (688), 10 (432), 11 (128)` |
| `4` | `1,120` | `10 (24), 11 (664), 12 (416), 13 (16)` |
| `5` | `448` | `13 (96), 14 (352)` |
| `6` | `112` | `16 (112)` |
| `7` | `16` | `19 (16)` |
| `8` | `1` | `21 (1)` |

<a id="affine-record-context"></a>

### 3.4 Why Linear Reweighting of Local Gate Elimination Saturates at Coefficient Four
In single-step affine gate elimination with gate weight $`w \gt 0`$, active unpaired parameter weight $`u`$, and paired-variable weight $`p`$, charging $`c`$ units of potential per affine dimension spent across the two tight local moves imposes $`c \le 2w + 2u - p`$ and $`u \le 2w + p`$, summing immediately to $`c - u \le 4w`$ (attained at $`(w, u, p, c) = (1, 6, 4, 10)`$). Surpassing $`4n`$ therefore requires either global topological invariants such as **anisotropic cubic-kernel cutwidth** (achieving $`s_n \gt 4.6177n`$ in [`anisotropic-cutwidth-46177.md`](../../research/proofs/anisotropic-cutwidth-46177.md)) or multi-step / global circuit-minimality invariants ([`minimal-circuit-4n-analysis.md`](../../research/proofs/minimal-circuit-4n-analysis.md)).

Next: [Part IV (Chapters 1–6) — Descriptions, Algebraic Rank, and Error Filters](02-descriptions-and-quadratic-slices.md)
