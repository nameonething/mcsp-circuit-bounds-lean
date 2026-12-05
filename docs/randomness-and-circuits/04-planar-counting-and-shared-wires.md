# Part IV (Chapters 12–14): Planar Counting, Shared Weak Wires, and Input Exploration

Previous: [`03-horn-marginals-and-gate-strength.md`](03-horn-marginals-and-gate-strength.md) · Index: [`README.md`](README.md) · Next: [`05-activity-entropy-and-priorities.md`](05-activity-entropy-and-priorities.md)

---

<a id="planar-counting"></a>

## Chapter 12. Planar Counting, One Reference Vertex, and the BPP Gap

1. **Planar-Plus-One-Reference Max-Cut Encoding:** Planarizing any clean $`S`$-gate circuit via $`12`$-`NAND` three-triangle `XOR` swap gadgets produces $`G = O(S^2)`$ planar gates, where each gate $`y = \neg\mathrm{Maj}(a, b, R_i)`$ is a planar $`K_4`$ of three `NAE` triangles (`score <= 6`). Attaching all selector pins to **one** reference vertex $`r`$ yields a simple subcubic graph $`H`$ with known Max-Cut value, known maximizer count $`2^m`$, and **`H - r` planar of maximum degree $`3`$** (`33` vertices, `38` edges, optimum `35` for a two-coin `NAND`).
2. **Exact Planar Algorithms (`1` Coefficient in `P`, $`f`$ Faces in $`2^{O(f)}\mathrm{poly}`$):**
   - Every individual selector Walsh coefficient $`\widehat{h}(S)`$ of *arbitrary* degree is computed **exactly** in deterministic polynomial time via Fisher–Kasteleyn planar dimer Pfaffians.
   - If the neighbors of $`r`$ lie on $`f`$ supplied faces of $`H - r`$, exact conditioning runs in $`2^{O(f)}\mathrm{poly}(|H|)`$ deterministic time (`P` for $`f = O(\log |H|)`$, and $`2^{O(\sqrt{|V|})}\mathrm{poly}`$ in general via planar separators).
3. **Sharp Planar Boundaries & Opposite-Gap Indistinguishability:**
   - **Single-face boundary gate:** Any planar Max-Cut gadget whose external terminals lie on one face errs with probability $`\ge 1/3`$ on `NAND` (attained with $`6`$ maximum extensions per row), and $`n`$ crossed boundary wires succeed simultaneously with probability $`\le 2^{-\lfloor n/2 \rfloor}`$.
   - **Degree-$`2k`$ Walsh invisibility:** Padding `NAND` vs. `AND` through $`k`$ planar `XOR` pairs $`(x \oplus U_j) \oplus U_j`$ ($`G = 8k + 1`$, where one `4`-`NAND` `XOR` has spin transfer $`\rho(t) = \frac{t + t^3}{2}`$) gives clean acceptance $`1/4`$ vs. $`3/4`$ while $`\widehat{h}_+(S) = \widehat{h}_-(S)`$ for **every** mask $`|S| \le 2k`$!
   - **Exact common-filter & query bounds:** Across the $`256`$ pair-selector words, slopes $`\gamma \in \{-1, -\frac{1}{2}, 0, \frac{1}{2}, 1\}`$ occur $`(2, 12, 228, 12, 2)`$ times, proving a sharp maximum common-filter density of **$`\frac{3}{2 \cdot 64^k}`$** (attained by three cosets $`A \cup (A + v_3) \cup (A + v_5)`$, minimum affine rank $`6k`$) and an adaptive coefficient-oracle lower bound of $`Q \ge \frac{(64/13)^k}{3(8k+1)}`$.

---

<a id="formula-ancestry"></a>

## Chapter 13. Weak Gates in Formulas and Circuits with Shared Wires

At private bias $`t \in [0, 1]`$, each physical gate decomposes backward as `NOT(a)` w.p. $`(1 - t)/2`$, `NOT(b)` w.p. $`(1 - t)/2`$, and `NAND(a, b)` w.p. $`t`$.
- **Formulas (`Tree Ancestry`):**
  - *Algorithm:* Bounding the number of two-parent `NAND` events along backward tree ancestry decides $`G`$-gate formulas in deterministic polynomial time when $`|t_v| \le C/\log_2(G + 1)`$, and in quasipolynomial time $`2^{O((G+1)^{\log_2(1+\tau)}\log(G+2))}`$ at any fixed cap $`\tau \lt 1`$.
  - *Sharp 1-`NAND` formula error:* Any $`N`$-leaf formula with biases $`|t_v| \le t`$ errs on `NAND` with probability $`\delta_*(N, t) = \Theta(N^{-\lambda})`$ where $`\lambda = -\log_2(1 - t)`$—requiring $`N = 2^{\Theta(1/t)}`$ formula leaves for constant error vs. $`O(t^{-2})`$ shared-wire gates!
- **Shared Wires (`Compiler, Parity, & Intermediate Bias`):**
  - *Shared-wire compiler:* Combining the $`O(t^{-2})`$ constant-error cell with Pippenger bundle restoration simulates size-$`S`$ circuits in **$`O(t^{-2} S \log(S + 2))`$** physical gates (saving a $`\log S`$ factor over naive per-gate union bounds).
  - *Parity bounds:* Reliable $`n`$-bit parity requires both $`H = \Omega(n)`$ and $`G = \Omega\!\bigl(\frac{n \log n}{\ln(2/(1-\tau))}\bigr)`$; at $`t = 1/\lceil\sqrt{\log_2 n}\rceil`$, this leaves **$`\Omega(n \log n)`$ vs. $`O(n \log^2 n)`$** (**Proposed Project 1**).
  - *Subexponential derandomization payoff:* Solving the shared-wire gap at common bias $`t \le (\log_2 G)/\sqrt{G}`$ (**Proposed Project 3**) compiles via $`t = 2^{-\Theta(\sqrt{S\log S})}`$ into a **$`2^{O(\sqrt{S\log S})}`$-time deterministic simulation** for size-$`S`$ `BPP` circuits!

---

<a id="shared-gate-sampling"></a>

## Chapter 14. Input Exploration and `#W[1]` Private-Choice Hardness

1. **$`O(1 + H)`$ Primary-Input Exploration Bound:** Even with arbitrary wire sharing and unbounded depth, backward branching from $`q`$ outputs under the 3-way decomposition reaches $`K`$ distinct primary input coordinates with generating function $`\mathbb{E}[z^K] \le \sqrt{2}\,\rho(z)^q \exp(\rho(z)^2 H)`$ and expectation
```math
\mathbb{E}[K] \;\le\; 1 + 3q + 50H.
```
   - *Consequences:* An explicit circuit-independent small-bias / AGHP sampler replaces $`m`$ fair primary coins by $`O(q + H + \log(1/\eta) + \log\log m)`$ seed bits (and eliminates residual wires in $`2^{O(q + H + w)}\mathrm{poly}(n, 1/\eta)`$ deterministic time for induced width $`w`$), while any function depending essentially on $`n_{\text{ess}}`$ bits requires $`H = \Omega(n_{\text{ess}})`$ ($`\Omega(n_{\text{ess}}/t^2)`$ gates, tight for `AND` trees) and has Fourier $`\ell_1`$ norm $`\|\widehat{F}\|_1 \le \sqrt{2}\,4^q e^{16H}`$ (exponential growth in $`H`$ is attained via `XOR` trees).
2. **Private-Only Limits (`H = 0` List Evasion & `#W[1]` Matchings):**
   - At $`H = 0`$ with no primary inputs, for *any* $`N`$ prescribed length-$`G`$ selector words ($`G \ge N\lceil\log_2(4N)\rceil`$), an explicit $`G`$-gate circuit accepts all $`N`$ words while its true uniform acceptance probability is $`\le 1/4`$ (forcing universal selector-tape lists to have size $`\Omega(G/\log G)`$).
   - **Single-statistic `#W[1]`-hardness:** Sharing one neighbor-selection tree per left vertex of a bipartite graph encodes $`k! m_k`$ ($`k`$-matchings) into the residue $`\bigl[T B^k P(1/B)\bigr] \bmod B`$ of **one** exact acceptance probability at $`H = k - 1`$ (no primary coins), and likewise into $`\bigl[(-2)^{k-1} T B^k \widehat{h}(S)\bigr] \bmod B`$ of **one** $`(k - 1)`$-selector Walsh coefficient at $`H = 0`$!

Next: [Part IV (Chapters 15–18), Part V & Appendices — Activity, Entropy, Routing, and Research Priorities](05-activity-entropy-and-priorities.md)
