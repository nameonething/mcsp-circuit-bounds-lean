# Collision obstructions for the Polynomial–Hadamard graph writer and the three structural laws for Levin's question

In §4.9 of the monograph (`selection-canonicalorbit`), any two 3-CNF formulas $(A_0, A_1)$ are embedded into canonical ternary formulas $(D_0, D_1)$ whose serialized polynomial encodings over $\mathbb{F}_{2^h}$ satisfy $F_1(X) = F_0(X + 1)$ identically, forcing exact equality of unrestricted $B_2$ circuit minima $C_{B_2}(T_{D_0}) = C_{B_2}(T_{D_1})$ via a single primary-input negation. In `single-budget-cubic-cutoff.md`, the *tagged edge-incidence* graph writer achieves the same zero-slack equality $C_{B_2}(T_{G_{\text{left}}}) = C_{B_2}(T_{G_{\text{right}}})$ on connected simple triangle-free cubic graphs at $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$ via the cross-wire swap $e_0 \leftrightarrow f_0$.

By contrast, attempting to realize $P_-(X) = P_+(X + 1)$ on twice-subdivided cubic graphs under the **Polynomial–Hadamard writer** $T_G(x, z) = \langle z, P_G(x) \rangle$ stalled on a $600$-vertex calibration ring pair $(H_+, H_-)$ (`600-vertex-labeling-search.md`). This note proves mathematically why sparse-graph translation collisions are obstructed, isolates what remains open at the single square-root budget $K(N)$ for Polynomial–Hadamard, and synthesizes the three structural laws that any unconditional deterministic reduction for Levin's question must satisfy.

---

## 1. Closed upper subsystem and overconstraint on the 600-vertex ring pair

Recall the encoding on $N = 600$ vertices: label $`v \in \{1, \dots, 600\}`$ writes its sorted neighbor labels into row $j = v - 1$ at exponents $3j, 3j+1, 3j+2$ (padding degree-$`2`$ rows with $0$ in $3j+2$), forming $P(X) = \sum_{e=0}^{1799} c_e X^e$ over $\mathbb{F}_{4096}$. Under $X \mapsto X + 1$ in characteristic two,

```math
S(c)_i = \bigoplus_{\substack{0 \le e \lt  1800 \\ (e \mathbin{\&} i) = i}} c_e \qquad (0 \le i \lt  1800).
```

The $600$-vertex search partitioned labels into three bands: Band $0$ ($1\text{--}255$), Band $1$ ($256\text{--}511$), and Band $2$ ($512\text{--}600$, $89$ vertices).

### Proposition 1 (Band-2 self-closure and local row-512 map)

*On any $1{,}800$-coefficient array:*
1. *The $264$ exponents $1536, \dots, 1799$ (all $88$ rows for labels $513\text{--}600$) form a **closed invariant linear subsystem** under $S$: no exponent $e \lt  1536$ contributes to $S(c)_i$ for $i \ge 1536$.*
2. *Row $512$ ($j = 511$, exponents $1533, 1534, 1535$) receives **zero** contributions from rows $513\text{--}600$ and transforms purely locally as*

```math
(c_{1533}, c_{1534}, c_{1535}) = (a, b, c) \;\longmapsto\; (a \oplus c,\ b \oplus c,\ c).
```

3. *If row $512$ belongs to a degree-$`2`$ vertex ($c = 0$), its two neighbor labels $(a, b)$ must be identical on both graphs. If row $512$ belongs to a cubic vertex ($1 \le a \lt  b \lt  c \lt  512$), the translated row $(a \oplus c, b \oplus c, c)$ remains strictly sorted with positive entries ($1 \le a \oplus c \lt  b \oplus c \lt  c$) **if and only if** bit $\mathrm{msb}(a \oplus b)$ of $c$ is $0$ and bit $\mathrm{msb}(b)$ of $c$ is $1$.*

**Proof.**
1. Every $i \ge 1536 = 1024 + 512$ has both bit $10$ and bit $9$ equal to $1$, so $`(e \mathbin{\&} i) = i \implies e \ge 1536`$.
2. Write $1532 = 1024 + 508$, where $508 = 4 + 8 + 16 + 32 + 64 + 128 + 256$. Each $`i \in \{1533, 1534, 1535\}`$ equals $1532 + r$ with $`r \in \{1, 2, 3\}`$. Any $e > 1535$ satisfying $`(e \mathbin{\&} i) = i`$ must keep bit $10$ and all seven bits of $508$ set while also setting bit $9$ ($512$), forcing $e \ge 1024 + 512 + 508 = 2044 > 1799$. Inside $`\{1532, 1533, 1534, 1535\}`$, bit-containment of $`r \in \{1, 2, 3\}`$ yields $S(c)_{1533} = c_{1533} \oplus c_{1535}$, $S(c)_{1534} = c_{1534} \oplus c_{1535}$, and $S(c)_{1535} = c_{1535}$.
3. When $c = 0$, $(a \oplus 0, b \oplus 0, 0) = (a, b, 0)$. When $1 \le a \lt  b \lt  c$, let $r = \mathrm{msb}(a \oplus b)$; above bit $r$, $a$ and $b$ agree (hence $a \oplus c$ and $b \oplus c$ agree), while at bit $r$ we have $a_r = 0, b_r = 1$. Thus $a \oplus c \lt  b \oplus c \iff (a \oplus c)_r \lt  (b \oplus c)_r \iff c_r = 0$. Similarly, let $k = \mathrm{msb}(b)$; above bit $k$, $b$ vanishes so $b \oplus c$ agrees with $c$, while at bit $k$ we have $b_k = 1$, so $b \oplus c \lt  c \iff (b \oplus c)_k \lt  c_k \iff c_k = 1$. Since $a \lt  c$, $a \oplus c \ge 1$ holds automatically. $\square$

*(Proposition 1 explains why `full_label_tail.py` succeeded at $64$ terminal rows—where Band-$`0`$/$`1`$ neighbor labels of disjoint Band-$`2`$ owners could still be chosen freely—yet timed out attempting all $89$ Band-$`2`$ rows, where closed-subsystem saturation collides with Band-$`0`$/$`1`$ supply and reciprocity constraints.)*

---

## 2. Information-theoretic counting obstruction: why 3-CNFs collide and sparse graphs do not

Why did $F_1(X) = F_0(X + 1)$ admit a clean polynomial-time construction for 3-CNF streams in §4.9 while resisting twice-subdivided cubic graphs? A sharp entropy count reveals an asymptotic $\frac{3}{4} N \log_2 N$-bit deficit caused by **undirected graph reciprocity** ($v \in N(u) \iff u \in N(v)$) and **degree-$`2`$ zero slots**.

### Theorem 1 (Asymptotic entropy deficit for twice-subdivided cubic graph encodings)

*Let $\mathcal{P}_N \subset (\mathbb{F}_{2^r})^{3N}$ denote the set of all sorted-neighbor coefficient vectors $P_G$ arising from twice-subdivided simple cubic graphs $G$ on $N = 4n$ vertices labeled by $`\{1, \dots, N\}`$. Then:*

```math
\log_2 |\mathcal{P}_N| = \frac{9}{8} N \log_2 N - c_1 N + O(\log N),
\qquad
c_1 = \frac{\frac{9}{8} + \frac{1}{4}\ln 6 - \frac{3}{8}\ln\frac{3}{4} - \frac{1}{2}\ln 2}{\ln 2} + \frac{2}{\ln 2 \cdot 4} \approx 2.643,
```

*(or $\le \frac{9}{8} N \log_2 N - 1.9249 N + O(\log N)$ even including multigraph cores).*

*Consequently, the space of ordered pairs $(P_+, P_-) \in \mathcal{P}_N \times \mathcal{P}_N$ has binary logarithm*

```math
\log_2 |\mathcal{P}_N \times \mathcal{P}_N| = \frac{9}{4} N \log_2 N - O(N) = 2.25\, N \log_2 N - O(N),
```

*whereas an invertible linear transformation $P_- = \mathcal{L}(P_+)$ (such as $X \mapsto X + c$ for $c \ne 0$) across the $3N$ slots of width $\lceil \log_2(N+1) \rceil$ imposes $3N \log_2 N - O(N)$ bit equations—an information-theoretic **overconstraint of $\frac{3}{4} N \log_2 N$ bits**.*

**Proof.** By Bender–Canfield / Wormald, the number of labeled simple $3$-regular graphs on $n$ vertices is $(1 + o(1)) e^{-2} \frac{(3n)!}{(3n/2)! 2^{3n/2} 6^n}$. Subdividing each of the $3n/2$ undirected core edges $`\{u, v\}`$ twice introduces $3n$ degree-$`2`$ vertices; assigning distinct labels in $`\{1, \dots, 4n\}`$ to all $4n$ vertices gives $(4n)!$ labelings, each isomorphism class of labeled core being counted $n!$ times (note that exchanging the two interior labels on a core edge $`\{u, v\}`$ produces a *different* labeled graph because one touches $u$ and the other touches $v$). Since $P_G$ uniquely reconstructs the labeled graph $G$, $|\mathcal{P}_N|$ equals the number of labeled twice-subdivided simple cubic graphs on $N = 4n$ vertices:

```math
|\mathcal{P}_N| = (1 + o(1)) e^{-2} \frac{(3n)!}{(3n/2)!\, 2^{3n/2}\, 6^n} \cdot \frac{(4n)!}{n!}.
```

Applying Stirling's formula $\ln(k!) = k \ln k - k + O(\ln k)$ with $n = N/4$ gives:
- $\log_2 \frac{(3n)!}{(3n/2)! 2^{3n/2} 6^n} = \frac{3}{8} N \log_2 N + \frac{\frac{3}{8}\ln(3/4) - \frac{3}{8} - \frac{1}{4}\ln 6}{\ln 2} N + O(\log N)$,
- $\log_2 \frac{N!}{(N/4)!} = \frac{3}{4} N \log_2 N + \frac{\frac{1}{2}\ln 2 - \frac{3}{4}}{\ln 2} N + O(\log N)$.

Adding the two (plus $\log_2(e^{-2}) \cdot n = -\frac{1}{2\ln 2} N$) yields $\frac{9}{8} N \log_2 N - c_1 N + O(\log N)$. Doubling gives $\frac{9}{4} N \log_2 N - 2c_1 N + O(\log N)$ for $|\mathcal{P}_N|^2$.

By contrast, in §4.9 a $2M$-clause ternary formula stream over $M$ variables has $6M$ independent literal slots (no reciprocity constraint $v \in \text{clause}(j) \iff j \in \text{clause}(v)$ and no forced zero third-slots), giving $6M \log_2 M$ bits of formula freedom matching the $6M \log_2 M$ polynomial bits bijectively. On the frozen $600$-vertex pair $(H_+, H_-)$, the three-band permutation group $(S_{255} \times S_{256} \times S_{89})^2$ has $\log_2 |(S_{255} \times S_{256} \times S_{89})^2| = \mathbf{7{,}625.00}$ bits total ($4{,}273.65$ bits within a fixed upper-bit row-type layout), against $1{,}350 \times 10 = \mathbf{13{,}500}$ nonzero-slot bit constraints ($18{,}000$ across all $1{,}800$ positions). $\square$

---

## 3. Why Polynomial–Hadamard lacks cross-wire symmetry, and what remains at $K(N)$

Comparing the two graph writers pinpoints the exact structural divide at the single square-root budget $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$:

| Structural feature | Tagged Edge-Incidence $T_G((b,e),(c,f))$ | Polynomial–Hadamard $T_G(x, z) = \langle z, P_G(x) \rangle$ |
|---|---|---|
| **Cross-factor wire symmetry** | **Yes:** $e_0 \leftrightarrow f_0$ preserves $D = [e=f]$ and transposes $(2p, 2q+1) \leftrightarrow (2p+1, 2q)$, changing $\tau(G)$ with $\Delta C_{B_2} = 0$. | **No:** `signed-isolation.md` (§2) proves any signed equivalence separates $x$ from $z$ and forces $P_2(x) = B(P_1(Ax+c))$ with $A(x) = s x^{2^j}$. |
| **All-budgets cutoff $s(G, k)$** | $\iff \mathrm{P} = \mathrm{NP}$ (`connected-cubic.md`) | $\iff \mathrm{P} = \mathrm{NP}$ (Part 1, §5) |
| **Single-budget cutoff $s(G)$ at $K(N)$** | **$`\iff \mathrm{P} = \mathrm{NP}`$** (`single-budget-cubic-cutoff.md`, Theorem 1) | **Open** for full-information $\mathrm{P}$-cutoffs (row-sum & comparator-degree lower bounds proved in `global-row-cutoffs.md`). |
| **Minimum circuit drift on paired SAT switch** | $\Delta C_{B_2} = \mathbf{0}$ | $0 \le |C_{B_2}(T_+) - C_{B_2}(T_-)| \le D_N = O((\log N)^{1+o(1)})$ (Part 1, §4.5, $T_2 = T_1 \oplus \Delta_N$). |

### Sharp reduction of the open Polynomial–Hadamard single-budget question

On the paired SAT-switch graphs $(G_+, G_-)$ of Part 1 (§4.5, `Two SAT instances whose tables differ by a fixed function`), $T_- = T_+ \oplus \Delta_N$ where $\Delta_N(x, z) = \langle z, R(x) \rangle$ comes from just four switched subdivision coefficients (`R_1(X) = X^9 + X^{12} + X^{15} + X^{18}`). Because `signed-isolation.md` and Theorem 1 block $\Delta C_{B_2} = 0$ via signed-input symmetries, settling full-information single-budget cutoffs for Polynomial–Hadamard reduces to two mutually complementary targets:

1. **Width-1 gate-difference control (positive $\mathrm{P} = \mathrm{NP}$ direction):**
   To select the satisfiable child in $(\phi_+, \phi_-)$ using $s(G_+)$ and $s(G_-)$ at $K(N)$, equality $C_+ = C_-$ is *not* required. Let $v = s(G_+) - s(G_-)$.
   - When $(\phi_+, \phi_-) = (\text{SAT}, \text{UNSAT})$, correctness forces $C_+ \le s(G_+)$ and $s(G_-) \le C_- - 1$, hence $C_+ - C_- \le v - 1$.
   - When $(\phi_+, \phi_-) = (\text{UNSAT}, \text{SAT})$, correctness forces $s(G_+) \le C_+ - 1$ and $C_- \le s(G_-)$, hence $C_+ - C_- \ge v + 1$.
   These two conditions are mutually exclusive **whenever $C_+ - C_-$ is known to lie in any computable integer interval $[L_N, L_N + 1]$ of width one**! In particular, modifying the graph encoding by gating the switch difference through one shared auxiliary input bit $h$ (`T(x, z, h) = ⟨z, P_base(x)⟩ ⊕ (h ∧ ⟨z, R(x)⟩)` on one side vs. `h = 0` on the other, as in §4.1's `C(H ∧ ¬h) = C(H) + 1` gate lemma) immediately gives $`C_+ - C_- \in \{0, 1\}`$ or $`\{-1, 0\}`$. For the *unmodified* Polynomial–Hadamard writer, proving concentration or localized gate absorption of $\oplus \Delta_N$ on minimum circuits for generic padded SAT instances would supply the width-$`1`$ interval.
2. **Multi-step drift barrier:** Conversely, if $|C(T_{G^{(h)}}) - C(T_{G^{(0)}})|$ fluctuates unpredictably across $[-\Theta(\log N), +\Theta(\log N)]$ as calibration cells vary at fixed $K(N)$, an adversary with $\mathrm{P} \ne \mathrm{NP}$ could potentially align $s(G)$ only when $\tau(G)$ is efficiently recoverable—unless bounded-drift multi-candidate pruning can amortize $O(\log N)$ gate drift over $\omega(\log N)$ orthogonal switches.

---

## 4. Where this leads: three necessary structural laws for Levin's question

Combining Part 2 (`records-conditional-reduction`), §4.9, `CoverDescent.lean`, `single-budget-cubic-cutoff.md`, and the obstructions above yields a sharp structural classification of **every** candidate deterministic polynomial-time reduction $\Phi \mapsto (T_\Phi, s(\Phi))$ from 3-SAT to Explicit Total $B_2$-MCSP (assuming $\mathrm{P} \ne \mathrm{NP}$, or $\mathrm{NP} \not\subseteq \mathrm{P}/\mathrm{poly}$):

1. **Law I — Anti-Collision Across Mixed Pairs (No Orbit Sharing):**
   There can exist **no** polynomial-time constructible pairing $(\Phi_0, \Phi_1) \mapsto (\Psi_0, \Psi_1)$ preserving independent SAT answers ($\Psi_i \in \mathrm{SAT} \iff \Phi_i \in \mathrm{SAT}$) for which $T_{\Psi_1} = T_{\Psi_0} \circ \pi \oplus \varepsilon$ under any primary-wire signed permutation $\pi \in B_{n_{\text{in}}}$ (nor any transformation with $C_{B_2}(T_{\Psi_0}) - C_{B_2}(T_{\Psi_1}) \in [L, L+1]$ for computable $L$).
   * *What it kills:* Canonical 3-CNF polynomial streams (§4.9), two-biclique swap tables (§4.1), and the tagged edge-incidence graph table even at a single fixed square-root budget (`single-budget-cubic-cutoff.md`, Theorem 1).
2. **Law II — Super-Linear Batch Entanglement (Anti-Wrapper Decomposability):**
   Whenever the reduction factors through an optimization problem $(G, k) \mapsto (W(G), s(G, k))$ with $\le B^*$ table classes per instance, $L \times L$ opposing-weight instance grids $\mathcal{G}_+, \mathcal{G}_-$ **must** satisfy $|C_{B_2}(W(\mathcal{G}_+)) - C_{B_2}(W(\mathcal{G}_-))| = \Omega(L / (B^*)^2)$—they cannot share a common core subfunction $F$ with sublinear routing/comparison wrapper cost $o(L)$.
   * *What it kills:* Every local, homomorphic, walk/incidence, or block-addressable graph/hypergraph encoding across budgets, even under Babai–Luks canonization, $|V|^{1-\varepsilon}$ approximation slack, and $\mathrm{P}/\mathrm{poly}$ advice (`single-budget-cubic-cutoff.md`, Theorem 2).
3. **Law III — One-Way Witness Hiding Under Unrestricted Gate Sharing:**
   When a writer escapes Laws I and II by fixing a **uniform threshold** $s(\Phi) = s_0(|\Phi|)$ (so Law I simply demands the true MCSP separation $C_{B_2}(T_{\Phi_{\text{SAT}}}) \le s_0 \lt  C_{B_2}(T_{\Phi_{\text{UNSAT}}})$!), two simultaneous constraints remain (`Part 2` & `CoverDescent.lean`):
   * **YES-side anti-extraction:** The small circuit witness $C$ on satisfiable $\Phi$ cannot expose its satisfying assignment to a polynomial-time forward-evaluator/alternation/XOR-decoder algorithm (which otherwise solves SAT directly without MCSP); this is why Part 2 encrypts/masks records under a one-bit-stretch generator (H3) and NIWI proof (H4).
   * **NO-side anti-sharing:** On unsatisfiable $\Phi$, every unrestricted $B_2$ DAG—with arbitrary fan-out and cross-slice gate reuse—must still exceed $s_0(|\Phi|)$; as your §7 oracle separation in `Additive-generation-and-the-MCSP-open-questions.md` proves, forcing one non-image slice past $s_0$ requires an explicit bounded-time nondeterministic hitting/incompressibility property (H2) beyond H1+H3+H4 alone.

---

## 5. Reproducing the checks

```sh
python -B research/replays/polynomial-hadamard-frontier/check_ph_obstructions.py
```
