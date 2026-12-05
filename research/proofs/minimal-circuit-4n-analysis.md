# Minimum-Circuit, $\mathrm{AGL}(n, 2)$-Orbit, and Bridge-Restriction Analysis of Zero-Surplus Cycles in the $4n - 10d$ Affine Gate-Elimination Proof

**Companion replay:** `python -B research/replays/minimal-circuit-4n/probe_4n_minimal_cycles.py` (standard Python 3.10+, zero external dependencies; deterministic runtime $\approx 19\text{ s}$).

---

## 1. Context and Open Problem Addressed

In [Part 7 (`07-affine-record.md` §7.1)](../../docs/monograph/parts/07-affine-record.md#record-affine-record-attempt) and [Part 11 (`11-open-problems.md`, Row 6: *Improving the affine coefficient*)](../../docs/monograph/parts/11-open-problems.md), the monograph analyzes Mishra and Santhanam's Revision 1 potential
```math
W = s + 4q + 6I, \qquad a = m - q, \qquad \sigma_t = (W_t - W_{t+1}) - 10(a_t - a_{t+1}) \ge 0,
```
which telescopes on any circuit of size $g$ computing a dimension-$`d`$ affine disperser to
```math
g = 4n - 10d + 6(n - u_0) + 10(d - a_{\mathrm{end}}) + W_{\mathrm{end}} + \sum_t \sigma_t.
```
For any positive rational reweighting $(w, u, p, c)$, adding the binding pair-creation (`Case 4`: $c \le 2w + 2u - p$) and two-child pair-release (`Case 1b`: $u \le 2w + p$) inequalities yields $c - u \le 4w$, capping the leading gate coefficient at $4$ (`check_measure_rows.py` further shows `Case 1a` has margin $+4$, `Case 2` has margin $+5$, and `Case 5 (1-pair)` has margin $+2$, leaving only `Case 4`, `Case 1b/3`, and `Case 5 (2-pair)` at margin $0$).

Part 7 §7.1 constructs two explicit families of **redundant** circuits with arbitrarily long runs of consecutive $\sigma_t = 0$ `Case 4 -> Case 1b` cycles under **prescribed adversarial choices**:
1. A $(6k + 1)$-gate circuit on $n = 2k + 2$ inputs computing $Q(t, u, x, y) = tu \oplus \bigoplus_{i=0}^{k-1} x_i y_i$ (whose true minimum $B_2$ circuit size is $2k + 1 = n - 1$), and
2. A polynomial-size $O(W \log W + k)$-gate wire-masked compiler computing a dimension-$`O(\log n)`$ affine disperser $F = h(L) \oplus tu \oplus \bigoplus_{i=0}^{k-1} x_i y_i$.

This note investigates what happens when circuit minimality and algorithmic reduction choices are enforced—first in a **fixed coordinate basis** (Hypotheses H1–H4), and then under **$`\mathrm{AGL}(I_t, 2)`$-orbit minimality and non-bottom bridge/hyperplane restrictions** (the Constructive 4-Way Pincer):
- **(H1) Fixed-basis global circuit minimality** ($|C| = C_{B_2}(f)$) vs. **($\mathrm{H1}^*$) $\mathrm{AGL}(I_t, 2)$-orbit minimality** ($|C| = \min_{M \in \mathrm{AGL}(I_t, 2)} C_{B_2}(f \circ M)$);
- **(H2) Stronger promise-sound simplification rules** (deduplicating equal/complementary non-parent gates or local multi-gate subcircuit synthesis);
- **(H3) Algorithmic case-priority & pair resolution** (`Case 2` preemption, symmetric `Case 1b` partner choice, and the third affine pair resolution $y = x \oplus (1 \oplus a \oplus b)$);
- **(H4) Algorithmic bottom-gate selection in `Case 4`** (preferring equation-fed bottom non-affine gates);
- **(H5) Non-bottom single-hyperplane restrictions** (`fix_param` and `fix_eq` at internal canalizing bridge/dominator gates).

---

## 2. Theorem 1: Local Block Collapse in §7.1 and Complete 3-Variable Cone Census

### Proposition 1.1 (Local 4-to-3 Gate Collapse of §7.1's Unmasked Block)
In Part 7 §7.1's unmasked tight-cycle circuit (`check_tight_circuit.py` with `bundles=()`), each 4-gate block computes
```math
A_i = x_i \oplus y_i, \qquad B_i = x_i \oplus y_{i+1}, \qquad G_i = x_i \land y_i, \qquad H_i = G_i \oplus B_i,
```
and exports **only the two wires $(A_i, H_i)$** into the outer accumulator (`fan-out(B_i) = 1`, `fan-out(G_i) = 1`). Every individual block is **locally non-minimal**: $(A_i, H_i)$ has exact multi-output $B_2$ complexity **$`3`$ gates**, not $4$.

**Proof.** Over $\mathbb{F}_2$,
```math
H_i = x_i y_i \oplus (x_i \oplus y_{i+1}) = x_i(1 \oplus y_i) \oplus y_{i+1} = (x_i \land \neg y_i) \oplus y_{i+1}.
```
Computing $A_i = x_i \oplus y_i$, $G'_i = x_i \land \neg y_i$, and $H_i = G'_i \oplus y_{i+1}$ produces $(A_i, H_i)$ in $3$ gates, eliminating $B_i$. Conversely, $(A_i, H_i)$ requires $> 2$ gates because $H_i$ depends essentially on $3$ variables (needing $\ge 2$ gates) and cannot use $A_i = x_i \oplus y_i$ as its sole first gate since $\mathrm{op}(x_i \oplus y_i, y_{i+1})$ is symmetric under $(x_i, y_i) \mapsto (\neg x_i, \neg y_i)$ whereas $H_i(1, 0, 0) = 1 \ne 0 = H_i(0, 1, 0)$. $\blacksquare$

### Theorem 1.2 (Complete Classification of 3-Gate Cones and 3-Output Blocks)
Let $G = x \land y$ and $B = \mathrm{op}_B(x, w)$ feed $H = \mathrm{op}_H(G, B)$ with $\mathrm{fan\text{-}out}(G) = \mathrm{fan\text{-}out}(B) = 1$, where $`\mathrm{op}_B \in \{\oplus, \leftrightarrow\}`$ and $`\mathrm{op}_H(0, b) \in \{b, \neg b\}`$.
1. **XOR-type $H$ always collapses:** For all $4$ choices $`(\mathrm{op}_B, \mathrm{op}_H) \in \{\oplus, \leftrightarrow\}^2`$, $H(x, y, w)$ collapses from $3$ gates $(B, G, H)$ to **$`2`$ gates** via $(x \land \neg y) \oplus^{\pm} w$.
2. **OR-type $H$ is genuinely 3-gate minimal:** For all $8$ choices with $`\mathrm{op}_B \in \{\oplus, \leftrightarrow\}`$ and OR/AND-type $\mathrm{op}_H$ (e.g., $H = (x \land y) \lor (x \oplus w)$), $C_{B_2}(H) = 3$, and $(x \oplus y, H)$ requires **$`4`$ gates** even with $\mathrm{fan\text{-}out}(B) = 1$.
3. **Exporting $B$ restores 4-gate minimality for XOR blocks:** When all three wires $(A, B, H)$ are exported ($\mathrm{fan\text{-}out}(B) \ge 2$, as in `check_masked_tight.py`), $(A, B, H)$ requires **$`4`$ gates** across all $8$ combinations $`(\mathrm{op}_A, \mathrm{op}_B, \mathrm{op}_H) \in \{\oplus, \lor\}^3`$.

---

## 3. Theorem 2: Fixed-Basis Residual Optimality vs. $\mathrm{AGL}(I_t, 2)$-Orbit Minimality

### Lemma 2.1 (Necessary Conditions for a Zero-Surplus `Case 4 -> Case 1b` Cycle)
From a D1–D4 normalized promise-free state ($q = 0$), a `Case 4` step followed by `Case 1b` achieves $\sigma_{\text{Case 4}} = \sigma_{\text{Case 1b}} = 0$ iff:
1. The chosen bottom non-affine gate $G$ reads two **used unpaired bare parameters** $x, y$ ($\Delta I = -2$, zero equation reparameterization);
2. Under the pair promise $(x \oplus \bar{a})(y \oplus \bar{b}) = 0$, $G$ has **unique child $H$** ($\mathrm{fan\text{-}out}(G) = 1$), $H$ becomes unary ($\Delta s = -2$), and no further D1–D4 cascade occurs ($\Delta W = -10, \Delta a = -1$);
3. Fixing $x = a$ in `Case 1b` ($\Delta a = 0$) deletes exactly $2$ surviving 3-term equations ($\Delta s = -2$) while $y$ retains $\ge 1$ surviving child ($\Delta I = +1$, $\Delta W = 0$).

### Theorem 2.2 (Fixed-Basis Residual Optimality & Rewrite Invariance — Refuting H2 in Fixed Coordinates)
If $|C| = C_{B_2}(f)$ executes $r \ge 1$ consecutive zero-surplus `Case 4 -> Case 1b` cycles fixing $x_{i_1} = a_1, \dots, x_{i_r} = a_r$, then $C_{B_2}(f) - C_{B_2}(f|_{x_{i_1}=a_1, \dots, x_{i_r}=a_r}) \ge 4r$. Whenever equality $= 4$ holds for a single cycle $x_i = a_i$, **no** promise-sound circuit-simplification or subcircuit-rewrite system $\mathcal{R}$ can save even $1$ extra gate across the cycle, because $`\{z : z_i = a_i\} \subset \{z : (z_i \oplus \bar{a}_i)(z_j \oplus \bar{b}_j) = 0\}`$ implies any circuit of size $\le |C| - 5$ valid on the pair promise would restrict on $z_i = a_i$ to an unrestricted-$`B_2`$ circuit of size $\le C_{B_2}(f|_{x_i=a_i}) - 1$. $\blacksquare$

### Theorem 2.3 ($\mathrm{AGL}(I_t, 2)$-Orbit Minimality & The D4 Blind Spot — Upgrading H1 to $\mathrm{H1}^*$)
For any dimension-$`d`$ affine disperser $`f : \mathbb{F}_2^n \to \{0, 1\}`$ and any invertible affine transformation $M \in \mathrm{AGL}(n, 2)$, $f \circ M$ is also a dimension-$`d`$ affine disperser, and $C_{B_2}(f) \ge \min_{M \in \mathrm{AGL}(n, 2)} C_{B_2}(f \circ M)$. More generally, at any $q = 0$ inductive state on $m$ surviving parameters of which $I_t \le m$ are used (`deg >= 1`), replacing the circuit on the $I_t$ used parameters by an $\mathrm{AGL}(I_t, 2)$-orbit-minimal circuit (leaving the $m - I_t$ unused parameters untouched via $\mathrm{AGL}(I_t, 2) \times \mathrm{Id}_{m - I_t}$) preserves $a_t = m$, satisfies $\Delta I_t \le 0$ and $\Delta s \le 0$, and strictly decreases $W$ ($\sigma \ge +1$) whenever the state is not $\mathrm{AGL}(I_t, 2)$-minimal.

Crucially, Mishra–Santhanam's **D4** rule only applies $\mathrm{GL}(I_t, 2)$ basis changes when a parameter has **$`\deg = 1`$** in a single equation. Whenever a block exports affine equations $A = x_0 \oplus x_1,\ B = x_0 \oplus x_2$ alongside nonlinear gates on $(x_0, x_1, x_2)$, every variable has $\deg \ge 2$ (leaving D4 blind), yet a global basis change in $\mathrm{GL}(I_t, 2)$ can promote $A$ and $B$ to primary coordinates at **$`0`$ gate cost** simultaneously:
1. **Complete $n = 4$ Collapse:** Across all $65{,}536$ four-input Boolean functions, $\max_{f} \min_{M \in \mathrm{AGL}(4, 2)} C_{B_2}(f \circ M) = \mathbf{4}$ (`{0: 32, 1: 280, 2: 2760, 3: 20128, 4: 42336}`). In particular, our $7$-gate fixed-basis witness `0x1897` collapses **$`7 \to 3`$ gates** (`~((x1 | x2) & ~(x0 & x3))`) under $M_4 = (3, 5, 14, 9) \in \mathrm{GL}(4, 2)$.
2. **Universal Escape-A2 Cone Collapse ($5 \to 3$ gates):** For any gate $v_1 = (\neg(x_0 \land x_1) \land x_2) \oplus x_4$ exported alongside $A = x_0 \oplus x_1,\ B = x_0 \oplus x_2,\ x_1$ ($5$ gates in standard coordinates), changing basis to $(w_0, w_1, w_2, w_3) = (A,\ B,\ x_1,\ x_4 \oplus x_1 \oplus x_2) \in \mathrm{GL}(4, 2)$ saves **$`2`$ full gates** via the exact algebraic identity:
   
```math
(\neg(x_0 \land x_1) \land x_2) \oplus x_4 \;=\; \bigl(w_2 \land (w_0 \lor w_1)\bigr) \oplus w_3.
```
3. **Complete $n = 5$ $\mathrm{AGL}(5, 2) \times \mathbb{Z}_2$ Orbit Census ($2^{32} = 4{,}294{,}967{,}296$ Functions):** Across all $206$ equivalence classes of $5$-input Boolean functions under $\mathrm{AGL}(5, 2) \times \mathbb{Z}_2$ (`five_bit_langevin_certificates.csv`), $197$ orbits have exact $\min_{M \in \mathrm{AGL}(5,2)} C_{B_2}(f \circ M) \le 7$ (`{0: 2, 1: 1, 2: 3, 3: 8, 4: 29, 5: 64, 6: 63, 7: 27}`), $7$ have exact $= 8$, and the final $2$ (`classes 116, 118`) lie in $`\{8, 9\}`$, collapsing $\max C_{B_2}$ from $11\text{--}12$ down to $\le 9$ everywhere. Moreover, across **all $205$ non-trivial orbits**, **$`192 / 192`$ orbits with $g \ge 3$ achieve strict surplus $\sigma \ge +4$** under full Mishra–Santhanam `Case 2 -> 1a` + the Constructive 4-Way Pincer (`Part 8` of `probe_4n_minimal_cycles.py`; sole $\sigma = 0$ case: $2$-gate $3$-variable $x_0 x_4 \oplus x_1$).

---

## 4. Theorem 3 ($n = 4$ Fixed-Basis Dichotomy) & Theorem 4 (Connected-Cone Leaf-Slot Lemma)

### Theorem 3.1 ($n = 4$ Census & Fixed-Basis Dichotomy)
Exact $S_4 \times \mathbb{Z}_2$ synthesis reproduces Knuth's TAOCP Vol. 4A (§7.1.2, Table 1) census `{0: 10, 1: 60, 2: 456, 3: 2474, 4: 10624, 5: 24184, 6: 25008, 7: 2720}`. In fixed coordinates, $1{,}344$ optimal $6$- and $7$-gate circuits (`768` with `drop = 4`, e.g. `0x1897`: $A = x_0 \oplus x_1,\ B = x_0 \oplus x_2,\ G = x_0 \land x_1,\ H = \neg G \land x_2,\ d_1 = \neg A \land B,\ d_2 = \neg(x_3 \lor H),\ d_3 = d_1 \oplus d_2$) execute a tight $\sigma = 0 + 0$ cycle under adversarial choice $(G, x_0 = 0)$, refuting fixed-basis H1 & H2 alone; yet **`0 / 1,344`** survive H3 (`Case 2` preempts $`100\%`$ since $\deg_{\text{after c4}}(y) = 1$) or H4 (`0 / 1,344` have unique bottom $G$).

### Lemma 4.1 (Connected-Cone Leaf-Slot Bound)
In any D1–D4 normalized single-output circuit where $G = x^\pm \land y^\pm$ is the **unique** bottom non-affine gate and $\mathrm{fan\text{-}out}(G) = 1$ into $H = \mathrm{op}_H(G, u)$, let $`K = \{d_1, \dots, d_k\}`$ ($k \ge 1$) be the remaining core gates above $H$ and $r_H = \mathrm{outdeg}_K(H) \ge 1$. Because every $d_i \in K$ has $\ge 1$ parent in $`\{H, d_1, \dots, d_{i-1}\}`$ and every non-output node has $\mathrm{outdeg}_K \ge 1$ by D2:
```math
\#\mathrm{ext}(d_1, \dots, d_k) \;=\; 2k - \mathrm{outdeg}_K(H) - \sum_{i=1}^{k-1} \mathrm{outdeg}_K(d_i) \;\le\; k + 1 - r_H,
```
with equality $`\#\mathrm{ext}(K) = k`$ **if and only if** $r_H = 1$ and $\mathrm{outdeg}_K(d_1) = \dots = \mathrm{outdeg}_K(d_{k-1}) = 1$ (an unbranched caterpillar spine $G \to H \to d_1 \to \dots \to d_k$). $\blacksquare$

---

## 5. Theorem 5: Fixed-Basis $n = 5, 6$ Witnesses vs. Their $\mathrm{GL}(n, 2)$ & Bridge Collapses

### Theorem 5.1 (Fixed-Basis Phase Transition Across $n = 4 \to 5 \to 6$)
If gate elimination is restricted to **fixed coordinates** AND **bottom-gate `Case 4` steps**:
1. **$`n = 5`$ Refutes H3 Alone (`0x43dae6fe`, $C_{B_2} = 9 \to 5$):**
   
```math
A = x_0 \oplus x_1,\ B = x_0 \oplus x_2,\ G = x_0 \land x_1,\ H = \neg G \land x_2,\ d_1 = \neg(A \lor x_3),\ d_2 = \neg(B \lor x_4),\ d_3 = H \oplus x_1,\ d_4 = \neg(d_1 \lor d_2),\ d_5 = d_3 \oplus d_4
```
   has $C_{B_2}(f) = 9$, $C_{B_2}(f|_{x_0=0}) = C_{B_2}(f|_{x_1=0}) = 5$, and $\deg_{\text{after c4}}(x_0) = \deg_{\text{after c4}}(x_1) = 2$ with $\sigma = 0$ on both $x_0 = 0$ and $x_1 = 0$. *(However, adding either H4 on $d_1, d_2$, OR the `Case 2` diagonal resolution $x_1 = 1 \oplus x_0$ which sets $A \equiv 1 \implies d_1 \equiv 0$, OR $\mathrm{GL}(5, 2)$ basis $(A, B, x_0, x_3, x_4)$ where $|C|$ drops $9 \to 7$, strictly breaks $\sigma = 0$!)*
2. **$`n = 5`$ Unique-Bottom $9$-Gate Caterpillars All Collapse (`0 / 2,448`):** Across all $6{,}750{,}000$ $9$-gate unique-bottom caterpillars ($2{,}448$ valid tables / $1{,}211$ $S_5$ orbits), $0$ have $C_{B_2} = 9$ (`832` size $6$, `1,424` size $7$, `192` size $8$).
3. **$`n = 6`$ Fixed-Basis Counterexample to Bottom-Only H1+H2+H3+H4 (`f_B = 0x66666666800f3c3c`):**
   
```math
A = x_0 \oplus x_1,\ B = x_0 \oplus x_2,\ G = x_0 \land x_1,\ H = \neg G \land x_2,\ d_1 = \neg H \land x_3,\ d_2 = d_1 \oplus x_1,\ d_3 = \neg d_2 \land x_4,\ d_4 = d_3 \oplus B,\ d_5 = d_4 \land \neg x_5,\ d_6 = d_5 \oplus A
```
   has exact fixed-basis complexity $C_{B_2}(f_B) = 10$ (certified by $C_{B_2}(f_B|_{x_3=1}) = C_{B_2}(\mathtt{0x6666803c}) = 9$), $C_{B_2}(f_B|_{x_0=0}) = C_{B_2}(f_B|_{x_1=0}) = 6$, unique bottom non-affine gate $G$, and $\sigma = 0$ on both $x_0 = 0$ and $x_1 = 0$ (and even on diagonal $x_1 = 1 \oplus x_0$!).

### Theorem 5.2 (Why `f_B` Collapses Under Both $\mathrm{GL}(6, 2)$-Minimality and Single-Step Bridge Restrictions)
`f_B` survives in Theorem 5.1(3) **only** because of two artificial restrictions on the proof method:
1. **`f_B` Is NOT $\mathrm{GL}(6, 2)$-Minimal ($10 \to 9$ Gates Up Front):** Under the invertible upper-triangular transformation $M_6 \in \mathrm{GL}(6, 2)$ defined by
   
```math
(w_0, w_1, w_2, w_3, w_4, w_5) = (x_0 \oplus x_1,\; x_0 \oplus x_2,\; x_2,\; x_2 \oplus x_3,\; x_4,\; x_5),
```
   observing that $H = \neg(x_0 \land x_1) \land x_2 = w_2 \land \neg(\neg w_0 \land \neg w_1)$ and shearing $w_3 = x_2 \oplus x_3$ computes $f_B$ in **$`9`$ gates**:
   
```math
g_1 = \neg w_0 \land \neg w_1,\quad g_2 = w_0 \oplus w_1,\quad g_3 = w_2 \land \neg g_1,\quad g_4 = \neg w_3 \land \neg g_3,\quad g_5 = \neg(g_2 \oplus g_4),
```
   
```math
g_6 = \neg g_5 \land w_4,\quad g_7 = g_6 \oplus w_1,\quad g_8 = g_7 \land \neg w_5,\quad g_9 = g_8 \oplus w_0 = f_B.
```
   (Likewise, its $5$-variable slice $f_B|_{x_3=1} = \mathtt{0x6666803c}$ collapses from $9 \to 7$ gates in basis $(A, B, x_1, x_4, x_5)$.)
2. **Single-Step Non-Bottom Bridge Restrictions Kill `f_B` Constructively (`\sigma = +2, +16, +26`):** Even in fixed coordinates on the $10$-gate circuit $C_B$, restricting a canalizing parameter at any internal caterpillar bridge gate severs $G$'s path to the output and triggers a backward D2 + D4 avalanche in **one single step** ($\Delta a = -1, q = 0$):
   - $x_3 = 0$ at $d_1 = \neg H \land x_3$: D1 deletes $d_1, d_2$; backward D2 deletes $H, G$; D4 reparameterizes $b := x_0 \oplus x_2$ and $a := x_0 \oplus x_1$, leaving $4$ gates on $5$ parameters ($\Delta s = -6, \Delta I = -1, \Delta W = -12 \implies \mathbf{\sigma = +2}$);
   - $x_4 = 0$ at $d_3 = \neg d_2 \land x_4$: leaves $2$ gates on $3$ parameters ($\Delta s = -8, \Delta I = -3, \Delta W = -26 \implies \mathbf{\sigma = +16}$);
   - $x_5 = 1$ at $d_5 = d_4 \land \neg x_5$: collapses to terminal output $A$ ($\Delta W = -46$ across $\Delta a = -2 \implies \mathbf{\sigma = +26}$).

---

## 6. Theorem 6: Universal Bridge Restriction Lemma, Canalizing-$`H`$ Pincer Law & The $(4 + \varepsilon)n$ Frontier

### Theorem 6.1 (Universal $t \ge 2$ Bridge Restriction Lemma)
At any D1–D4 normalized $q = 0$ state (allowing arbitrary multi-variable RREF affine equations $z_j = \bigoplus_{i \in S_j} x_i \oplus c_j$), suppose $G$ is the unique bottom non-affine gate with $\mathrm{fan\text{-}out}(G) = 1$ into $H = v_0$, and $v_0 \to v_1 \to \dots \to v_t$ ($t \ge 1$) is an unbranched prefix ($\mathrm{outdeg}(v_0) = \dots = \mathrm{outdeg}(v_{t-1}) = 1$) where $v_t$ is a non-output AND-type gate $v_t = v_{t-1}^\pm \land \ell_t^\pm$ reading a parameter or affine equation $\ell_t$ and feeding child $v_{t+1}$.
1. **Parameter input ($\ell_t = z \in I$):** Fixing $z$ to its canalizing value ($\Delta m = -1, \Delta q = 0 \implies \Delta a = -1, \Delta I \le -1$) deletes $v_t, v_{t+1}$ forward by D1 ($\ge 2$ gates; $v_{t+1}$ cannot reroute to $v_{t-1}$ since $\mathrm{outdeg}(v_{t-1}) = 1$) and deletes $v_{t-1}, \dots, v_1, H, G$ backward by D2 ($t + 1$ gates):
   
```math
\Delta s \;\le\; -(t + 3), \qquad \Delta W \;\le\; -(t + 9) \implies \mathbf{\sigma \;\ge\; t - 1}.
```
   In particular, **every $t \ge 2$ internal AND-type bridge gate yields $\sigma \ge +1$ unconditionally in polynomial time** (without needing D4!).
2. **Equation input ($\ell_t = e$):** Reparameterizing one used parameter in $e$ deletes equation $e$ up front ($\Delta s = -1, \Delta I \le 0$), yielding $\Delta s \le -(t + 4)$ and **$`\sigma \ge t \ge +1`$ even at $t = 1$**.
3. **Associative XOR Spine Collapse:** If no $v_t$ ($t \ge 2$) on an unbranched prefix is AND-type, then $v_2, v_3, \dots$ are consecutive unbranched XOR/XNOR gates, which collapse by associativity into at most **one** XOR gate plus $1$ affine equation!

### Theorem 6.2 (The Canalizing-$`H`$ Pincer Law)
Suppose at $q = 0$, a bare-parameter bottom AND-type gate $G = x^\pm \land y^\pm$ has unique child $H = \mathrm{op}_H(G, u)$ where $\mathrm{op}_H$ is **non-affine (AND/OR-type)**, so $u$ has a canalizing value $`c \in \{0, 1\}`$ forcing $H \equiv \text{const}$.
1. If $u = e$ is an affine equation, fixing $e = c$ ($\Delta a = -1, \Delta I \le -1$) deletes $`\{e, H, \text{child}(H), G\}`$ ($\Delta s \le -4$), yielding **$`\sigma \ge +1`$** whenever $\mathrm{fan\text{-}out}(e) \ge 2$, $\mathrm{outdeg}(H) \ge 2$, or any D3/D4 cascade occurs.
2. If $u = z$ is a bare parameter, fixing $z = c$ ($\Delta a = -1, \Delta I \le -1$) deletes $`\{H, \text{child}(H), G\}`$ ($\ge 3$ gates), yielding **$`\sigma \ge +1`$** whenever $z$ participates in $\ge 2$ affine equations (as in every multi-bottom cyclic block, where $\deg_{\text{eq}}(z) \ge 2$ forces $\Delta s \le -5$!).

### Theorem 6.3 (Constructive 4-Way Pincer Census & Exact Remaining Obligation for $(4 + \varepsilon)n - O(d)$)
Define the **Constructive 4-Way Pincer** at $q = 0$ as choosing the maximum-$`\sigma`$ reduction among:
- **(M1)** `fix_param(p = c)` for any active parameter $p \in I$ and $`c \in \{0, 1\}`$;
- **(M2)** `fix_eq(e = c)` for any affine equation $e$ and $`c \in \{0, 1\}`$;
- **(M3)** `Case 4` across any bottom non-affine gate $G$ (reparameterizing equations first), followed by the best of `Case 1a/2/3`, `res_l` ($x = a$), `res_r` ($y = b$), or diagonal `diag` ($y = x \oplus (1 \oplus a \oplus b)$).

Exhaustive & adversarial testing across $n = 4, 5, 6, 7, 8, 10$ establishes:
1. **Part 7 §7.1's Tight Families Fall on Step 1:** Both `check_tight_circuit.py` and `check_masked_tight.py` yield $\sigma \ge +2$ immediately on Step 1 (`anchor` triggers `Case 1a` for $\sigma \ge +4$; `gate("and", ma, mb)` triggers 2-equation H4 reparameterization for $\sigma \ge +2$; cyclic blocks without `anchor` yield $\sigma \ge +3$ via `fix_eq(a_0 = 0)` or `fix_param(y_0 = 0)`).
2. **Early-Branching Unique-Bottom Escapes (`Escape A1/A2`):** Across $10{,}500$ targeted branching circuits on $n = 5, 6, 7$ avoiding Theorem 6.1 via $\mathrm{outdeg}(H) \ge 2$ or $v_1 = H \oplus w$ with $\mathrm{outdeg}(v_1) \ge 2$, **zero** $\mathrm{AGL}(I_0, 2)$-minimal circuits achieve $\sigma_1 = 0$ (the lone $n = 7$ survivor collapses $14 \to 12$ gates via Theorem 2.3(2) *and* hits $\sigma_2 = +16$ on Step 2).
3. **Adversarial Multi-Bottom `No-(x_i ^ y_i)` Circuits & The Degree-Inheritance Law:** Removing $x_i \oplus y_i$ via $e_i = x_i \oplus y_{i+1},\ f_i = x_i \oplus y_{i+2}$ (or 3-parameter coset equations $e_i = x_i \oplus d_{i+1},\ f_i = x_i \oplus d_{i+2}$ with $d_j = y_j \oplus y_{j+1}$) with XOR-type $H_i = G_i \oplus e_i$ achieves $\sigma_1 = 0$ on Step 1—yet **every** instance where $H_0$ reads $e_0$ hits **$`\sigma_2 \ge +3`$ on Step 2**:
   - Under $e_0 = x_0 \oplus y_1$ (`Double-AND-Mask`), resolving $x_0 = 0$ reroutes *both* $H_0$'s children and $e_0$'s non-$`H_0`$ children (mandatory to avoid Proposition 1.1's $3 \to 2$ collapse!) onto $y_1$, raising $\deg(y_1)$ from $3 \to \ge 4$; since every binary $B_2$ gate becomes unary or constant when one input is fixed to $0$, `fix_param(y_1 = 0)` deletes $\ge 5$ items ($\sigma_2 \ge +1$).
   - Under coset equations $e_1 = x_1 \oplus y_2 \oplus y_3$ (`Coset-Eq`), fixing $y_1 = 1$ makes $G_1 = x_1 \land 1 = x_1$, canceling $x_1$ in $H_1 = G_1 \oplus e_1 = y_2 \oplus y_3 \equiv d_2$, stripping `AND` ancestors and collapsing $\ge 9$ items ($\sigma_2 \ge +5$).

---

## 7. Theorem 7: The Product-Masked Disperser Barrier Theorem & Why Global / $\mathrm{GL}(n, 2)$ Minimality Is Provably Necessary

Can an adversary evade **even Step 2's Degree-Inheritance Law** without global circuit minimality? **Yes**—by decoupling $G_i = x_i \land y_i$ from $e_i$ into a direct product accumulator spine while giving each shifted equation $e_i, f_i$ physical fan-out $1$ into **nonlinearly product-masked** core gates! This resolves the open question of [Part 7 §7.1 (`07-affine-record.md` lines 96, 160, 169)](../../docs/monograph/parts/07-affine-record.md) across all reduction strategies and promise-semantic gate-deduplication rules simultaneously.

### Theorem 7.1 (Product-Masked Disperser Barrier Against the Full Constructive 4-Way Pincer + `D_SEM`)
Even if an algorithm may choose at every step the maximum-$`\sigma`$ move across **all** of:
- **(M1)** `fix_param(p = c)` on any active parameter (all bridge/dominator and star-center restrictions),
- **(M2)** `fix_eq(e = c)` on any multi-variable RREF affine equation,
- **(M3)** `Case 4` across **any** bottom non-affine gate (H4) followed by **any** affine-flat pair resolution (`Case 1a/2/3`, either `Case 1b` partner, or diagonal $y = x \oplus (1 \oplus a \oplus b)$),
- **(M4)** Proposition 1.1 local cone rewrites, XOR associativity on fan-out-1 trees, **and** an exact oracle for **promise-semantic non-parent gate deduplication (`D_SEM`)** (deleting any wire equal or complementary to any other parameter, equation, or gate on the active promise),

there exist:
1. **Linear-Size $\lt  4n$ Family (`s = 4n - 1`):** For every $k \ge 3$ ($n = 2k + 8$ inputs), an explicit circuit of size **$`s_0 = 8k + 31 = 4n - 1`$** (`55` gates on $n = 14$ at $k = 3$) executing **$`k = (n - 8)/2`$ consecutive $\sigma_t = 0$ steps** with **zero** semantic duplicates (`D_SEM`) at both $q = 0$ and $q = 1$ throughout; and
2. **Uniform Logarithmic-Dimension Affine Disperser Family ($d = O(\log n)$):** Uniformly constructible polynomial-size $B_2$ circuits computing explicit $O(\log n)$-dimension affine dispersers executing **$`(n - O(\log n))/2`$ consecutive $\sigma_t = 0$ steps** against M1–M4 + `D_SEM`.

**Construction & Proof.**
1. **Shifted Rank-$`(2k - 1)`$ Main Blocks:** On $2k$ variables $(x_i, y_i)_{i=0}^{k-1}$ ($k \ge 3$, indices mod $k$), define $2k$ three-term equations $e_i = x_i \oplus y_{i+1},\ f_i = x_i \oplus y_{i+2}$ and $k$ bare-parameter bottom products $g_i = x_i \land y_i$. Notice $x_i \oplus y_i$ is absent; solving $e_i = f_i = 0$ gives $y_{i+1} = x_i = y_{i+2}$ for all $i \in \mathbb{Z}_k$, so the common kernel is $`\{(0,\dots,0), (1,\dots,1)\}`$ (rank $2k - 1$).
2. **Fan-Out-$`1`$ Nonlinear Seed Product Pairs:** Introduce $\ell = 2m_s$ seed blocks $(sx_j, sy_j)_{j=0}^{\ell-1}$ ($m_s \ge 2$) with shifted equations $se_j = sx_j \oplus sy_{j+1},\ sf_j = sx_j \oplus sy_{j+2}$ and products $sg_j = sx_j \land sy_j$. Pair them into $m_s$ disjoint XORs $P_r = sg_{2r} \oplus sg_{2r+1}$ ($0 \le r \lt  m_s$). Crucially, **every $sg_j$ has physical fan-out $1$** (into $P_{\lfloor j/2 \rfloor}$), whereas $P_0, \dots, P_{m_s-1}$ may have arbitrary fan-out into nonlinear masks $R_\alpha = \bigoplus_{r : \alpha_r = 1} P_r$ without ever allowing `fix_param(sx_j = c)` to delete more than $`\{sg_j, P_{\lfloor j/2 \rfloor}, se_j, sf_j\}`$ ($4$ items, $\sigma = 0$)!
3. **Decoupled Accumulator & Fan-Out-$`1`$ Input Masking:** Sum $P_{01} \oplus g_0 \oplus \dots \oplus g_{k-1}$ along a dedicated XOR spine (`fan-out(g_i) = 1`), and give each equation $`v \in \{e_i, f_i, se_j, sf_j\}`$ **physical fan-out $1$** into a single masking gate $M_v = v \oplus R_{\alpha_v}$ (with $\alpha_{e_i} \ne \alpha_{f_j}$ so when $x_0 = x_1 = 0$ reroutes $f_0 \to y_2$ and $e_1 \to y_2$, $M_{f_0} = y_2 \oplus R_{\alpha_{f_0}}$ and $M_{e_1} = y_2 \oplus R_{\alpha_{e_1}}$ remain semantically distinct and each variable $y_2$ retains exact deletion count $2 + 1 + 1 = 4$!).
   - With $m_s = 2$ ($4$ seed blocks, $P_0 = sg_0 \oplus sg_1,\ P_1 = sg_2 \oplus sg_3,\ P_{01} = P_0 \oplus P_1$) and pairwise products $mp_i = (e_i \oplus P_0) \land (f_i \oplus P_1)$, total size is $(2k+8) + (k+4) + 3 + k + 4(k+4) = 8k + 31 = 4n - 1$ (`Part 7` of `probe_4n_minimal_cycles.py`).
   - With $m_s = 1 + \lceil \log_2 W \rceil = O(\log n)$ odd-ID masks compiling Xin Li's dimension-$`O(\log k)`$ affine extractor $h(L)$ via §7.1's 4-product AND gadget (`M_u M_v ^ M_u R_v ^ M_v R_u ^ R_u R_v ^ R_out`), every mask $R_\alpha$ permanently retains $\ge 2$ seed `AND` ancestors (so zero equations ever appear at bottom `AND` gates, blocking H4!), all wires remain pairwise distinct and non-complementary on the active promise $`Y = \{x = sx = 0\}`$ (`D_SEM` blocked!), and restricting the $4 m_s = O(\log n)$ seed variables to constants preserves dispersion at dimension $D = 2(d_0 + 4m_s + 2) = O(\log n)$. $\blacksquare$

### Corollary 7.2 (Why Global / $\mathrm{AGL}(n, 2)$ Minimality Is Both Necessary and Breaks Product-Masking)
Theorem 7.1 draws a sharp, unconditional dividing line across the $> 4n$ problem:
1. **Barrier for Purely Syntactic Polynomial-Time Flat-Finders:** Any deterministic polynomial-time flat-finding algorithm (as in Mishra–Santhanam Lemma 4.2 and Part 7 §§7.2–7.3) must accept *arbitrary* circuits of size $\lt  c \cdot n - O(d)$ without a coNP minimality witness. Theorem 7.1(1) proves that **no** single-hyperplane, bottom-gate, pair-resolution, local-rewrite, or even `D_SEM`-oracle extension of $W = s + 4q + 6I$ can push syntactic flat-finding past $4n$ without non-local algebraic/global size reduction.
2. **Immediate Collapse Under Global Minimality & $\mathbb{F}_2$-Bilinear Factoring:** Neither family in Theorem 7.1 is globally minimal:
   - In Theorem 7.1(2)'s Xin Li disperser $F = h(L) \oplus \bigoplus_{i=0}^{k-1} x_i y_i \oplus Q_{\text{seed}}$, all product masks cancel semantically out of $F$, dropping $C_{B_2}(F)$ far below the masked circuit size $O(W \log W + k)$. *(Moreover, under $\Delta a = -2$ two-variable equation-zeroing $(x_0 = 0, y_1 = 0)$ where $e_0 \equiv 0$, syntactic D1–D4 still gets $\sigma = 0$ once each $P_r$ sums $\ge 3$ fan-out-$`1`$ seed products, whereas adding `D_SEM` collapses the 4-product masked `AND` gadget via $M_u \equiv R_u \implies M_u M_v \oplus M_v R_u = M_u R_v \oplus R_u R_v = 0$ for $\sigma \ge +8$ while leaving Theorem 7.1(1)'s quadratic-mask sum at $\sigma = 0$!)*
   - In Theorem 7.1(1)'s un-unmasked $(4n - 1)$-gate circuit, $\mathbb{F}_2$-bilinearity factors the shared masks out of all $k$ products: since $\bigoplus_{i=0}^{k-1} e_i = \bigoplus_{i=0}^{k-1} f_i = S := \bigoplus_{i=0}^{k-1} (x_i \oplus y_i)$,
     
```math
\bigoplus_{i=0}^{k-1} (e_i \oplus P_0)(f_i \oplus P_1) \;=\; \Bigl(\bigoplus_{i=0}^{k-1} e_i f_i\Bigr) \;\oplus\; (P_{01} \land S) \;\oplus\; \bigl((k \bmod 2)(P_0 \land P_1)\bigr),
```
     collapsing $8k + 31 = 4n - 1$ gates down to **$`5k + O(1) = 2.5n + O(1)`$ gates** (and even with $m_s = O(\log n)$ distinct masks, expanding in basis $P_0, \dots, P_{m_s-1}$ via Four-Russians parity sharing + $\bigoplus_i (x_i y_i \oplus e_i f_i) = \bigoplus_i x_i(1 \oplus y_i \oplus y_{i+1} \oplus y_{i+2}) \oplus \bigoplus_i y_{i+1} y_{i+2}$ collapses the circuit below $3.6n \lt  4n$).
   - Thus, **any** unconditional $> 4n$ lower bound for affine dispersers **must** combine the Constructive 4-Way Pincer with a **global circuit-minimality / bilinear non-factorability invariant** ruling out decoupled nonlinear wire-masking.

---

## 8. Theorem 8: Multi-Step Domino/Cycle Elimination vs. the Self-Masked Balanced Spine ($`r = n/4`$)

Extending lookahead from $`1`$ step to $`2`$ or $`o(n)`$ steps exposes two further constructive collapses—yet simultaneously reveals a **seed-free self-masked spine** proving that *any* bounded-horizon ($`\lt n/4`$-step) syntactic elimination rule still stops at $`4n`$ without macro-unmasking or global minimality (whereas global cutwidth breaks $`4n`$ cleanly via [`anisotropic-cutwidth-46177.md`](anisotropic-cutwidth-46177.md)):

1. **2-Step Reparameterization–D4 Domino Cascade ($`\Sigma_2 \ge +5`$):** Suppose $`g_0 = x_0 \land y_0`$ has $`\deg_{\text{gate}}(y_0) = 1`$ and $`\deg_{\text{eq}}(y_0) = 1`$ via $`e_0 = x_1 \oplus y_0`$, where $`x_1`$ feeds only $`g_1 = x_1 \land y_1`$ (with leaf $`\deg(y_1) = 1`$), $`e_0`$, and one further equation $`e_1`$. On Step $`1`$, fixing $`x_0 = 0`$ deletes $`g_0`$ and triggers D4 on $`y_0 \leftarrow e_0`$, stripping $`e_0`$ from $`x_1`$ so $`\deg_{\text{eq}}(x_1)`$ drops to $`1`$; on Step $`2`$, fixing $`x_1 = 0`$ deletes $`g_1`$ (isolating leaf $`y_1`$, so $`\Delta I_2 = -2`$) and collapses $`e_1`$ via D3 ($`\Sigma_2 \ge +5`$; $`+6`$ in the minimal replay witness).
2. **2-Step Pure-`AND` Cycle Collapse ($`\Sigma_2 \ge +6`$):** On a $`2`$-regular cycle of bare products $`c_j = s_j \land s_{j+1}`$ ($`\deg_{\text{eq}}(s_j) = 0`$) summed along an XOR spine, fixing $`s_0 = 0`$ deletes $`c_{r-1}, c_0`$ and two spine XORs ($`\sigma_1 = 0`$) while dropping $`\deg(s_1)`$ to $`1`$ (only $`c_1 = s_1 \land s_2`$); fixing $`s_2 = 0`$ on Step $`2`$ deletes $`c_1, c_2`$ and leaves $`s_1`$ completely isolated ($`\Delta I_2 = -2`$ for $`r \ge 5`$, giving $`\sigma_2 = +6`$, and $`\Delta I_2 = -3`$ at $`r = 4`$ where $`s_3`$ is isolated simultaneously for $`\sigma_2 = +12`$).
3. **Self-Masked Balanced Spine (`> 4n` Bounded-Horizon Barrier vs. Macro-Unmasking):** On $`n = 2k`$ inputs ($`k = 2r \ge 6`$) with shifted rank-$`(2k - 1)`$ equations $`e_i = x_i \oplus y_{i+1},\ f_i = x_i \oplus y_{i+2}`$, partition $`g_i = x_i \land y_i`$ directly into two balanced $`r`$-product XOR spines $`P_0 = \bigoplus_{i=0}^{r-1} g_i`$ and $`P_1 = \bigoplus_{i=r}^{2r-1} g_i`$ ($`r = n/4`$) with **no auxiliary seed variables**, and feed $`e_a \oplus P_0`$ and $`f_b \oplus P_1`$ into $`M \gt k`$ distinct quadratic products $`mp_{a,b} = (e_a \oplus P_0) \land (f_b \oplus P_1)`$ (producing initial size $`s_0 \gt 4n`$—e.g. $`s_0 = 59 \gt 4 \times 12 = 48`$ at $`n = 12, r = 3`$—with zero `D_SEM` semantic duplicates).
   - **$`(\lt n/4)`$-step barrier:** Along *every* sequence of $`t \le r - 1`$ parameter/equation fixes, at least one product $`g_i`$ survives in both $`P_0`$ and $`P_1`$, keeping $`\sigma_1 = \dots = \sigma_{r-1} = 0`$.
   - **$`r`$-step macro-unmasking collapse:** Fixing $`x_0 = \dots = x_{r-1} = 0`$ ($`\Delta a = -r = -n/4`$) collapses $`P_0 \equiv 0`$ and simultaneously unmasks all $`k`$ gates $`e_a \oplus P_0 \to e_a`$, yielding $`\Sigma_r \ge k - 1 \ge +5`$ (and $`+2r`$ whenever $`2r`$ distinct masks collapse).
