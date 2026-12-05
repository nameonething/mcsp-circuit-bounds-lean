# Collision obstructions for the Polynomial–Hadamard graph writer and the three structural laws for Levin's question

In §4.9 of the monograph (`selection-canonicalorbit`), any two 3-CNF formulas $(A_0, A_1)$ are embedded into canonical ternary formulas $(D_0, D_1)$ whose serialized polynomial encodings over $\mathbb{F}_{2^h}$ satisfy $F_1(X) = F_0(X + 1)$ identically, forcing exact equality of unrestricted $B_2$ circuit minima $C_{B_2}(T_{D_0}) = C_{B_2}(T_{D_1})$ via a single primary-input negation. In `single-budget-cubic-cutoff.md`, the *tagged edge-incidence* graph writer achieves the same zero-slack equality $C_{B_2}(T_{G_{\text{left}}}) = C_{B_2}(T_{G_{\text{right}}})$ on connected simple triangle-free cubic graphs at $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$ via the cross-wire swap $e_0 \leftrightarrow f_0$.

By contrast, attempting to realize $P_-(X) = P_+(X + 1)$ on twice-subdivided cubic graphs under the **Polynomial–Hadamard writer** $T_G(x, z) = \langle z, P_G(x) \rangle$ stalled on a $600$-vertex calibration ring pair $(H_+, H_-)$ (`600-vertex-labeling-search.md`), and §14 of `Global-graph-queries-and-polynomial-mask-bounds.md` (`ordinary-open-problems.md`) posed two concrete questions for reaching an unrestricted single-budget cutoff: (i) short negative exact-size certificates on NO instances, and (ii) admissible pairs obeying $P_{H'}(X) = P_H(X + 1)$. This note proves mathematically why sparse-graph translation collisions are obstructed, establishes an exact MSB bit-slice Lucas and modulo-$`4`$ top-row invariant at all power-of-two orders $N = 2^k$ alongside exhaustive $c = 1$ impossibility at $N = 16$ and $N = 24$, proves a tight-adversary drift barrier refuting multi-step drift amortization and an injectivity-counting barrier on short negative certificates, and synthesizes the three structural laws that any unconditional deterministic reduction for Levin's question must satisfy.

---

## 1. Closed upper subsystem and overconstraint on the 600-vertex ring pair

Recall the encoding on $N = 600$ vertices: label $`v \in \{1, \dots, 600\}`$ writes its sorted neighbor labels into row $j = v - 1$ at exponents $3j, 3j+1, 3j+2$ (padding degree-$`2`$ rows with $0$ in $3j+2$), forming $P(X) = \sum_{e=0}^{1799} c_e X^e$ over $\mathbb{F}_{4096}$. Under $X \mapsto X + 1$ in characteristic two,

```math
S(c)_i = \bigoplus_{\substack{0 \le e \lt 1800 \\ (e \mathbin{\&} i) = i}} c_e \qquad (0 \le i \lt 1800).
```

The $600$-vertex search partitioned labels into three bands: Band $0$ ($1\text{--}255$), Band $1$ ($256\text{--}511$), and Band $2$ ($512\text{--}600$, $89$ vertices).

### Proposition 1 (Band-2 self-closure and local row-512 map)

*On any $1{,}800$-coefficient array:*
1. *The $264$ exponents $1536, \dots, 1799$ (all $88$ rows for labels $513\text{--}600$) form a **closed invariant linear subsystem** under $S$: no exponent $e \lt 1536$ contributes to $S(c)_i$ for $i \ge 1536$.*
2. *Row $512$ ($j = 511$, exponents $1533, 1534, 1535$) receives **zero** contributions from rows $513\text{--}600$ and transforms purely locally as*

```math
(c_{1533}, c_{1534}, c_{1535}) = (a, b, c) \;\longmapsto\; (a \oplus c,\ b \oplus c,\ c).
```

3. *If row $512$ belongs to a degree-$`2`$ vertex ($c = 0$), its two neighbor labels $(a, b)$ must be identical on both graphs. If row $512$ belongs to a cubic vertex ($1 \le a \lt b \lt c \lt 512$), the translated row $(a \oplus c, b \oplus c, c)$ remains strictly sorted with positive entries ($1 \le a \oplus c \lt b \oplus c \lt c$) **if and only if** bit $\mathrm{msb}(a \oplus b)$ of $c$ is $0$ and bit $\mathrm{msb}(b)$ of $c$ is $1$.*

**Proof.**
1. Every $i \ge 1536 = 1024 + 512$ has both bit $10$ and bit $9$ equal to $1$, so $`(e \mathbin{\&} i) = i \implies e \ge 1536`$.
2. Write $1532 = 1024 + 508$, where $508 = 4 + 8 + 16 + 32 + 64 + 128 + 256$. Each $`i \in \{1533, 1534, 1535\}`$ equals $1532 + r$ with $`r \in \{1, 2, 3\}`$. Any $e > 1535$ satisfying $`(e \mathbin{\&} i) = i`$ must keep bit $10$ and all seven bits of $508$ set while also setting bit $9$ ($512$), forcing $e \ge 1024 + 512 + 508 = 2044 > 1799$. Inside $`\{1532, 1533, 1534, 1535\}`$, bit-containment of $`r \in \{1, 2, 3\}`$ yields $S(c)_{1533} = c_{1533} \oplus c_{1535}$, $S(c)_{1534} = c_{1534} \oplus c_{1535}$, and $S(c)_{1535} = c_{1535}$.
3. When $c = 0$, $(a \oplus 0, b \oplus 0, 0) = (a, b, 0)$. When $1 \le a \lt b \lt c$, let $r = \mathrm{msb}(a \oplus b)$; above bit $r$, $a$ and $b$ agree (hence $a \oplus c$ and $b \oplus c$ agree), while at bit $r$ we have $a_r = 0, b_r = 1$. Thus $a \oplus c \lt b \oplus c \iff (a \oplus c)_r \lt (b \oplus c)_r \iff c_r = 0$. Similarly, let $k = \mathrm{msb}(b)$; above bit $k$, $b$ vanishes so $b \oplus c$ agrees with $c$, while at bit $k$ we have $b_k = 1$, so $b \oplus c \lt c \iff (b \oplus c)_k \lt c_k \iff c_k = 1$. Since $a \lt c$, $a \oplus c \ge 1$ holds automatically. $\square$

*(Proposition 1 explains why `full_label_tail.py` succeeded at $64$ terminal rows—where Band-$`0`$/$`1`$ neighbor labels of disjoint Band-$`2`$ owners could still be chosen freely—yet timed out attempting all $89$ Band-$`2`$ rows, where closed-subsystem saturation collides with Band-$`0`$/$`1`$ supply and reciprocity constraints.)*

---

## 2. Information-theoretic counting obstruction and exact $c = 1$ exclusion

Why did $F_1(X) = F_0(X + 1)$ admit a clean polynomial-time construction for 3-CNF streams in §4.9 while resisting twice-subdivided cubic graphs? A sharp entropy count reveals an asymptotic $\frac{3}{4} N \log_2 N$-bit deficit caused by **undirected graph reciprocity** ($v \in N(u) \iff u \in N(v)$) and **degree-$`2`$ zero slots**, and at small admissible orders an exact MSB bit-slice invariant rules out unit-translation collisions altogether.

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

**Proof.** By Bender–Canfield / Wormald, the number of labeled simple $3$-regular graphs on $n$ vertices is $(1 + o(1)) e^{-2} \frac{(3n)!}{(3n/2)! 2^{3n/2} 6^n}$. Subdividing each of the $3n/2$ undirected core edges $`\{u, v\}`$ twice introduces $3n$ degree-$`2`$ vertices; assigning distinct labels in $`\{1, \dots, 4n\}`$ to all $4n$ vertices gives $(4n)!$ labelings, each isomorphism class of labeled core being counted $n!$ times (exchanging the two interior labels on a core edge $`\{u, v\}`$ produces a *different* labeled graph because one touches $u$ and the other touches $v$). Since $P_G$ uniquely reconstructs the labeled graph $G$, $|\mathcal{P}_N|$ equals the number of labeled twice-subdivided simple cubic graphs on $N = 4n$ vertices:

```math
|\mathcal{P}_N| = (1 + o(1)) e^{-2} \frac{(3n)!}{(3n/2)!\, 2^{3n/2}\, 6^n} \cdot \frac{(4n)!}{n!}.
```

Applying Stirling's formula $\ln(k!) = k \ln k - k + O(\ln k)$ with $n = N/4$ gives:
- $\log_2 \frac{(3n)!}{(3n/2)! 2^{3n/2} 6^n} = \frac{3}{8} N \log_2 N + \frac{\frac{3}{8}\ln(3/4) - \frac{3}{8} - \frac{1}{4}\ln 6}{\ln 2} N + O(\log N)$,
- $\log_2 \frac{N!}{(N/4)!} = \frac{3}{4} N \log_2 N + \frac{\frac{1}{2}\ln 2 - \frac{3}{4}}{\ln 2} N + O(\log N)$.

Adding the two (plus $\log_2(e^{-2}) \cdot n = -\frac{1}{2\ln 2} N$) yields $\frac{9}{8} N \log_2 N - c_1 N + O(\log N)$. Doubling gives $\frac{9}{4} N \log_2 N - 2c_1 N + O(\log N)$ for $|\mathcal{P}_N|^2$. $\square$

### Theorem 2 (MSB bit-slice Lucas & modulo-4 top-row invariant at $`N = 2^k`$, and exhaustive $`c = 1`$ exclusion at $`N = 16, 24`$)

*Addressing the concrete $`c = 1`$ feasibility test of `Global-graph-queries-and-polynomial-mask-bounds.md` (§14.2 / `ordinary-open-problems.md`), suppose $`H`$ and $`H'`$ are admissible connected twice-subdivided simple cubic graphs on $`N`$ vertices ($`0`$-indexed $`u \in \{0, \dots, N-1\}`$ with plus-one codes $`u + 1 \in \{1, \dots, N\}`$) satisfying $`P_{H'}(X) = P_H(X + 1)`$:*

1. **Power-of-two MSB rigidity ($`N = 2^k`$, $`k \ge 4`$):** *Only vertex $`u_* = 2^k - 1`$ has bit $`k`$ (weight $`2^k`$) equal to $`1`$ in its plus-one code $`u_* + 1 = 2^k`$. Because $`2^k`$ is strictly largest among all codes, $`u_*`$ sits in slot $`3v + (\deg(v) - 1) \in \{3v + 1, 3v + 2\}`$ of each neighbor $`v \in N(u_*)`$. Let $`Q_H(X) \in \mathbb{F}_2[X]`$ be the bit-$`k`$ coordinate polynomial of $`P_H(X)`$, so $`Q_{H'}(X) = Q_H(X + 1)`$.*
   - **Forced subdivision degree:** *Every exponent of $`Q_H`$ and $`Q_{H'}`$ is $`\ge 1`$, so $`0 = Q_{H'}(0) = Q_H(1) \equiv \deg_H(u_*) \pmod 2`$. Hence $`\deg_H(2^k - 1) = \deg_{H'}(2^k - 1) = 2`$.*
   - **Modulo-4 top-row invariance:** *Row $`u_* = 2^k - 1`$ occupies the highest three exponents $`i_0 = 3 \cdot 2^k - 3 \equiv 1 \pmod 4`$, $`i_1 = 3 \cdot 2^k - 2 \equiv 2 \pmod 4`$, and $`i_2 = 3 \cdot 2^k - 1`$ with $`p_{i_2}(H) = 0`$. Since $`(i_1 \mathbin{\&} i_0) \ne i_0`$ and no terms exist above $`i_2`$, $`p_{i_0}(H') = p_{i_0}(H)`$ and $`p_{i_1}(H') = p_{i_1}(H)`$, forcing **identical neighbor sets** $`N_{H'}(2^k - 1) = N_H(2^k - 1)`$.*
   - **Lucas power-of-two collapse:** *Writing $`Q_H(X) = X^a + X^b`$ ($`1 \le a \lt b \le 3 \cdot 2^k - 4`$), Lucas submask inclusion-exclusion gives $`\mathrm{wt}(Q_H(X + 1)) = 2^{\mathrm{wt}_2(a)} + 2^{\mathrm{wt}_2(b)} - 2^{\mathrm{wt}_2(a \mathbin{\&} b) + 1} = 2`$. Every weight-$`2`$ swap solution $`\{2^r, 2^r + 2^s\} \mapsto \{2^s, 2^r + 2^s\}`$ ($`r \ne s`$) changes $`\{\lfloor a/3 \rfloor, \lfloor b/3 \rfloor\}`$ (save $`\{1, 2\}`$, where $`1 + 2 = 3 \equiv 0 \pmod 3`$ violates $`e \not\equiv 0 \pmod 3`$) and is eliminated by $`N_{H'}(u_*) = N_H(u_*)`$. Thus $`Q_H(X) = Q_{H'}(X) = X^{2^r} + X^{2^s}`$ with $`r \not\equiv s \pmod 2`$ and $`\{r, s\} \ne \{0, 1\}`$, leaving **exact count***

```math
\left\lceil \frac{k + 2}{2} \right\rceil \left\lfloor \frac{k + 2}{2} \right\rfloor - 1 \;=\; O(\log^2 N)
```

   *candidate placements for $`u_* = 2^k - 1`$ ($`8`$ at $`N = 16`$, $`11`$ at $`N = 32`$, $`15`$ at $`N = 64`$).*
2. **Exhaustive impossibility at $`N = 16`$ and $`N = 24`$:** *Across all $`16!`$ labelings at $`N = 16`$ ($`K_4`$ core; $`18{,}980`$ search nodes across the $`8`$ Lucas top pairs, replayed in `check_ph_obstructions.py`) and across all $`24!`$ labelings and both opposite-cover cores ($`K_{3,3}`$ and the triangular prism) at $`N = 24`$ ($`811{,}615{,}686`$ exact branch-and-bound nodes), there are **zero** admissible graph pairs $`(H, H')`$—even with equal cover answers—satisfying $`P_{H'}(X) = P_H(X + 1)`$.*

---

## 3. Why Polynomial–Hadamard lacks cross-wire symmetry, and two unconditional barriers on §14 routes

Comparing the two graph writers pinpoints the exact structural divide at the single square-root budget $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$:

| Structural feature | Tagged Edge-Incidence $T_G((b,e),(c,f))$ | Polynomial–Hadamard $T_G(x, z) = \langle z, P_G(x) \rangle$ |
|---|---|---|
| **Cross-factor wire symmetry** | **Yes:** $e_0 \leftrightarrow f_0$ preserves $D = [e=f]$ and transposes $(2p, 2q+1) \leftrightarrow (2p+1, 2q)$, changing $\tau(G)$ with $\Delta C_{B_2} = 0$. | **No:** `signed-isolation.md` (§2) proves any signed equivalence separates $x$ from $z$ and forces $P_2(x) = B(P_1(Ax+c))$ with $A(x) = s x^{2^j}$. |
| **All-budgets cutoff $s(G, k)$** | $\iff \mathrm{P} = \mathrm{NP}$ (`connected-cubic.md`) | $\iff \mathrm{P} = \mathrm{NP}$ (Part 1, §5) |
| **Single-budget cutoff $s(G)$ at $K(N)$** | **$`\iff \mathrm{P} = \mathrm{NP}`$** (`single-budget-cubic-cutoff.md`, Theorem 1) | **Open** for full-information $\mathrm{P}$-cutoffs (row-sum & comparator-degree lower bounds proved in `global-row-cutoffs.md`). |
| **Minimum circuit drift on paired SAT switch** | $\Delta C_{B_2} = \mathbf{0}$ | $0 \le |C_{B_2}(T_+) - C_{B_2}(T_-)| \le D_N = O((\log N)^{1+o(1)})$ (Part 1, §4.5, $T_2 = T_1 \oplus \Delta_N$). |

### Theorem 3 (Tight-adversary drift barrier and writer-injectivity barrier on short negative certificates)

1. **Tight-adversary impossibility of multi-step drift amortization:** *Define the tight single-budget oracle*

```math
s^*(H) := C_{B_2}(T_H) - \mathbf{1}_{[\tau(H) \gt K(|V(H)|)]}.
```

   *Then $`s^*`$ is a **valid** single-budget cutoff on every admissible graph $`H`$ ($`s^*(H) = C_{B_2}(T_H)`$ when $`\tau(H) \le K(N)`$, and $`s^*(H) = C_{B_2}(T_H) - 1 \lt C_{B_2}(T_H)`$ when $`\tau(H) \gt K(N)`$). Yet on **any** opposite-answer pair $`(H_{\text{YES}}, H_{\text{NO}})`$ satisfying $`C_{B_2}(T_{H_{\text{NO}}}) = C_{B_2}(T_{H_{\text{YES}}}) + 1`$—a **single gate** of upward circuit-size drift across the threshold—we have*

```math
s^*(H_{\text{YES}}) = C_{B_2}(T_{H_{\text{YES}}}) = \bigl(C_{B_2}(T_{H_{\text{YES}}}) + 1\bigr) - 1 = s^*(H_{\text{NO}}).
```

   *More generally, along any calibration ladder $`\mathcal{G}^{(0)}, \dots, \mathcal{G}^{(W)}`$ with $`\tau(\mathcal{G}^{(j)}) \le K(N) \iff j \le j^*`$, if $`C_{B_2}(T_{\mathcal{G}^{(j)}}) = C_0 + \mathbf{1}_{[j \gt j^*]}`$, then $`s^*(\mathcal{G}^{(j)}) \equiv C_0`$ is **strictly constant across all $`j \in \{0, \dots, W\}`$**, leaking zero bits about $`j^*`$. Unlike multi-budget queries $`s(H, k)`$ on a *single* graph $`H`$ (where $`C_{B_2}(T_H)`$ is fixed across $`k`$), Grochow-style multi-candidate pruning **cannot** amortize even $`+1`$ gate of uncertified drift across distinct graphs: black-box comparison of $`s(H_+)`$ and $`s(H_-)`$ separates $`(\mathrm{SAT}, \mathrm{UNSAT})`$ from $`(\mathrm{UNSAT}, \mathrm{SAT})`$ **if and only if** $`C_{B_2}(T_{H_+}) - C_{B_2}(T_{H_-})`$ is confined to a known integer interval $`[L_N, L_N + 1]`$ of width one.*
2. **Writer-injectivity barrier on short negative exact-size certificates (§14.1):** *On $`N`$-vertex graphs with $`\ell_x = \lceil \log_2(3N) \rceil`$, every coefficient of $`P_H(X)`$ has degree $`\lt 3N \le 2^{\ell_x}`$, so probing $`T_H(x, e_j)`$ at all $`2^{\ell_x}`$ field points $`x`$ and unit vectors $`z = e_j`$ uniquely interpolates $`P_H(X)`$ and hence $`H`$. Thus $`H \mapsto T_H`$ is **injective on all labeled graphs**. For any polynomial-time reduction $`\phi \mapsto H_\phi`$ mapping $`2^{\Omega(L)}`$ unsatisfiable $`L`$-bit formulas to distinct labeled graphs on $`N = L^{O(1)}`$ vertices, Shannon counting over $`B_2`$-circuits on $`m = \ell_x + \ell_z = 2\log_2 N + O(1)`$ inputs forces $`1 - o(1)`$ of those UNSAT tables to satisfy*

```math
C_{B_2}(T_{H_\phi}) = \Omega\left(\frac{L}{\log L}\right) = N^{\Omega(1)}.
```

   *In particular, UNSAT images cannot lie in the polylogarithmic gate-count regime $`O(\log N / \log\log N)`$ where brute-force DAG enumeration certifies exact size in polynomial time; sound $`\mathrm{NP}`$ exact-size certificates on $`H_\phi`$ require $`\mathrm{NP}`$ lower-bound witnesses for $`\mathrm{coMCSP}`$ at polynomial circuit sizes $`N^{\Omega(1)}`$ on $`O(\log N)`$-input tables.*

---

## 4. Where this leads: three necessary structural laws for Levin's question

Combining Part 2 (`records-conditional-reduction`), §4.9, `CoverDescent.lean`, `single-budget-cubic-cutoff.md`, and Theorems 1–3 yields a sharp structural classification of **every** candidate deterministic polynomial-time reduction $\Phi \mapsto (T_\Phi, s(\Phi))$ from 3-SAT to Explicit Total $B_2$-MCSP (assuming $\mathrm{P} \ne \mathrm{NP}$, or $\mathrm{NP} \not\subseteq \mathrm{P}/\mathrm{poly}$):

1. **Law I — Anti-Collision Across Mixed Pairs (No Orbit Sharing or Width-1 Drift):**
   There can exist **no** polynomial-time constructible pairing $(\Phi_0, \Phi_1) \mapsto (\Psi_0, \Psi_1)$ preserving independent SAT answers ($\Psi_i \in \mathrm{SAT} \iff \Phi_i \in \mathrm{SAT}$) for which $T_{\Psi_1} = T_{\Psi_0} \circ \pi \oplus \varepsilon$ under any primary-wire signed permutation $\pi \in B_{n_{\text{in}}}$—nor any pairing with $C_{B_2}(T_{\Psi_0}) - C_{B_2}(T_{\Psi_1}) \in [L, L+1]$ for computable $L$.
   * *What it kills:* Canonical 3-CNF polynomial streams (§4.9), two-biclique swap tables (§4.1), and the tagged edge-incidence graph table even at a single fixed square-root budget (`single-budget-cubic-cutoff.md`, Theorem 1).
2. **Law II — Super-Linear Batch Entanglement (Anti-Wrapper Decomposability):**
   Whenever the reduction factors through an optimization problem $(G, k) \mapsto (W(G), s(G, k))$ with $\le B^*$ table classes per instance, $L \times L$ opposing-weight instance grids $\mathcal{G}_+, \mathcal{G}_-$ **must** satisfy $|C_{B_2}(W(\mathcal{G}_+)) - C_{B_2}(W(\mathcal{G}_-))| = \Omega(L / (B^*)^2)$—they cannot share a common core subfunction $F$ with sublinear routing/comparison wrapper cost $o(L)$.
   * *What it kills:* Every local, homomorphic, walk/incidence, or block-addressable graph/hypergraph encoding across budgets, even under Babai–Luks canonization, $|V|^{1-\varepsilon}$ approximation slack, and $\mathrm{P}/\mathrm{poly}$ advice (`single-budget-cubic-cutoff.md`, Theorem 2).
3. **Law III — One-Way Witness Hiding Under Unrestricted Gate Sharing:**
   When a writer escapes Laws I and II by fixing a **uniform threshold** $s(\Phi) = s_0(|\Phi|)$ (so Law I simply demands the true MCSP separation $C_{B_2}(T_{\Phi_{\text{SAT}}}) \le s_0 \lt C_{B_2}(T_{\Phi_{\text{UNSAT}}})$!), two simultaneous constraints remain (`Part 2` & `CoverDescent.lean`):
   * **YES-side anti-extraction:** The small circuit witness $C$ on satisfiable $\Phi$ cannot expose its satisfying assignment to a polynomial-time forward-evaluator/alternation/XOR-decoder algorithm (which otherwise solves SAT directly without MCSP); this is why Part 2 encrypts/masks records under a one-bit-stretch generator (H3) and NIWI proof (H4).
   * **NO-side anti-sharing:** On unsatisfiable $\Phi$, every unrestricted $B_2$ DAG—with arbitrary fan-out and cross-slice gate reuse—must still exceed $s_0(|\Phi|)$; as §7's oracle separation in `Additive-generation-and-the-MCSP-open-questions.md` proves, forcing one non-image slice past $s_0$ requires an explicit bounded-time nondeterministic hitting/incompressibility property (H2) beyond H1+H3+H4 alone.

---

## 5. Reproducing the checks

```sh
python -B research/replays/polynomial-hadamard-frontier/check_ph_obstructions.py
```
