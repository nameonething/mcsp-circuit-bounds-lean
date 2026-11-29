# Version 17 Monograph — Parts II–III (§4–§5): Compressed Fourier-Dictionary Lifting & Triply Promised Embeddings

This document records the historical Version 17 milestone. [Current master](../monograph/README.md) · [Current verification ledger](../monograph/verification.md)

> [!IMPORTANT]
> **Archived notes — read together with [Scope & Errata](../README.md#scope--errata).** Nothing in this part is machine-checked: it contains no Lean-verified theorem, and all of its claims are unverified prose.

[← Part Ib (§3.7–§3.9)](./Part_Ib_Shannon_SharpR0_and_Counting.md) · [Master Overview](../MCSP_Compressed_Fourier_Dictionary_Lifting_Roadmap_v17_Master.md) · [Next: Parts IV–V & Appendix A →](./Parts_IV_to_V_Levin_Barriers_and_Appendix.md)

---

## 4. Part II — Compressed Fourier-Dictionary Lifting: Exact $d \le 4$ vs. $d \ge 5$ Dichotomy

### 4.1–4.3 Foundations: $2m - d - 1$ Bound, Staged Transposition `(DL)`, & One-Gate Crosswalk

- **Theorem 4.1 (strong Fourier-column lower bound).** Suppose $`K_X(g)=\ker A`$, $A$ has rank $b$ and $r$ distinct nonzero columns, and $g$ depends on each of the $a$ auxiliary $Z$ variables counted in the bound. Then $`C_{B_2}(g)\ge 2r-b+a-1`$. For a lift $`F_{h,P}`$ with $`K_X(F_{h,P})=\ker P`$, rank $d$, and all $m$ columns nonzero and pairwise distinct, this gives $`C(F_{h,P})\ge 2m-d-1`$.
- **Theorem 4.2 (Exact Staged-Lift Transposition `(DL)`):** Reversing the primal affine DAG $\mathcal G$ of a normalized live $`B_2`$ circuit ($C = r + L$) produces a staged dual XOR DAG $\mathcal G^\top$ ($\sigma = r - \tau$) with exact dual XOR cost $`L_{\mathrm{stage}}(\mathcal G^\top) = C - m + 1`$, and conversely (`4,264` live $m=3$ circuits verified). $\square$
- **Theorem 4.3 (One-Gate Lift / Frontier Crosswalk):** At primal cut $`(A_t, Z_t, Y_t, B_t)`$ with $`V_t := \mathrm{span}\{a_j : j \in Y_t\}`$, residual class $`E_{A_t, z}(a) \equiv [A_{A_t} a \oplus A_{Z_t} z]_{h, V_t}`$ ($\le 2^d$ classes); $`|B_t| \ge \mathrm{rank}(A_{A_t})`$ when $`V_t = \mathbb F_2^d`$; T1–T4 commute with `(DL)` (`559` circuits / `1,533` steps audited). $\square$

---

### 4.4 Positive Half of the Dichotomy: Universal Rank Alignment for ALL Fourier Dimensions $d \le 4$

- **Lemmas 4.4A–B & Theorem 4.4C ($d \le 3$):** Additive lifting preserves $\delta$; all **`5,888 / 5,888`** non-basis $d = 3$ instances admit an optimal $\delta = 0$ circuit ($m = 4..7$; $`P_{4b}`$ has $\Delta \ge 1$ and `16/92` tied oblique $\delta = 1$ optima).
- **Theorems 4.4D–H ($d = 4, m = 5, 6, 7$):** Complete $m = 5$ (`570/570` orbits, `376/376` $C \le 7$ assumption-free; size-9 `0x5442422a`), complete $m = 6$ (ALL `124,928/124,928` pairs, including all `47` hard orbits / `7,920` pairs and `314/314` 5-input hints re-proved from scratch in `2,332,553` states; size-9 `A_144e = 0xe24721844812742e`), and `3,780/6,420` $m = 7$ pairs directly from $m = 6$.
- **Computer-Assisted Theorem 4.4I (Complete Rank-Four Alignment — All `975,437,824` Distinct-Column Pairs & Duplicates):** Duplicate columns contract at cost $+1$ preserving alignment; $m \ge 9 \to m = 8$ reduces via pigeonhole ($`C(P) = 2 + \min_a C(P \setminus \{a\})`$); at $m = 7, 8$, Collective Minimum-Missing-Circuit Rules 1–4 (Rule 4 independently verified across all `6,420 + 6,435` dictionaries) + exhaustive Restriction-Test search exclude all `242` residual size tests (`7,516,236` states; 12 cost-table SHA-256 `b217281e...`). $\blacksquare$

---

### 4.5 Negative Half of the Dichotomy: General Aligned Lower Bound & Unconditional Refutation at $d \ge 5$

- **Theorem 4.5:** $`C_{\mathrm{aligned}}(h, P) \ge m - 1 + \lambda(P)`$ in every dimension $d$ (tight on point-test quotients). $\square$
- **Lemma 4.6A & Theorem 4.6A ($m = 6, d = 5$ Refutation):** If every position is flipped by some period in $K(F)$, the Two-Transpose Lemma forces $`C_{\mathrm{aligned}}(F) \ge 2d - 1`$. The 6-input quadratic $F = bc \oplus (1 \oplus e)(a \oplus b) \oplus d(a \oplus c) \oplus t = \texttt{0x653f03599ac0fca6}$ ($`K = \{0, 63\}, d = 5, G = \texttt{0x9ac0fca6}`$) has **$`C_{B_2}(F) = 8 \lt 9 = C_{\mathrm{aligned}}(F)`$** (algebraically proved via Lemma 4.6A; $C(G) = 7$ independently confirmed in `406` states and cross-checked in `12,730,481` states). $\blacksquare$
- **Theorems 4.6B & 4.6C (Infinite Gap & Linearly Growing Surplus):** $`F_k := \bigwedge_{j=1}^k F^{(j)}(x^{(j)})`$ ($n = 6k, d = 5k$, distinct columns) has **$`C_{\mathrm{aligned}}(F_k) = 10k - 1`$ vs. $`C_{B_2}(F_k) \le 9k - 1`$** (gap $\ge k = n/6$) and forces **$`\delta \ge \lceil k/4 \rceil = \lceil n/24 \rceil`$** on every optimal circuit. $\blacksquare$

---

### 4.6 Theorem 4.7: Vertex-Cover Residual Embedding & Optimal-Synthesis Bypass

**Theorem 4.7.** Let $G=(V,E)$ be a simple graph with at least one edge, $n=\lvert V\rvert$ and $`d_E=\lfloor\log_2\lvert E\rvert\rfloor+1`$. Reserve the all-zero address for no edge and map the nonzero addresses onto $E$. For period-free $h$ with $C(h)\gt n-1$, set $`F_G(x,z)=h(z)\land\bigvee_{i=1}^{d_E}x_i`$ and $`b_v(x,z)=h(z)\land[v\in e(x)]`$. The residual cost is $`C(F_G\mid x,z,B)=\mathrm{VC}(G)-1`$ (63 four-vertex checks). Directly computing $h$, the OR of the address bits and their AND gives $`C(F_G)\le C(h)+d_E`$. On the graph consisting of one edge, each of its two endpoint features equals $`F_G`$, so their shared cost satisfies $`J(B)=C(F_G)`$. A strict saving over $J(B)$ needs a further hypothesis.

---

## 5. Part III — Basis-Dictionary Dominance, Period-Free & Triply Promised Embeddings, Masked-Fibre Partial-MCSP, & $\rho = 3$ Cuts

### 5.1–5.2 Theorems 5.1, 5.2, 5.2B, 5.2C, 5.2D, & 5.2E

- **Theorem 5.1 (Continuation-Matching Dominance Floor):** Leaves $\ge 2^{s - O(\log s)}$ incomparable optimal prefixes on $`\mathrm{PAR}_n`$ and $2^{\Omega(s)}$ on period-free $`h_k`$. $\square$
- **Theorems 5.2 & 5.2B (Canonical Level-Ordering, Period-Free Floor, & Periodic Triviality):** Level-ordering enumerates $\le 2^{s \log(q+s) + O(s+q)}$ DAGs (`49,149` compositions); block packing yields $2^{(1-o(1)) s \log s}$ distinct period-free targets (HIW STOC 2024's $4/5$ exponent is nonuniform); periodic targets satisfy $C(f) \le (\frac{1}{2} + o(1)) 2^q / q$. $\square$
- **Theorem 5.2C (Exact Additive Period Removal & Balanced Reduction):** Pivot splitting $`x_i \leftarrow x_i \land z_i`$ + $(g \land u) \oplus v$ gives balanced, period-free $h$ with **$`C_{B_2}(h) = C_{B_2}(f) + k + 2`$** (`261,866/261,866` verified; top XOR $v$ creates a complementing shift with $`H_2(P) \le 1`$). $\square$
- **Theorem 5.2D (Two-Entry Same-Arity Theorem & Three-Promise Listing Floor):** For $n \ge 3$, every balanced periodic $f$ has $`\mathrm{wt}(D_a f) \equiv 0 \pmod 8`$, so swapping **any** opposite-valued pair yields a balanced, period-free $g$ (`55,904/55,904` swaps & `65,792` Knuth prefix checks at $`n \in \{3, 4\}`$) with same-arity distortion $|C(g) - C(f)| \le 3n + 2$. Intersecting balance, period-freeness, and the strong entropy promise still leaves **$`2^{(1 - o(1)) s \log s}`$** distinct size $\le s$ targets at arity $q$. $\square$
- **Theorem 5.2E (Deterministic $\mathrm{poly}(2^q)$ Triply Promised Embedding & Arity Limit):** Using Lemma II-E1's explicit background $`B(x) = \mathrm{Tr}_{\mathbb F_{2^m}/\mathbb F_2}(x^{-1})`$, protecting $z = 0^k$ ($`f(x)`$) and $`(0^q, e_i)`$ ($`1 - f(0^q)`$), and forcing a single constant on an unprotected prefix $`[0, L^*]`$ deterministically constructs a triply promised $`m`$-input table $G$ in $\mathrm{poly}(2^q)$ time with $m = \frac{16}{15} q + O(\log q)$ ($m = q + O(\log q)$ for $o(1)$ deficit), $G(x, 0^k) = f(x)$, and **$`C(f) + k \le C(G) \le C(f) + B_m`$** ($`B_m = O(m^2 \log m)`$; coupling loss $`h_2(\tau) + \tau b = o(2^{-m/16})`$). Data processing on $`\mathrm{AND}_q`$ proves **$`k \ge m / 16 - 3`$** is tight on $m = 16 \cdot 2^j$ for strong-promise affine-face embeddings, and Theorem I-v8D further forces $`C(G) - C(\mathrm{AND}_q) \ge m + k + t(m) - 1`$. (Verified on all `16 + 256` finite embeddings with $k = 2$; over $`\mathbb F_2[x]/(x^4 + x + 1)`$, size-1 `0x1 -> 0x96e1` [exact size `5`] vs. `0x8 -> 0x9578` [exact size `6`] among `37,808` size $\le 5$ 4-input tables.) $\square$

---

### 5.3–5.4 Care-Domain Signature $`\Psi_1`$, Masked-Fibre Partial-MCSP Dichotomy, & $\rho = 3$ Two-Wire Cut

- **$`\Psi_1(S, h)`$ & Masked-Fibre Theorems 5.4A–D, Note 5.4E:** 1-step care-domain inversion resolves hypergraph collisions (`0x34`, `0x3e`); Zero-Completion Sandwich $`C(f^*) \le \min(C(f_0), C(f_1)) \le \min J + 1 \le C(f^*) + C(G) + 1`$; Guard-Deletion Exactness at $C(G) = 1$; $n = 3$ census (`5,796` partial fns: `576` early-mixing cheats like `0x0912`, `48/400` distortion at $C(G) = 4$ like `0x6b/0x6a`); VC collapse ($`P_3`$ vs. $`K_3`$); and $\rho = 3$ two-wire cut witness `0x70000888` (canonical 2-bit quotient costs $\ge 6$ vs. $5$).

---

[← Part Ib (§3.7–§3.9)](./Part_Ib_Shannon_SharpR0_and_Counting.md) · [Next: Parts IV–V & Appendix A →](./Parts_IV_to_V_Levin_Barriers_and_Appendix.md)
