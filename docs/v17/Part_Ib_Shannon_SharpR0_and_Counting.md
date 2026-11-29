# Version 17 Monograph — Part Ib (§3.7–§3.9): Shannon-Scale Expanders, Sharp Finite Rₜ Boundary, & Mechanized Counting

This document records the historical Version 17 milestone. [Current master](../monograph/README.md) · [Current verification ledger](../monograph/verification.md)

> [!IMPORTANT]
> **Archived notes — read together with [Scope & Errata](../README.md#scope--errata).** Only statements that name a Lean theorem are machine-checked, and only exactly as stated in Lean. All other claims here are unverified prose.

[← Part Ia (§3.1–§3.6)](./Part_Ia_Algorithmic_and_Affine_Bounds.md) · [Master Overview](../MCSP_Compressed_Fourier_Dictionary_Lifting_Roadmap_v17_Master.md) · [Next: Parts II–III (§4–§5) →](./Parts_II_to_III_Lifting_and_Embeddings.md)

---

### 3.7 Theorems II, II-B, II-C, II-D, II-E, Lemma II-E1, & Theorems II-F, II-G, II-G2: MFSP, Entropy Synthesis, Cube-Edge Crossings, Shared-Prefix Interface Synthesis, & Expander Obstruction

- **Theorems II & II-B (MFSP & $`k`$-Shared MCSP):** Unrestricted $`B_2`$/De Morgan MFSP runs in deterministic $2^{(1 - \varepsilon) N}$; $`k`$-shared $`B_2`$ MCSP runs in $2^{(1 - \Omega(1/k^2)) N}$ for $k = o(\sqrt{\log n})$ via Centroid + $`2^{k+1} N`$-bit OV + Chan–Williams (SODA 2016) (`222/222` 4-input MFSP & `0x0661` verified). $\square$
- **Theorem II-C (Separator-to-OV Dimension Lower Bound):** Any universal nonnegative-coordinate encoding detecting compatibility of $`O(p)`$-gate inner circuits and $`p`$-bit assignments via $`\langle u_A, v_a \rangle = 0`$ requires $D \ge 2^p$. $\square$
- **Theorem II-D (Local Cofactor-Entropy Synthesis):** Uniform $\mathrm{poly}(N)$ block-multinomial + constructive Shannon–Lupanov compiler builds $`C_{B_2}(f) \le (H_2(P)/b + o_r(1)) N / n`$ (`65,536/65,536` 4-input checks), giving $\mathrm{poly}(N)$ YES witnesses near Shannon scale and exact decision in **$`2^{(\rho + o(1)) N} \mathrm{poly}(N)`$** whenever $`H_2(P)/b \le \rho \lt 1`$, for **every circuit topology**. $\square$
- **Theorem II-E (Polynomial Normalization Mask & $2^{N/2 - o(N)}$ Subclass):** $`d`$-wise independent $`\mathbb F_{2^n}`$-polynomial masking + Knuth prefix balancing transforms any $f$ at the **same arity** into a triply promised $g = f \oplus h$ ($`|C(g) - C(f)| \le B_n = O(n^3 \log n), \log |\mathcal M_n| = O(n^2 \log n)`$) in $2^{O(n^2 \log n)}$ time ($\mathrm{poly}(N)$ for fixed $R$), yielding $\ge 2^{N/2 - o(N)}$ triply promised targets decidable (with YES witnesses) in **$`2^{(1/2 + o(1)) N}`$** time. $\square$
- **Lemma II-E1 (Explicit Balanced Inverse-Trace Background):** $`B(x) := \mathrm{Tr}_{\mathbb F_{2^m}/\mathbb F_2}(x^{-1})`$ ($0^{-1} = 0$) is balanced, has deterministic $\mathrm{poly}(Q)$ Itoh–Tsujii circuit size $O(m^2 \log m)$, and satisfies $`|P_B(w) - 2^{-b}| = O(b^2 / \sqrt{Q})`$ in every $`r`$-chart via Bombieri's rational character-sum estimate (`41,752` dim-4 affine Fourier identities; dim-6 max $|\mathrm{Walsh}|$ `16, 32, 32`). $\square$
- **Theorem II-F (Adjacent Cube-Edge Shannon Crossing Pairs):** At $s = \lfloor N / n \rfloor$, for any prescribed cube edge and fixed $0 \lt \eta \lt 1$, there exist **$`2^{(1 - o(1)) N}`$** triply promised YES/NO pairs $`(F_-, F_+)`$ differing only on that edge with $`s - n + 2 \le C(F_-) \le s \lt C(F_+) \le s + n - 1`$, where **every** circuit of $\le T = s + 2n$ gates (hence every optimum!) has gate-graph treewidth $\gt \lfloor T^{1 - \eta} \rfloor$ and planar edge-deletion distance $\gt \lfloor (1 - \eta) T \rfloor$ (proved via $B$ on a $`2^{-l}`$-block + random permutation on $D$, balanced swap-path martingales, regular swap-distance kernels, Theorem I-v5B + I-v6 radius $(n+1)$ exclusions, and cube-path swap refinements; `128` 3-input crossings, `70` kernel regularity, `1,960` realizations verified; full graph expansion is stronger than these two graph bounds). $\square$

#### Theorem II-G (Uniform Shared-Prefix + Constant-Interface $h$ Witness Synthesizer)
**Let $q = O(\log s)$, $N = 2^q$, fix $0 \lt \delta \lt 1/2$ and a constant integer $h \ge 1$, and assume $N \le K s \log s$ (fixed $K$). Suppose a witness of size $\le s$ partitions in topological order into:**
- an arbitrary **shared prefix** of $k$ gates supplying all its outputs to both later groups;
- a **middle group** of $a \ge \delta s$ gates reading primaries and prefix, with at most $h$ designated signals read by the final group; and
- a **final group** of $b \ge \delta s$ gates ($k + a + b \le s$) computing $f$ from primaries, prefix, and those $\le h$ signals (no treewidth or sharing bound inside any group!).

*Then a uniform deterministic algorithm finds such a witness whenever one exists (and rejects every unrestricted NO instance) in time*
```math
2^{(1 - \varepsilon_{\delta, h, K}) s \log s} \mathrm{poly}(N), \qquad \varepsilon_{\delta, h, K} \gt 0
```
(yielding a fixed exponential saving **$`2^{(1 - \varepsilon) N}`$** at Shannon scale $s = \lfloor N / q \rfloor$, even when $`C(f) = s`$). Moreover, for $h = 1$ and arbitrary $q = O(\log s)$ (including **$`N \gg s \log s`$**), if a witness suffix leaves at most $\lambda s \log s$ "free" rows where $`B_0(x) = B_1(x) = f(x)`$ ($0 \le \lambda \lt \delta$), dictionary lookup finds the witness in time **$`2^{(1 - \delta + \lambda) s \log s + O(s)} \mathrm{poly}(N)`$**.

*Complete Proof.*
1. **Level-by-Level Sorted-Multiset Enumeration:** Guess $(k, a, b)$. Partition a $`g`$-gate group by exact depth into levels $`g_1, \dots, g_r`$ ($`g_0`$ available inputs). Each gate at level $i$ picks one predecessor from level $i - 1$ ($`g_{i-1}`$ choices), a second predecessor from $\le q + s + O(1)$ choices, and an operation — at most $`c g_{i-1} (q + s + 2)`$ triples. Choosing a sorted multiset of size $`g_i`$ yields at most $`[e(1 + c g_{i-1}(q + s + 2) / g_i)]^{g_i} \le (e(q + s + 2))^{g_i} \exp(c g_{i-1})`$ choices per level; multiplying across levels ($`\sum g_{i-1} \le g_0 + g`$) and compositions ($2^g$) bounds prefix enumeration by $2^{k \log(q + k + 2) + O(k + q)}$ and, for each fixed prefix, bounds the independent middle ($a$) and final ($b$) lists (plus $O(h \log(s + q))$ bits naming $\le h$ interface signals) by $2^{a \log s + O(s)}$ and $2^{b \log s + O(s)}$.
2. **Deterministic OV Matching (Chan–Williams, SODA 2016):** For each fixed prefix, write $`A(x) \in \{0, 1\}^h`$ for the middle group's interface signals and $B(x, z)$ for the final group. Form $`2^h N`$-dimensional binary vectors $`U_A(x, z) := [z = A(x)]`$ and $`V_B(x, z) := [B(x, z) \neq f(x)]`$: $`\langle U_A, V_B \rangle = 0 \iff B(x, A(x)) \equiv f(x)`$! Set $`m_0 := \min(a, b) \ge \delta s`$ and block size $`M := 2^{m_0 \log s + O(s)}`$, splitting the longer list into $\le 2^{|a - b| \log s + O(s)}$ blocks. Since $`D = 2^h N \le 2^h K s \log s = O_{\delta, h, K}(\log M)`$, deterministic Chan–Williams OV counts bichromatic orthogonal pairs per block in $M^{2 - \eta}$ time ($\eta \gt 0$) and recovers the witness pair by repeated bisection, yielding total exponent $`(k + |a - b| + (2 - \eta) m_0) \log s + O(s) \le (1 - \eta \delta) s \log s + O(s)`$.
3. **One-Signal Large-Table Lookup ($h = 1$, $N \gg s \log s$):** Store middle-group tables in a sorted dictionary. For each suffix, discard if $`B_0(x) = B_1(x) \neq f(x)`$ on any row; rows with $`B_0(x) \neq B_1(x)`$ fix $A(x)$ uniquely; enumerate all $\le 2^{\lambda s \log s}$ completions on the remaining $\le \lambda s \log s$ free rows and query the dictionary, giving exponent $(k + \max(a, b + \lambda s)) \log s + O(s) \le (1 - \delta + \lambda) s \log s + O(s)$. (Verified on 3-input shared-parity circuits across `663,552` $h=1$ and `3,440,640` $h=2$ target tests.) $\blacksquare$

#### Theorem II-G2 (Bounded-Degree Expander Gate-Graph $`\Omega_\delta(s)`$-Interface Obstruction)
For every fixed $\delta \gt 0$, there exist bounded-degree (indegree $\le 2$, live) expander gate graphs on even $s$ vertices with positive edge expansion $`h_0 = 1/100`$ for which **every** topological split into prefix $k$, middle $a \ge \delta s$, and final $b \ge \delta s$ requires **$`\Omega_\delta(s)`$** designated interface signals from the middle group to the final group.

*Complete Proof.* Take a directed path $1 \to 2 \to \dots \to s$ plus a uniformly random perfect matching oriented forward (coalescing duplicate edges; unused pins read primaries; gate $s$ is output). The path keeps every gate live and fixes the **unique** topological order $1, \dots, s$, so every split with $a, b \ge \delta s$ places middle and final on disjoint intervals $A, B$ of sizes $\ge \delta s$. Matching edges between $A$ and $B$ have distinct sources in $A$ and mean $|A||B|/(s - 1) \ge \delta^2 s$; a permutation-exposure martingale (transposition changes cross-count by $\le 2$) + Azuma bounds falling below $\frac{1}{2}\delta^2 s$ by $`\exp(-\Omega_\delta(s))`$, beating the $O(s^2)$ interval pairs. For edge expansion $`h_0 = 1/100`$: any set $S$ of size $j \le s/2$ with $`\lt h_0 j`$ boundary edges has $`\lt h_0 j`$ path-boundary switches ($`\le 2 \sum_{i \le h_0 j} \binom{s-1}{i} \le 2(e s / (h_0 j))^{h_0 j}`$ candidates) and, after deleting $`\le h_0 j`$ unmatched vertices ($`\le 2^{H_2(h_0) j}`$ choices), an internally matched subset of size $`w \ge (1 - h_0) j`$ (prob $`\le (j/s)^{w/2}`$), yielding union-bound contribution at size $j$ at most $`2 [2^{H_2(h_0)} (e / h_0)^{h_0} (j / s)^{(1 - 3 h_0)/2}]^j`$ (whose bracket is $o(1)$ for $j \le \sqrt{s}$ and $\le 0.799 \lt 1$ for $j \le s/2$). *(Note: this is a circuit-diagram barrier; whether every high-entropy function admits a different, favorable witness remains open.)* $\blacksquare$

---

### 3.8 NEW (Version 17) — Sharp Finite $`R_0`$ Boundary, v16 Reconciliation, $3n - 8$ Structural Ceiling, & Kernel-Verified 7-Input Witness (Theorems I-v9A, I-v9B, I-v9C)

> [!CAUTION]
> **v16 $\to$ v17 Precision Erratum & Reconciliation (`CoordPairRich` vs. Full Affine $`R_0`$):**\
> During Lean 4 formalization of Theorem I-v8A, a subtle distinction emerged in Version 16's empirical certificate remarks (§1.3, §2.1 `#13`, §3.6): Version 16 reported `3,248` "$`R_0`$-passing" 4-input tables (disjoint from all `37,808` size $\le 5$ tables) and `194 / 4,096` sampled 5-input tables (including `0x54c7d865`). Direct re-verification confirms that **those exact counts measure the weaker coordinate-axis condition $`\mathrm{CoordPairRich}(f)`$** (testing only standard basis pairs $`(e_i, e_j)`$, which already suffices for `starting_bound` $C(f) \ge 2m - 2$ — hence `3,248` really are disjoint from size $\le 5$, and `0x54c7d865` really has $C \ge 8$). By contrast, **full affine-invariant $`R_0(f)`$** — which quantifies over *all* linearly independent direction pairs $(u, v)$ in $`\mathbb F_2^n`$ and is required by Theorem I-v8A's inductive step — is **unconditionally unsatisfiable for all $`n \in \{2, 3, 4, 5\}`$** (`0x54c7d865` fails full $`R_0`$ on `6` odd-weight and `252` parity ordered pairs)! The finite exclusions cover arities two through five. The seven-input witness satisfies full $`R_0`$. Existence at six inputs remains open.

#### Theorem I-v9A (Complete Finite Impossibility of Full Affine $`R_0`$ for $2 \le n \le 5$ — LEAN 4 VERIFIED)
Let $n \ge 2$ and $M := 2^{n - 1}$. If every integer $`k \in \{0, 1, \dots, M\}`$ satisfies
```math
b(k) \cdot (M - k + b(k)) \;\lt \; M - 1, \qquad\text{where } b(k) := \left\lfloor \frac{k(k - 1)}{2(2^n - 1)} \right\rfloor,
```
then **no** Boolean function $`f : \mathbb F_2^n \to \{0, 1\}`$ satisfies full affine $`R_0(f)`$. In particular, every Boolean function on $`n \in \{2, 3, 4, 5\}`$ inputs fails $`R_0(f)`$. *(Lean 4: `McspLean/FiniteR0Impossibility.lean` `no_R0_of_pigeonhole_bound`, `no_four_input_R0`, `no_five_input_R0`; `McspLean/SharpR0Boundary.lean` `no_two_input_R0`, `no_three_input_R0`, `no_R0_le_five`.)*

*Complete Proof.*
1. **Complement Symmetry:** Complementing $f \mapsto \neg f$ leaves both `isOddWeight` and `isParity` unchanged (`R_t_zero_compl`), so WLOG assume Hamming weight $k := |f^{-1}(1)| \le M = 2^{n - 1}$.
2. **Double-Counting Ordered 1-Pairs by Difference Vector:** For each nonzero $`w \in \mathbb F_2^n \setminus \{0\}`$, define
   $`\displaystyle A(w) := \{x \in \mathbb F_2^n : f(x) = f(x \oplus w) = 0\}, \qquad B(w) := \{x \in \mathbb F_2^n : f(x) = f(x \oplus w) = 1\}.`$
   Since $x \mapsto x \oplus w$ is a fixed-point-free involution preserving both $A(w)$ and $B(w)$, $`|B(w)| = 2 b_w`$ is even. Counting all $k(k - 1)$ ordered pairs $(x, y)$ of distinct points in $f^{-1}(1)$ grouped by $`w = x \oplus y \in \mathbb F_2^n \setminus \{0\}`$ gives $`\sum_{w \neq 0} |B(w)| = k(k - 1)`$. By pigeonhole, some nonzero $`w^*`$ satisfies
   $`\displaystyle (2^n - 1) \cdot |B(w^*)| \;\le\; k(k - 1) \implies b := \frac{|B(w^*)|}{2} \;\le\; \left\lfloor \frac{k(k - 1)}{2(2^n - 1)} \right\rfloor = b(k).`$
   Moreover, partitioning $`\mathbb F_2^n`$ by $`(f(x), f(x \oplus w^*))`$ shows $`|A(w^*)| - |B(w^*)| = 2^n - 2k = 2(M - k)`$, hence $`|A(w^*)| = 2(M - k + b)`$.
3. **Every Remaining Direction $`u \notin \{0, w^*\}`$ Must Hit $`A(w^*) \oplus B(w^*)`$ Twice:** Fix any $`u \in \mathbb F_2^n \setminus \{0, w^*\}`$. Then $u$ and $`u \oplus w^*`$ are linearly independent! Extending $`(u, u \oplus w^*)`$ to an invertible linear basis of $`\mathbb F_2^n`$ (`exists_parity_square_of_R0`), $`R_0(f)`$ guarantees a parity square with directions $`(u, u \oplus w^*)`$ — i.e., some $`x \in \mathbb F_2^n`$ where $`\{f(x), f(x \oplus w^*)\}`$ and $`\{f(x \oplus u), f(x \oplus u \oplus w^*)\}`$ are opposite constant pairs $`\{0, 0\}`$ and $`\{1, 1\}`$. Thus there exist $`a \in A(w^*)`$ and $`y \in B(w^*)`$ with $a \oplus y = u$, and shifting both by $`w^*`$ yields a **second distinct pair** $`(a \oplus w^*, y \oplus w^*) \in A(w^*) \times B(w^*)`$ with the same XOR $u$.
4. **Volume Contradiction:** Summing disjoint fibers over all $2^n - 2$ targets $`u \in \mathbb F_2^n \setminus \{0, w^*\}`$ gives
   $`\displaystyle 2(2^n - 2) \;\le\; |A(w^*)| \cdot |B(w^*)| \;=\; 4 b (M - k + b) \;\iff\; M - 1 \;\le\; b (M - k + b) \;\le\; b(k)(M - k + b(k)),`$
   contradicting the hypothesis! Evaluating $`\max_{0 \le k \le M} b(k)(M - k + b(k))`$ vs. $M - 1$ gives:

| $n$ | $M = 2^{n-1}$ | $`\max_{0 \le k \le M} b(k)(M - k + b(k))`$ | Required $M - 1$ | Full $`R_0`$ Status |
|---:|---:|---:|---:|---|
| 2 | 2 | `0` | `1` | **IMPOSSIBLE** (`no_two_input_R0`) |
| 3 | 4 | `0` | `3` | **IMPOSSIBLE** (`no_three_input_R0`) |
| 4 | 8 | `3` | `7` | **IMPOSSIBLE** (`no_four_input_R0`) |
| 5 | 16 | `12` | `15` | **IMPOSSIBLE** (`no_five_input_R0`) |
| 6 | 32 | `60` | `31` | Pigeonhole crosses (onset open; see Theorem I-v9C) |
| 7 | 64 | `247` | `63` | **SATISFIABLE** (`witness7_R0`, weight `60`) |

$\blacksquare$

#### Theorem I-v9B (Exact Structural Ceiling of $`R_t`$: $t + 6 \le n$ & $3n - 8$ Cap — LEAN 4 VERIFIED)
For every $n \ge 2$, every $t \ge 0$, and every $`f : \mathbb F_2^n \to \{0, 1\}`$, if $`R_t(f)`$ holds then necessarily
```math
t + 6 \;\le\; n.
```
*Consequently:*
1. Every non-vacuous application of Theorem I-v8A ($`C_{B_2}(f) \ge 2n + t - 2`$) is capped at **$`3n - 8`$** (sharpening the formal parameter ceiling $3n - 4$ from $n - t \ge 2$).
2. The slope-two rejection certificate $`R_3(f)`$ is **vacuously false** for all $`n \in \{5, 6, 7, 8\}`$ and can first become non-vacuous only at $n \ge 9$ (or $n \ge 10$ if $n = 6$ is also $`R_0`$-empty).

*Complete Proof.* Suppose for contradiction that $`R_t(f)`$ holds with $n \lt t + 6$. Set $m := \max(2, n - t)$; then $2 \le m \le 5$, $n - t \le m \le n$. Consider the standard prefix affine embedding $`\iota : \mathbb F_2^m \hookrightarrow \mathbb F_2^n`$ (`stdPrefixEmb`) padding the trailing $n - m$ coordinates with $0$. For any $m' \ge m$ and any injective affine embedding $`\varphi : \mathbb F_2^{m'} \hookrightarrow \mathbb F_2^m`$, the composition $`\iota \circ \varphi : \mathbb F_2^{m'} \hookrightarrow \mathbb F_2^n`$ is an injective affine embedding with $n - t \le m \le m'$, so $`R_t(f)`$ yields $\mathrm{CoordPairRich}((f \circ \iota) \circ \varphi)$. Thus $`f \circ \iota : \mathbb F_2^m \to \{0, 1\}`$ satisfies $`R_0`$, contradicting Theorem I-v9A (`no_R0_le_five`) since $2 \le m \le 5$. *(Lean 4: `McspLean/SharpR0Boundary.lean` `R_t_requires_six_remaining`.)* $\blacksquare$

#### Theorem I-v9C (Explicit Kernel-Verified 7-Input $`R_0`$ Witness & $n = 6$ Empirical Frontier — LEAN 4 VERIFIED)
1. **Finite square characterization.** A Boolean function $f$ on $`\mathbb F_2^n`$ satisfies $`R_0(f)`$ exactly when every ordered independent pair $`(v_0,v_1)`$ admits both an odd-weight square and a parity square with that coordinate order. Lean’s `R_t_zero_of_all_squares` proves sufficiency. For necessity, extend $`(v_0,v_1)`$ to a basis. Its linear change of coordinates is an invertible affine chart, so $`R_0`$ gives both witnesses for the first two coordinate directions. Mapping them back gives the required squares.
2. **Explicit Machine-Verified $n = 7$ Witness (`witness7_R0`, `witness7_sizeGe_12`):** The 128-bit weight-60 Boolean function `witness7` on $n = 7$ inputs with hex truth table
   $`\displaystyle T(\mathrm{witness7}) \;=\; \texttt{0xbd99508175a1f015cb63da49654984f4}`$
   (16-byte LE SHA-256 `e87911138038b9d13a436db5140797e2f20f2b788c61f9903c0ed1cde26ad94f`) satisfies full affine $`R_0(\mathrm{witness7})`$ across all $127 \times 126 = 16,002$ ordered independent direction pairs, and hence unconditionally requires
   $`\displaystyle C_{B_2}(\mathrm{witness7}) \;\ge\; 12.`$
   *(Verified directly in the Lean 4 kernel via `decide` on the depth-7 binary-tree short-circuiting verifier `checkR0Fast`, with soundness formally proved in `R_t_zero_of_checkR0Fast` — zero `native_decide`, zero external oracle!)*
3. **Open six-input case.** The preceding theorems place the first $`R_0`$ witness among arities $n\ge2$ at six or seven inputs. The six-input searches included power functions over $`\mathbb F_{2^6}`$, specified bent-function classes and heuristic optimization over general tables. The checked weight-27 table `0xa714e2e24dd48822` has odd-weight deficit zero and parity deficit 12 among 1,953 unordered pairs. Thus the minimum parity deficit is at most 12. Its value and the existence of a six-input $`R_0`$ function remain open. [Lean witness](../../McspLean/FiniteWitness.lean)

*Proof Sketch of (1)–(2).* For (1), any injective affine map $`\varphi : \mathbb F_2^m \hookrightarrow \mathbb F_2^n`$ with $m \ge n$ is surjective by pigeonhole (`affineEmb_surj_of_ge`), so pulling back any square $`(x, x \oplus v_1, x \oplus v_0, x \oplus v_0 \oplus v_1)`$ along $`v_0 = \varphi(0) \oplus \varphi(e_i)`$, $`v_1 = \varphi(0) \oplus \varphi(e_j)`$ preserves both `isOddWeight` and `isParity` up to row/column flips. For (2), setting $`w = v_0 \oplus v_1`$ and canonicalizing $`u = \min(v_0, v_1)`$ so $u \lt u \oplus w$, `checkR0Fast` collects the half-sets $`A_w = \{x \lt x \oplus w : f(x) = f(x \oplus w) = 0\}`$ and $`C_w = \{x \lt x \oplus w : f(x) \neq f(x \oplus w)\}`$ via depth-7 binary recursion (`collectPow2`) and verifies for each canonical $u$ that $`\exists a \in A_w`$ with $f(a \oplus u) = f(a \oplus u \oplus w) = 1$ (parity square) and $`\exists c \in C_w`$ with $f(c \oplus u) = f(c \oplus u \oplus w)$ (odd-weight square). Kernel evaluation confirms `checkR0Fast 7 witness7Mask = true`, yielding `witness7_R0`, and Theorem I-v8A at $t = 0, n = 7$ yields $`C_{B_2}(\mathrm{witness7}) \ge 2 \cdot 7 + 0 - 2 = 12`$. $\blacksquare$

---

### 3.9 NEW (Version 17) — Mechanized $`B_2`$ Circuit Counting, Explicit Exponential Shannon Lower Bound, & Verified Exact MCSP Decider (Theorems I-v10A, I-v10B)

#### Theorem I-v10A (Exact $`B_2`$ Circuit Enumeration & Explicit Exponential Shannon Lower Bound — LEAN 4 VERIFIED)
**Let $\mathrm{circuitCountBound}(q, s) := (s + 1) \cdot 2(q + s + 1) \cdot (16(q + s)^2)^s$. Then:**
1. **YES-Set Cardinality Bound (`card_sizeLe_funcs_le`):** Every duplicate-free list of $`q`$-input Boolean functions computable by $`B_2`$ circuits of size $\le s$ has length at most $\mathrm{circuitCountBound}(q, s)$.
2. **Clean Power-of-Two Bound (`circuitCountBound_le_pow2`):** Whenever $q + s + 1 \le 2^q$,
   $`\displaystyle \mathrm{circuitCountBound}(q, s) \;\le\; 2^{(2q + 4)s + 2q + 1}.`$
3. **Explicit Exponential Shannon Lower Bound (`shannon_exponential_lb`):** For every $q \ge 6$, there exists a $`q`$-input Boolean function $`f : \mathbb F_2^q \to \{0, 1\}`$ requiring
   $`\displaystyle C_{B_2}(f) \;\ge\; \left\lfloor \frac{2^q}{4q} \right\rfloor + 1.`$

*Complete Proof.* At gate index $k \lt g$, there are $16$ choices for `Op2` and $(q + k)^2$ ordered wire-operand pairs in `Fin (q + k)`, giving `16 * (q + k)^2` distinct gates; the output wire reference has $2 + 2(q + g) = 2(q + g + 1)$ choices (2 constants + $q + g$ wires with 2 output polarities). Product over $k = 0, \dots, g - 1$ and summation over $`g \in \{0, \dots, s\}`$ is bounded by $\mathrm{circuitCountBound}(q, s)$. By the covering pigeonhole lemma (`nodup_length_le_of_cover`), any duplicate-free list of size $\le s$ functions has length $\le \mathrm{circuitCountBound}(q, s)$. When $q + s + 1 \le 2^q$, we have $s + 1 \le 2^q$, $2(q + s + 1) \le 2^{q + 1}$, and $16(q + s)^2 \le 2^{2q + 4}$, giving (2). For $q \ge 6$ and $s := \lfloor 2^q / (4q) \rfloor$, induction confirms $8q + 8 \lt 2^q$ (`linear_lt_pow2`), so $q + s + 1 \le 2^q$ and $(2q + 4)s + 2q + 1 \le 3qs + 2q + 1 \le \frac{3}{4} 2^q + 2q + 1 \lt 2^q$, yielding $\mathrm{circuitCountBound}(q, s) \lt 2^{2^q} = |\mathrm{allBoolFuns}(q)|$, which proves (3) by contradiction (`shannon_hard_function_exists`). *(Lean 4: `McspLean/CircuitCounting.lean`.)* $\blacksquare$

#### Theorem I-v10B (Formally Verified Computable Exact Total $`B_2`$-MCSP Decider — LEAN 4 VERIFIED)
*The computable Boolean procedure `decideMCSP q s f := (allCircuitsLe q s).any (fun p => circuitMatches p.2 f)` satisfies*
```math
\mathrm{decideMCSP}\; q\; s\; f = \mathrm{true} \;\iff\; C_{B_2}(f) \le s
```
for all $q, s \in \mathbb N$ and every $`f : \mathbb F_2^q \to \{0, 1\}`$, certifying an exhaustive deterministic search space of at most $\mathrm{circuitCountBound}(q, s)$ circuits (polynomial in $N = 2^q$ for $s = O(q / \log q)$ and quasipolynomial $N^{O(\log \log N)}$ for every linear threshold $s = c q$). *(Lean 4: `McspLean/CircuitCounting.lean` `decideMCSP_eq_true_iff`, constructive axioms `[propext, Quot.sound]` only.)* $\blacksquare$

---

[← Part Ia (§3.1–§3.6)](./Part_Ia_Algorithmic_and_Affine_Bounds.md) · [Next: Parts II–III (§4–§5) →](./Parts_II_to_III_Lifting_and_Embeddings.md)
