# Version 17 Monograph — Parts IV–V & Appendix A (§6–§7, App. A): Mechanized Barriers to Levin's Question & Open Frontier

This document records the historical Version 17 milestone. [Current master](../monograph/README.md) · [Current verification ledger](../monograph/verification.md)

> [!IMPORTANT]
> **Archived notes — read together with [Scope & Errata](../README.md#scope--errata).** Only statements that name a Lean theorem are machine-checked, and only exactly as stated in Lean. All other claims here, including every complexity-class interpretation, are unverified prose.

[← Parts II–III (§4–§5)](./Parts_II_to_III_Lifting_and_Embeddings.md) · [Master Overview](../MCSP_Compressed_Fourier_Dictionary_Lifting_Roadmap_v17_Master.md)

---

## 6. Part IV — Simultaneous-Verification Refutation, Hardness Transfers, ETH/Compression Thresholds, & Mechanized Barriers to Levin's Question

### 6.1–6.2 Theorem 6.1: Spider-Tree Linear Bijection Refutation ($`C_{B_2}(V_B) \neq J_{B_2}(B) + 2m - 1`$)

**Theorem 6.1.** Odd $`t`$-arm spider trees violate the guard-read-once verifier equality by $(1 - o(1)) n$ unconditionally; minimal explicit witness at $n = 6$ (`arms = (2,2,1)`: 18-gate $`V_{B_6}`$ vs. $\ge 19$, verified on `4,096` rows; scaling verified to $n = 226$). $\square$

---

### 6.3 Theorems 6.2, Corollary 6.2B, Theorems 6.3, 6.3B, & 6.4: Hardness Transfers, ETH Thresholds, & Dell–van Melkebeek Compression

To situate Version 17's new mechanized barriers within the broader complexity-theoretic literature on Levin's 50-year question (Kabanets–Cai STOC 2000; Dell–van Melkebeek JACM 2014; Murray–Williams CCC 2015 / ToC 2017; Hitchcock–Pavan FSTTCS 2015; Hirahara–Watanabe CCC 2016; Saks–Santhanam CCC 2020; Hirahara FOCS 2022; Ilango FOCS 2023 / SICOMP 2026; Mazor–Pass 2024/2025; Hirahara–Ilango FOCS 2025; Goldberg–Juvekar–Kabanets 2026), we retain Version 16's core transfer and threshold results verbatim before presenting the complete Version 17 Lean-verified barrier suite in §§6.4–6.6:

1. **ILO (CCC 2020) Output-Length Wall:** Literal equality verifier $`V_g`$ has length $\ge m \cdot 2^{\Omega(m)}$ w.h.p.
2. **Theorem 6.2 & Corollary 6.2B (HI 2025 Transfer to Unrestricted & Triply Promised Exact $`B_2`$ MCSP):** Under Hirahara–Ilango (FOCS 2025, Theorem V.7: subexponential NIWIs, $\mathrm{coNP} \not\subseteq \mathrm{i.o.NSIZE}(2^{n^\epsilon})$, $`\mathrm{P}^{\mathrm{NP}}/\mathrm{poly} \not\subseteq \mathrm{i.o.SIZE}(\delta 2^n / n)`$), exact single-output $`B_2`$ MCSP — **even restricted to balanced, period-free, strongly high-local-entropy tables** (via Theorem 5.2E, with direct $2^{\mathrm{poly}(q)}$ evaluation for $`S = O(B_m + 1)`$ since $`q = \mathrm{polylog}(v)`$) — is $`\mathsf{NP}`$-hard under deterministic quasipolynomial-time nonadaptive reductions. $\square$
3. **Theorems 6.3 & 6.3B (Unconditional & Conditional ETH Subsequence Threshold Obstructions):** Under ETH (+ IPZ Sparsification, 2001), any deterministic $`\mathrm{poly}(v)`$-time oracle reduction from **sparse** 3-SAT ($v$ variables) to explicit total MCSP ($`q = O(\log v)`$) must issue a query of threshold **$`s \ge c v / \log v`$** on an infinite subsequence of $v$ (obstructing short-table translations of Goldberg–Juvekar–Kabanets, ECCC TR26-091, 2026). Conditionally under **ETH + a $\mathrm{poly}(2^m)$ slope-two decider**, disposing of $s \ge U(q)$ as YES, brute-forcing $s \lt 2q$, and applying Theorem I-v7A on $2q \le s \lt U(q)$ lifts that mandatory subsequence threshold to **$`s \ge c v`$** and **$`2^q = \Omega(v \log v)`$**. $\square$
4. **Theorem 6.4 (Dell–van Melkebeek Compression Constraint on General $`d`$-CNF Many-One Reductions):**\
   Assume $\mathrm{coNP} \not\subseteq \mathrm{NP/poly}$. For any fixed $d \ge 3$ and any deterministic polynomial-time many-one reduction from **general** $`d`$-CNF satisfiability on $v$ variables to explicit total MCSP, let $L$ be the output truth-table length and $w := \min(\mathrm{wt}(f), L - \mathrm{wt}(f))$ its minority weight. Then for every fixed $\varepsilon \gt 0$, no uniform bound of the form
   $`\displaystyle \log_2 \binom{L}{w} + O(\log v) \;=\; O(v^{d - \varepsilon})`$
   *can hold on its outputs.*  
   *Proof.* Deduplicate repeated clauses and tautologies so source length is $O(v^d) = \mathrm{poly}(v)$ and $L = \mathrm{poly}(v)$. In an oracle communication protocol (Dell–van Melkebeek, JACM 2014), the polynomial-time sender runs the reduction, clips the threshold at a direct DNF upper bound $O((1 + \log L) L)$, and sends $(L, w, \text{polarity bit}, s)$ in $O(\log v)$ bits plus the combinatorial rank of the minority support among all $\binom{L}{w}$ subsets in $`\lceil \log_2 \binom{L}{w} \rceil`$ bits (computable in $\mathrm{poly}(v)$ time via integer binomial arithmetic). An unbounded receiver reconstructs the MCSP query and returns its truth value. A uniform bound $O(v^{d - \varepsilon})$ would yield a forbidden $`O(v^{d - \varepsilon})`$-bit protocol for $`d`$-CNF SAT, collapsing $\mathrm{coNP} \subseteq \mathrm{NP/poly}$. $\blacksquare$

---

### 6.4 NEW (Version 17) — Hamming-Lipschitz Bound, Balanced Size-1 UNSAT Clause-Table Refutation, & Constant-Gap One-Clause Sensitivity (Theorems 6.5A, 6.5B, 6.5C)

#### Theorem 6.5A (Exact Point-Toggle & Hamming-Distance Circuit-Size Lipschitz Bound — LEAN 4 VERIFIED)
**For every $q \ge 1$ and any two Boolean functions $`f, g : \{0, 1\}^q \to \{0, 1\}`$, flipping a single truth-table row $`a \in \{0, 1\}^q`$ increases $`B_2`$ circuit size by at most $q$:**
```math
C_{B_2}(f \oplus \mathbf 1_a) \;\le\; C_{B_2}(f) + q,
```
*and consequently*
```math
\bigl|C_{B_2}(f) - C_{B_2}(g)\bigr| \;\le\; q \cdot d_H(f, g),
```
where $`d_H(f, g) := |\{x \in \{0, 1\}^q : f(x) \neq g(x)\}|`$. *(Lean 4: `McspLean/LevinHardness.lean` `sizeLe_toggle`, `sizeLe_hamming`, `circuit_lipschitz_gap`.)*

*Complete Proof.* The exact point indicator $`\mathbf 1_a(x) = \bigwedge_{i=0}^{q-1} (x_i = a_i)`$ is computed by a chain of $q - 1$ $`B_2`$ gates (`pointIndicatorCircuit`, absorbing input negations into gate labels; for $q = 1$, a single literal wire uses $0$ gates). Appending one XOR gate between a size $s$ circuit for $f$ and $`\mathbf 1_a`$ computes $`f \oplus \mathbf 1_a`$ in at most $s + q$ gates (`sizeLe_toggle`). Iterating over the $`d_H(f, g)`$ coordinates where $f(x) \neq g(x)$ gives $`C_{B_2}(g) \le C_{B_2}(f) + q \cdot d_H(f, g)`$, and symmetry completes the bound. $\blacksquare$

#### Theorem 6.5B (Refutation of Direct Clause-Presence Table Soundness — LEAN 4 VERIFIED)
Consider a 3-SAT clause-presence encoding on $3k + 3$ inputs ($k \ge 1$), packing three variable-group addresses $`(a, b, c) \in (\{0, 1\}^k)^3`$ and a 3-bit sign vector $`\sigma \in \{0, 1\}^3`$, defined to be satisfiable (`ClauseTableSat f`) iff there exist three assignment functions $`A, B, D : \{0, 1\}^k \to \{0, 1\}`$ avoiding every present clause ($f(a, b, c, (A(a), B(b), D(c))) = 0$ for all $a, b, c$). Then for **every** $k \ge 1$, the explicit truth table
```math
f_k(a, b, c, \sigma) \;:=\; \sigma_0 \oplus b_0
```
*is simultaneously:*
1. ***Unsatisfiable*** (`badClauseTable_unsat`: $`\neg \mathrm{ClauseTableSat}(f_k)`$),
2. ***Exact block-balanced*** (`badClauseTable_block_balanced`: for every address triple $(a, b, c)$, exactly $4$ of the $8$ sign patterns $`\sigma \in \{0, 1\}^3`$ are present), and
3. **Of exact $`B_2`$ circuit complexity $`C_{B_2}(f_k) = 1`$** (`badClauseTable_sizeLe_one`, `badClauseTable_sizeGe_one`),

unconditionally refuting soundness of direct (even block-balanced) clause-presence encodings for every threshold $s \ge 1$ (`clause_table_soundness_refuted`).

*Complete Proof.* (1) Suppose $(A, B, D)$ satisfies $`f_k`$. Evaluating at $(a, b, c) = (0^k, 0^k, 0^k)$ requires $A(0^k) \oplus 0 = 0 \implies A(0^k) = 0$; evaluating at $`(a, b, c) = (0^k, e_0, 0^k)`$ (valid since $k \ge 1$) requires $A(0^k) \oplus 1 = 0 \implies A(0^k) = 1$, contradiction. (2) For fixed $(a, b, c)$, $`b_0`$ is constant and $`\sigma_0 \oplus b_0`$ takes value `true` on exactly half ($4$) of the $8$ vectors $`\sigma \in \{0, 1\}^3`$. (3) One XOR gate on inputs $`\sigma_0`$ and $`b_0`$ gives $`C(f_k) \le 1`$; flipping either input from $0^{3k+3}$ toggles $`f_k`$, ruling out all $`0`$-gate circuits and giving $`C(f_k) \ge 1`$. *(Lean 4: `McspLean/LevinHardness.lean`.)* $\blacksquare$

#### Theorem 6.5C (Unconditional Constant-Gap One-Clause Sensitivity Theorem — LEAN 4 VERIFIED)
Let $`R : \varphi \mapsto (f_\varphi, s_\varphi)`$ be any **constant-gap reduction** (ratio $p/r \gt 1$, with integers $0 \lt r \lt p$) from $`v`$-variable $`d`$-CNF SAT to $`q`$-input ($q \ge 1$) $`B_2`$-MCSP: $`C_{B_2}(f_\varphi) \le s_\varphi`$ on every SAT $\varphi$, and $`p \cdot s_\varphi \lt r \cdot C_{B_2}(f_\varphi)`$ on every UNSAT $\varphi$. Fix any satisfiable formula $`\varphi_0`$ and any $`d`$-tuple of variables $`\mathrm{vars} : [d] \to [v]`$. If every single-clause insertion $\varphi \mapsto \mathrm{cl} :: \varphi$ changes $`f_\varphi`$ in at most $h$ truth-table entries ($`d_H(f_\varphi, f_{\mathrm{cl} :: \varphi}) \le h`$) and changes $`s_\varphi`$ by at most $b$ ($`|s_\varphi - s_{\mathrm{cl} :: \varphi}| \le b`$), then
```math
(p - r) \cdot s_{\varphi_0} \;\lt \; r \cdot q \cdot h \;+\; \bigl(r + 2^d(p - r)\bigr) \cdot b.
```
In particular, for any fixed-threshold constant-gap reduction ($b = 0$), every satisfiable formula $`\varphi_0`$ forces
```math
h \;\gt \; \frac{(p - r) \cdot s_{\varphi_0}}{r \cdot q}.
```

*Complete Proof.* Consider the $`2^d`$-step insertion chain prepending all $2^d$ sign clauses $\mathrm{allSignClauses}(\mathrm{vars})$ one by one to $`\varphi_0`$. The starting formula $`\varphi_0`$ is SAT, while the ending formula $`\mathrm{allSignClauses}(\mathrm{vars}) \mathbin{+\!+} \varphi_0`$ is unconditionally UNSAT (`append_allSignClauses_unsat`: any assignment $\alpha$ falsifies the unique sign clause with polarities $`\neg \alpha(\mathrm{vars}_j)`$). Hence along the chain (formally by induction on the clause list) there exists a first transition step where $\varphi$ is SAT and $\mathrm{cl} :: \varphi$ is UNSAT, reached after at most $2^d - 1$ prior budget changes of size $\le b$. At that transition:
- Completeness gives $`C_{B_2}(f_\varphi) \le s_\varphi`$;
- Theorem 6.5A (`sizeLe_hamming`) gives $`C_{B_2}(f_{\mathrm{cl} :: \varphi}) \le s_\varphi + q h`$;
- Constant-gap soundness on UNSAT $\mathrm{cl} :: \varphi$ gives $`p \cdot s_{\mathrm{cl} :: \varphi} \lt r \cdot (s_\varphi + q h)`$.

Writing $`p \cdot s_{\mathrm{cl} :: \varphi} = (p - r) s_{\mathrm{cl} :: \varphi} + r \cdot s_{\mathrm{cl} :: \varphi}`$ and using $`s_\varphi \le s_{\mathrm{cl} :: \varphi} + b`$ gives $`(p - r) s_\varphi \lt r q h + (r + (p - r)) b`$; telescoping the $\le 2^d - 1$ earlier steps with $`s_{\text{prev}} \le s_{\text{next}} + b`$ adds at most $(2^d - 1)(p - r) b$, yielding $`(p - r) s_{\varphi_0} \lt r q h + (r + 2^d(p - r)) b`$. *(Lean 4: `McspLean/LevinHardness.lean` `constant_gap_one_clause_sensitivity`, `fixed_threshold_gap_sensitivity_corollary`.)* $\blacksquare$

---

### 6.5 NEW (Version 17) — Unconditional Impossibility of Local Reductions to Exact Total $`B_2`$-MCSP via Mechanized PPZ Coding (Theorems 6.6A, 6.6B, 6.6C)

Murray and Williams (CCC 2015 / ToC 2017) proved unconditionally that $\mathrm{PARITY}$ does not reduce to MCSP via local ($\mathrm{NC}^0$ or $`O(n^{1/2-\varepsilon})`$-time) reductions under suitable gap/parameter regimes, using the Paturi–Pudlák–Zane (PPZ) Satisfiability Coding Lemma. Version 17 gives a **100% self-contained, zero-dependency, zero-gap Lean 4 kernel formalization** (`McspLean/LocalReductionBarrier.lean`, 1,942 lines) proving an explicit closed-form **unconditional impossibility** directly against **Exact Total Single-Output $`B_2`$-MCSP** with zero approximation gap and zero unproven assumptions!

#### Theorem 6.6A (Mechanized Pure-`Nat` AM-GM & Paturi–Pudlák–Zane Coding Lemma — LEAN 4 VERIFIED)
1. **Discrete-Balancing AM-GM (`am_gm_nat`):** For every finite list of natural numbers $`a_1, \dots, a_m \in \mathbb N`$,
   $`\displaystyle m^m \prod_{i=1}^m a_i \;\le\; \left(\sum_{i=1}^m a_i\right)^m.`$
2. **Exact Binary Decision-Tree Forced-Bit Identity (`forcedCount_sum_eq`):** For any nonempty duplicate-free subset $`F \subseteq \{0, 1\}^n`$ and any permutation $\pi$ of $`\{0, \dots, n - 1\}`$, call coordinate $i$ **forced** for $x \in F$ along $\pi$ if every $y \in F$ agreeing with $x$ on all coordinates preceding $i$ in $\pi$ satisfies $`y_i = x_i`$; let $\mathrm{forced}(\pi, F, x)$ be the number of forced coordinates of $x$ along $\pi$. Then
   $`\displaystyle \sum_{x \in F} 2^{\mathrm{forced}(\pi, F, x)} \;=\; 2^n.`$
3. **PPZ Satisfiability Coding Lemma (`ppz_isolated_bound`):** Call $`F \subseteq \{0, 1\}^n`$ **$`d`$-locally isolated** ($d \ge 1$) if for every $x \in F$ and every coordinate $`i \in [n]`$, there exists a clause-witness set $`C_i(x) \subseteq [n]`$ of size $`|C_i(x)| \le d`$ with $`i \in C_i(x)`$ such that every $y \in F$ agreeing with $x$ on $`C_i(x) \setminus \{i\}`$ satisfies $`y_i = x_i`$. Then
   $`\displaystyle |F|^d \;\le\; 2^{n(d - 1)}.`$

*Complete Proof.*
1. **Pure-`Nat` AM-GM:** By strong induction on the discrete variance $`\sum_{i} a_i^2`$ (for fixed length $m$ and sum $`S = \sum a_i`$). If $`\max a_i - \min a_i \le 1`$, write $S = m q + r$ ($0 \le r \lt m$); then $`a_i`$ consists of $r$ copies of $q + 1$ and $m - r$ copies of $q$, and binomial expansion gives $(mq + r)^m \ge m^m (q+1)^r q^{m-r}$. Otherwise, pick $`a_u + 2 \le a_v`$ and replace $`(a_u, a_v)`$ by $`(a_u + 1, a_v - 1)`$: the sum $S$ is unchanged, the product strictly increases (since $`(a_u + 1)(a_v - 1) = a_u a_v + (a_v - a_u - 1) \gt a_u a_v`$), and $`\sum a_i^2`$ strictly decreases, closing the induction!
2. **Decision-Tree Identity:** Induction on the length of $\pi$. At the first coordinate $j = \pi(0)$, partition $`F = F_0 \sqcup F_1`$ by $`x_j \in \{0, 1\}`$. If both $`F_0, F_1`$ are nonempty, $j$ is unforced for every $x \in F$, so $`\sum_{x \in F} 2^{\mathrm{forced}(\pi, F, x)} = \sum_{F_0} 2^{\mathrm{forced}(\pi', F_0, x)} + \sum_{F_1} 2^{\mathrm{forced}(\pi', F_1, x)} = 2^{n-1} + 2^{n-1} = 2^n`$. If one side is empty (say $`F_1 = \emptyset`$), $j$ is forced for every $`x \in F = F_0`$, adding $+1$ to every exponent and multiplying the sum by $2$: $2 \cdot 2^{n-1} = 2^n$.
3. **PPZ Bound:** For fixed $x \in F$ and $`i \in [n]`$, consider the transposition symmetry group on the $\le d$ elements of $`C_i(x)`$: swapping the last-appearing element of $`C_i(x)`$ in $\pi$ with $i$ maps permutations where $i$ is not last to permutations where $i$ IS last (`perm_last_count_ge`), proving that $i$ appears last among $`C_i(x)`$ — and is therefore forced for $x$! — in at least $n! / d$ of all $n!$ permutations. Summing over all $`i \in [n]`$ and $x \in F$ gives
   $`\displaystyle n! \cdot n \cdot |F| \;\le\; d \sum_{\pi \in S_n} \sum_{x \in F} \mathrm{forced}(\pi, F, x).`$
   Meanwhile, applying (1) (`am_gm_nat`) to the $|F|$ numbers $2^{\mathrm{forced}(\pi, F, x)}$ for each fixed $\pi$ and substituting (2) (`forcedCount_sum_eq`) yields
   $`\displaystyle |F|^{|F|} \cdot 2^{\sum_{x \in F} \mathrm{forced}(\pi, F, x)} \;\le\; \left(\sum_{x \in F} 2^{\mathrm{forced}(\pi, F, x)}\right)^{|F|} \;=\; 2^{n |F|}.`$
   Taking the product over all $n!$ permutations gives $`|F|^{n! \cdot |F|} \cdot 2^{\sum_\pi \sum_x \mathrm{forced}(\pi, F, x)} \le 2^{n! \cdot n |F|}`$. Raising to the $`d`$-th power and substituting the lower bound on $`d \sum_\pi \sum_x \mathrm{forced}`$ gives
   $`\displaystyle |F|^{d \cdot n! \cdot |F|} \cdot 2^{n! \cdot n |F|} \;\le\; 2^{d \cdot n! \cdot n |F|} \implies |F|^{d \cdot n! \cdot |F|} \;\le\; 2^{(d - 1) n \cdot n! \cdot |F|}.`$
   Since $n! \cdot |F| \ge 1$ (trivially true when $F = \emptyset$), taking $`(n! \cdot |F|)`$-th roots via monotonicity of integer powers gives $|F|^d \le 2^{n(d - 1)}$. *(Lean 4: `McspLean/LocalReductionBarrier.lean`.)* $\blacksquare$

#### Theorem 6.6B (Unconditional $`d`$-Local $`\mathrm{PARITY}_n`$ Image Lower Bound & MCSP Barrier — LEAN 4 VERIFIED)
1. **Image Lower Bound (`d_local_parity_image_lb`):** Let $`R : \{0, 1\}^n \to \{0, 1\}^{2^q}`$ be a $`d`$-local map ($d \ge 1$, meaning every output bit $`R(x)_y`$ depends on at most $d$ input coordinates of $x$) that separates odd-parity inputs from even-parity inputs ($R(x) \neq R(z)$ whenever $`\mathrm{PARITY}_n(x) = 1`$ and $`\mathrm{PARITY}_n(z) = 0`$). Then the set $`Y := \{R(x) : \mathrm{PARITY}_n(x) = 1\}`$ of distinct YES outputs satisfies
   $`\displaystyle 2^{n - d} \;\le\; |Y|^d.`$
2. **$`\mathrm{PARITY}_n \to`$ Exact Total $`B_2`$-MCSP Local Barrier (`local_reduction_parity_to_mcsp_barrier`):** For any exact many-one reduction $`x \mapsto (f_x, s(x))`$ from $`\mathrm{PARITY}_n`$ to Exact Total $`B_2`$-MCSP ($q$ inputs) whose truth-table bits are $`d`$-local ($d \ge 1$), whose threshold $s(x)$ depends on at most $L$ coordinates ($L + 1 \le n$), and whose baseline all-zero output satisfies $`C_{B_2}(f_{0^n}) \le U`$, we must have
   $`\displaystyle 2^{n - L - d} \;\le\; \bigl(\mathrm{circuitCountBound}(q, U - 1)\bigr)^d.`$

*Complete Proof.*
1. For each fixed $y \in Y$, let $`F_y := \{x \in \{0, 1\}^n : \mathrm{PARITY}_n(x) = 1 \land R(x) = y\}`$. We claim $`F_y`$ is $`d`$-locally isolated: for any $`x \in F_y`$ and any coordinate $`i \in [n]`$, the neighbor $`x \oplus e_i`$ has even parity, so $`R(x \oplus e_i) \neq R(x) = y`$; pick an output coordinate $w$ where $`R(x \oplus e_i)_w \neq R(x)_w`$, and let $`C_i(x)`$ be the $`\le d`$-element dependency set of output bit $w$. Necessarily $`i \in C_i(x)`$ (otherwise $`R(x \oplus e_i)_w = R(x)_w`$). Moreover, if any $`z \in F_y`$ agreed with $x$ on $`C_i(x) \setminus \{i\}`$ while having $`z_i \neq x_i`$, then $z$ would agree with $`x \oplus e_i`$ on all of $`C_i(x)`$, forcing $`y_w = R(z)_w = R(x \oplus e_i)_w \neq R(x)_w = y_w`$, contradiction! Thus $`|F_y|^d \le 2^{n(d - 1)}`$ by Theorem 6.6A (`ppz_isolated_bound`). Since the $2^{n - 1}$ odd-parity inputs partition across the $|Y|$ fibers $`F_y`$,
   $`\displaystyle (2^{n - 1})^d \;=\; \left(\sum_{y \in Y} |F_y|\right)^d \;\le\; \left(|Y| \cdot \max_{y \in Y} |F_y|\right)^d \;\le\; |Y|^d \cdot 2^{n(d - 1)} \implies 2^{n - d} \;\le\; |Y|^d.`$
2. Fix the $\le L$ coordinates governing $s(x)$ to `false`; this restricts to an $`n'`$-cube ($n' \ge n - L \ge 1$) containing $0^n$ on which $`s(x) \equiv s_0`$ is constant, parity reduces to $`\mathrm{PARITY}_{n'}`$, and $`d`$-locality is preserved. Because $`\mathrm{PARITY}_n(0^n) = \mathrm{false}`$, soundness gives $`C_{B_2}(f_{0^n}) \gt s_0`$, while $`C_{B_2}(f_{0^n}) \le U`$ forces $`s_0 \le U - 1`$. Every YES output on the restricted $`n'`$-cube has $`C_{B_2} \le s_0 \le U - 1`$, so by Theorem I-v10A (`card_sizeLe_funcs_le`), $|Y| \le \mathrm{circuitCountBound}(q, U - 1)$. Applying (1) on $n' \ge n - L$ gives $2^{n - L - d} \le 2^{n' - d} \le |Y|^d \le \mathrm{circuitCountBound}(q, U - 1)^d$. $\blacksquare$

#### Theorem 6.6C (1-Local Tseitin Lift & Closed-Form Unconditional Impossibility of Local 3-SAT $\to$ Exact Total $`B_2`$-MCSP Reductions — LEAN 4 VERIFIED)
**Let $x \mapsto \mathrm{parityTo3SAT}(x)$ be the explicit 1-local Tseitin encoding mapping $`x \in \{0, 1\}^n`$ to the $`(n + 1)`$-variable, $`(2n + 2)`$-clause 3-CNF encoding $`z_0 = 0`$, $`z_n = 1`$, and $`z_{i+1} = z_i \oplus x_i`$ ($0 \le i \lt n$) via the two clauses $`(z_i = x_i \lor z_{i+1} \lor z_{i+1})`$ and $`(z_i = \neg x_i \lor \neg z_{i+1} \lor \neg z_{i+1})`$:**
```math
\mathrm{parityTo3SAT}(x) \in \mathrm{3\text{-}SAT} \;\iff\; \mathrm{PARITY}_n(x) = 1.
```
**Then for **every** exact many-one reduction $`\varphi \mapsto (f_\varphi, s(\varphi))`$ from $`(n + 1)`$-variable, $`(2n + 2)`$-clause `3-SAT` to $`q`$-input Exact Total $`B_2`$-MCSP whose truth-table bits are $`d`$-clause-local ($d \ge 1$), whose budget depends on at most $L$ clause positions, and whose baseline UNSAT output $`f_{\mathrm{parityTo3SAT}(0^n)}`$ has $`B_2`$ circuit size $\le U$:**
1. **Exact Counting Inequality (`local_reduction_3sat_to_mcsp_barrier`):** $2^{n - L - d} \le \bigl(\mathrm{circuitCountBound}(q, U - 1)\bigr)^d$.
2. **Closed-Form Unconditional Impossibility (`local_reduction_3sat_impossible`):** Whenever $q + U \le 2^q$, it is **unconditionally impossible** to have
   $`\displaystyle L + d + d(2q + 4) U \;\lt \; n.`$
   For example, the inequality excludes a fixed-support reduction with $d=O(1)$, $L,q=O(\log n)$ and $U=\mathrm{polylog}(n)$. Each table bit must have one support valid on all inputs. An adaptive lookup of $k$ address bits and one selected data bit can depend on all $2^k$ data bits. Polynomial-time uniformity also permits length-dependent output constants, so it alone gives no polylogarithmic bound on $U$. Murray and Williams separately exclude their $\mathrm{TIME}(n^\delta)$ reductions from PARITY to MCSP for $\delta\lt 1/2$. [Theorem 1.3](https://www.theoryofcomputing.org/articles/v013a004/v013a004.pdf)

*Complete Proof.* Each of the $2n + 2$ clauses in `parityTo3SAT x` depends on at most **one** bit of $x$ (the first two boundary clauses depend on $0$ bits; clauses $2i + 2$ and $2i + 3$ depend only on $`x_i`$), and `parityTo3SAT_iff_parity` proves exact satisfiability equivalence via prefix XORs `prefXor k`. Composing any $`d`$-clause-local, $`L`$-budget-local exact 3-SAT reduction with `parityTo3SAT` yields a $`d`$-local, $`L`$-budget-local exact $`\mathrm{PARITY}_n`$ reduction, proving (1) immediately from Theorem 6.6B. For (2), $U \ge 1$ (since $U = 0$ would make the UNSAT baseline satisfy $C \le 0 \le s$, contradicting soundness), and Theorem I-v10A (`circuitCountBound_le_pow2`) gives $\mathrm{circuitCountBound}(q, U - 1) \le 2^{(2q + 4)(U - 1) + 2q + 1} \le 2^{(2q + 4) U}$ whenever $q + U \le 2^q$. Raising to the $`d`$-th power yields $2^{n - L - d} \le 2^{d(2q + 4) U}$, contradicting $L + d + d(2q + 4) U \lt n$. *(Lean 4: `McspLean/LocalReductionBarrier.lean`.)* $\blacksquare$

---

### 6.6 NEW (Version 17) — Exact $`\mathbb F_2`$ Linear Hash Isolation, Complete Two-Sided Uniform-Parameter Karp Dichotomy, & $\mathsf{P} = \mathsf{NP}$ Converse Barrier (Theorems 6.7A, 6.7B, 6.7C)

The final group of Version 17 Lean-verified theorems (`McspLean/LevinHardness.lean` §4 + `McspLean/KarpDichotomy.lean`) pins down **both walls** framing Levin's 50-year question for deterministic polynomial-time many-one (Karp) reductions: why an unconditional *positive* proof must break longstanding circuit-lower-bound / compression barriers, AND why an unconditional *negative* proof must prove $\mathsf{P} \neq \mathsf{NP}$.

#### Theorem 6.7A (Exact $`\mathbb F_2`$ Linear Hash Isolation — LEAN 4 VERIFIED)
Let $N \ge 1$, $L \ge 0$, $`Y \subseteq \{0, 1\}^N`$, and $`x \in \{0, 1\}^N \setminus Y`$. Across all $2^{L N}$ Boolean linear hash matrices $`A \in \mathbb F_2^{L \times N}`$ (`allHashMatrices L N`), the number $\mathrm{badCount}$ of matrices satisfying $A x \in A(Y)$ obeys the exact inequality
```math
2^L \cdot \mathrm{badCount} \;\le\; |Y| \cdot 2^{L N}.
```
In particular, whenever $4 |Y| \le 2^L$, at most $1/4$ of all $L \times N$ linear hash matrices collide $x$ with $Y$. *(Lean 4: `McspLean/KarpDichotomy.lean` `dotVec_eq_count`, `linear_hash_pair_collisions`, `linear_hash_collision_bound`.)*

*Complete Proof.* For any $y \neq x$, pick a coordinate $`i_0`$ where $`x_{i_0} \neq y_{i_0}`$. Toggling coordinate $`i_0`$ of a row vector $`r \in \mathbb F_2^N`$ is a fixed-point-free involution toggling $\langle r, x \oplus y \rangle$ (`dotVec_flipCoord`), partitioning $`\{0, 1\}^N`$ into two equal halves of size $2^{N - 1}$ (`dotVec_eq_count`). Independence of the $L$ rows yields exactly $(2^{N - 1})^L$ matrices with $A x = A y$ (`linear_hash_pair_collisions`). Union-bounding over all $y \in Y$ yields $\mathrm{badCount} \le |Y| \cdot (2^{N - 1})^L$; multiplying both sides by $2^L$ gives $2^L \cdot \mathrm{badCount} \le |Y| \cdot 2^{L N}$. $\blacksquare$

#### Theorem 6.7B (Complete Unconditional Two-Sided Uniform-Parameter Karp Dichotomy — LEAN 4 VERIFIED)
**Let $R$ be **any** uniform-parameter exact Karp reduction (`UniformParamKarpReduction`) from `3-SAT` to Exact Total $`B_2`$-MCSP (output arity $q = q(v, m) \ge 1$ and budget $s = s(v, m)$ depending only on $`(v, m)`$). Fix any bin $(v, m)$ with $v \ge 3, m \ge 8$, and any target size threshold $T \ge 1$. Let $\mathrm{trivUnsat3CNF}(v, m)$ be the explicit trivial UNSAT 3-CNF consisting of all $8$ sign clauses on $`(x_0, x_1, x_2)`$ padded with $m - 8$ copies of $`(x_0 \lor x_0 \lor x_0)`$, let $`f_{\mathrm{triv}} := R_{v, m}(\mathrm{trivUnsat3CNF}(v, m))`$, and let $Y := \mathrm{mcspYesSet}(q, s)$ be the exact YES-set of $`\mathrm{MCSP}[q, s]`$. Then **unconditionally**, at least one of the following two cases holds:**
- ***Case A (Explicit Circuit Lower Bound on Trivial UNSAT & Combined Family):***  
  The single explicit truth table $`f_{\mathrm{triv}}`$ satisfies **$`C_{B_2}(f_{\mathrm{triv}}) \ge T + 1`$**, AND **every** uniform combined Boolean family $`L_R : \{0, 1\}^{r + q} \to \{0, 1\}`$ realizing $`f_{\mathrm{triv}}`$ as a prefix restriction `fixPrefix pref L_R = f_triv` also satisfies **$`C_{B_2}(L_R) \ge T + 1`$**.
- **Case B (Small YES-Set & One-Sided-Error $`L`$-Bit Linear Hash Compression):**\
  We have $s \lt T$, $|Y| \le \mathrm{circuitCountBound}(q, T - 1)$, every SAT $(v, m)$ 3-CNF maps into $Y$ (zero false-negative error), and for every UNSAT $(v, m)$ 3-CNF $\varphi$ and every hash length $L$ satisfying
  $`\displaystyle 4 \cdot \mathrm{circuitCountBound}(q, T - 1) \;\le\; 2^L,`$
  at most $1/4$ of all $L \times 2^q$ Boolean linear hash matrices $A$ satisfy $`A(\mathrm{packTable}(R_{v, m}(\varphi))) \in A(Y)`$ (`4 * badCount ≤ 2^(L * 2^q)`).

*Complete Proof.* Split on $T \le s$ vs. $s \lt T$.
- If $T \le s$, soundness on the unconditionally unsatisfiable formula $\mathrm{trivUnsat3CNF}(v, m)$ (`trivUnsat3CNF_unsat`) forces $`C_{B_2}(f_{\mathrm{triv}}) \gt s \ge T`$, i.e. $`C_{B_2}(f_{\mathrm{triv}}) \ge T + 1`$. Since fixing $r$ prefix inputs to constants never increases $`B_2`$ circuit size (`restrictMany_sizeLe`, proved by induction via `restrictPrimary`), any combined family $`L_R`$ realizing $`f_{\mathrm{triv}}`$ must also satisfy $`C_{B_2}(L_R) \ge T + 1`$ (`uniform_param_karp_forces_explicit_lower_bound`).
- If $s \lt T$, monotonicity of `circuitCountBound` in $s$ and Theorem I-v10A yield $|Y| \le \mathrm{circuitCountBound}(q, s) \le \mathrm{circuitCountBound}(q, T - 1)$. Completeness puts every SAT $\varphi$ into $Y$, while soundness keeps every UNSAT $\varphi$ outside $Y$. Applying Theorem 6.7A (`linear_hash_collision_bound`) on `packTable` (injective by `packTable_inj`) yields $4 \cdot \mathrm{badCount} \le 2^{L \cdot 2^q}$ whenever $4 \cdot \mathrm{circuitCountBound}(q, T - 1) \le 2^L$. *(Lean 4: `McspLean/KarpDichotomy.lean` `uniform_karp_exact_dichotomy`.)* $\blacksquare$

> [!NOTE]
> **Complexity-Theoretic Consequence of Theorem 6.7B (Closing the Loop with Kabanets–Cai, Hitchcock–Pavan, & Dell–van Melkebeek):**  
> Suppose $R$ is one deterministic polynomial-time uniform-parameter Karp reduction from general 3-SAT. Delete repeated clauses so $m=O(v^3)$, handle constant-size exceptions directly, and set $`T=\max(1,\lfloor v^{3-\varepsilon}/\lceil\log_2(v+2)\rceil\rfloor)`$ for fixed rational $0\lt \varepsilon\lt 3$. The explicit output has $q=O(\log v)$.
> Let $N=2^q$ and $B=\mathrm{circuitCountBound}(q,T-1)$ for $T\ge1$. Then $`\log_2 B=O(T\log(q+T+2))`$. To charge the hash as well as its description, take $`h=\lceil\log_2(4NB)\rceil`$ and view a truth word as a binary-coefficient polynomial of degree $\lt N$ in $`\mathbb F_{2^h}[X]`$. For a negative word, a uniform evaluation point collides with the image of any of the at most $B$ positive words with probability at most $B(N-1)/2^h\le1/4$. An input from the positive set always collides with itself. Send $v,m$, the field description, the evaluation point and the value, using $O(\log v+h)$ bits when $m=O(v^3)$. The first player can guess a monic irreducible modulus of degree $h$ and check it in polynomial time. Invalid guesses accept. The second player tests for a matching positive word by enumeration. Every satisfiable input accepts on every valid choice and every unsatisfiable input has a rejecting choice, as required for conondeterministic oracle communication. If $s\lt T$ at every relevant parameter pair at all sufficiently large $v$, then the cost is $O(v^{3-\varepsilon})$. It follows that $\mathsf{coNP}\subseteq\mathsf{NP/poly}$. [Dell and van Melkebeek, Theorem 1](https://pages.cs.wisc.edu/~dieter/Papers/sparsification-jacm.pdf)
> Under $\mathsf{coNP}\not\subseteq\mathsf{NP/poly}$ the large-budget branch must occur on infinitely many pairs. Define one language on words $\mathrm{enc}(v)\mathrm{enc}(m)x$, where the first two fields use self-delimiting binary integer encodings of length $O(\log(v+2))$ and $O(\log(m+2))$. On valid parameters $v\ge3$, $8\le m\le 8v^3+8$ and $\lvert x\rvert=q(v,m)$, return the addressed bit of $R(\mathrm{trivUnsat3CNF}(v,m))$. Reject malformed words. For input length $\ell$, polynomial time in $v,m$ is $2^{O(\ell)}$, so this language belongs to $\mathsf E$. Fixing both prefixes recovers each designated table; on the hard pairs, $\ell=O(\log v)$ and the lower bound exceeds $2^{\delta\ell}$ for a fixed $\delta\gt 0$ at infinitely many distinct lengths. This gives $\mathsf E\not\subseteq\mathrm{SIZE}(2^{\delta'\ell})$ for some $\delta'\gt 0$. An almost-everywhere lower bound would require an additional argument.

#### Theorem 6.7C (Trivial Reduction from Any Decider — LEAN 4 VERIFIED; the $\mathsf{P} = \mathsf{NP}$ Converse Reading Is Informal)
If `3-SAT` admits **any** decider `dec` (`dec v m φ = true ↔ IsSatDCNF φ`), then Exact Total $`B_2`$-MCSP admits a `UniformParamKarpReduction` $R$ from `3-SAT` with constant output parameters $(q = 2, s = 0)$.

**Scope (erratum).** The Lean statement has no complexity content: `dec` is an arbitrary function and `UniformParamKarpReduction` has no running-time field, so such a reduction exists classically with no assumption (`uniformParamKarpReduction_exists`). Taking `dec` to be polynomial-time gives the standard informal remark that if $\mathsf{P} = \mathsf{NP}$ then Exact Total $`B_2`$-MCSP is $`\mathsf{NP}`$-complete under polynomial-time Karp reductions, so that an unconditional proof that it is NOT $`\mathsf{NP}`$-complete would resolve $\mathsf{P} \neq \mathsf{NP}$. Polynomial time is not formalized, so Lean does not verify that remark.

*Complete Proof.* Define `yesTable2(x) := false` (computed by a $`0`$-gate constant circuit, so `SizeLe yesTable2 0`) and `noTable2(x) := x₀ ⊕ x₁` (depends on both $`x_0`$ and $`x_1`$, so every $`0`$-gate circuit fails to compute it, proving `SizeGe noTable2 1`). Given `dec`, define $`R(\varphi) := \mathrm{if}\; \mathrm{dec}(v, m, \varphi)\; \mathrm{then}\; \mathrm{yesTable2}\; \mathrm{else}\; \mathrm{noTable2}`$ with $q(v, m) = 2, s(v, m) = 0$. Soundness holds identically. *(Lean 4: `McspLean/KarpDichotomy.lean` `decidable_3sat_implies_mcsp_karp_complete`.)* $\blacksquare$

---

## 7. Part V — The Version 17 Open Frontier: Four Coupled Problems & The $n = 6$ Onset Question

With **General Rank Alignment CLOSED** ($d \le 4$ universally true, $d \ge 5$ unconditionally false) and **12 core barrier/boundary theorems now formally verified in the Lean 4 kernel (`#46–#57`)**, the Version 17 frontier sharpens into four coupled core problems plus one tightly isolated finite combinatorial onset question:

### Open Problem 1 (Worst-Case $\mathrm{poly}(N)$ Decision Algorithm at Exact Slope $s = 2n$) + Finite Onset $n = 6$ for Full $`R_0`$
- **Exact Target:** Decide **every** $`n`$-input truth table at $s = 2n$ in deterministic worst-case $\mathrm{poly}(N)$ time — equivalently (Theorem I-v7C), push smoothed $\mathrm{poly}(N)$ exact decision down to $p = O(n / N)$.
- **Version 17 Sharpened Boundary:** Theorem I-v8A (Lean-verified) supplies the $\mathrm{poly}(N)$ necessary condition $`\neg R_3(f)`$ for every size $\le 2n$ circuit, while Version 17 Theorems I-v9A–C (Lean-verified) prove that full affine $`R_0`$ is impossible for $2\le n\le5$, cap Theorem I-v8A unconditionally at $t + 6 \le n$ ($2n + t - 2 \le 3n - 8$, so $`R_3`$ is non-vacuous only at $n\ge9$ in the nontrivial range $n\ge2$), and establish satisfiability at $n = 7$ via `witness7 = 0xbd99508175a1f015cb63da49654984f4` ($C \ge 12$). Meanwhile, Theorems I-v8B–C achieve smoothed $\mathrm{poly}(N)$ down to $p = A\sqrt{n \log(n+2) / N}$ at slope $2$ and up to $s = \frac{5}{2} n - O(\log n)$ at fixed noise; Theorem I-v8D rules out slope $2$ circuits under strong entropy and on $\mathrm{Tr}(x^{-1})$; Theorem I-v8E rules out per-direction coordinate-face histograms past $n / 2$ free bits; Theorem I-v3B rules out listing; and **Theorem I-v7A (Lean-verified) shows Problem 1 collapses Problem 2 ($`2^{o(N)}`$) and Problem 3 decision ($`2^{O(s)}`$).**
- **Isolated Finite Sub-Problem ($n = 6$):** Does there exist a 6-input Boolean function $`f : \mathbb F_2^6 \to \{0, 1\}`$ satisfying full affine $`R_0(f)`$? (Theorems I-v9A & I-v9C pin the exact onset to $`n_0 \in \{6, 7\}`$; empirical search stalls at `12 / 1,953` failing unordered pairs.)

### Open Problem 2 (Uniform $2^{(1 - \varepsilon) N}$ on High-Entropy Non-Planar Shannon-Scale Expander DAGs)
- **Exact Target:** Design a uniform deterministic $2^{(1 - \varepsilon) N}$ exact $`B_2`$ MCSP algorithm at Shannon scale $s = \lfloor N / n \rfloor$ across **all** high-treewidth, non-planar, strongly high-entropy expander targets.
- **Sharp Boundary:** Uniform savings cover gate-graph treewidth $\le s^\beta$ (Theorem I-v5B), local entropy deficit $`H_2(P)/b \le \rho \lt 1`$ (Theorem II-D), planar-plus $(1-\eta)s$ wires (Theorem I-v6), and arbitrary shared-prefix + $`O(1)`$-interface linear splits (Theorem II-G). Conversely, expander gate graphs force $`\Omega_\delta(s)`$ interface signals across every such linear split (Theorem II-G2), $2^{(1 - o(1)) N}$ triply promised cube-edge YES/NO pairs sit within $n - 1$ gates of $s$ while forcing treewidth $\gt \lfloor T^{1 - \eta} \rfloor$ and planar deletions $\gt \lfloor (1 - \eta) T \rfloor$ (Theorem II-F), and universal boundary-to-OV requires $D \ge 2^p$ (Theorem II-C).

### Open Problem 3 (Uniform Target-Dependent Witness Synthesizer with $c \lt 1$ on All Triply Promised Targets)
- **Exact Target:** Construct a uniform deterministic $2^{c \cdot s \log s} \mathrm{poly}(N)$ ($c \lt 1$) **synthesizer** returning exact YES/NO and a within-budget witness on every YES instance (including adjacent-threshold cases) across all triply promised targets in $q = O(\log s), 2^q \ge s \log s$.
- **Sharp Boundary:** Theorems I-v5B and II-G (plus the 1-signal $N \gg s \log s$ variant) produce witnesses under treewidth or small-interface hypotheses, but the three truth-table promises alone have not been shown to imply either circuit property; Theorem 5.2D rules out listing under all three promises; Theorem 5.2E embeds any table in $\mathrm{poly}(2^q)$ time with an $O(m^2 \log m)$ additive gap (and matching $k \ge m/16 - 3$ arity limit).

### Open Problem 4 (Levin's 50-Year Question: Deterministic Polynomial-Time Many-One $`\mathsf{NP}`$-Hardness of Explicit Total $`B_2`$ MCSP)
- **Exact Target:** Establish (or refute) $`\mathsf{NP}`$-completeness of explicit total single-output $`B_2`$ MCSP under deterministic polynomial-time many-one reductions against unrestricted $`B_2`$ circuits.
- **Version 17 Dual-Wall Boundary:**
  - *Positive transfers:* Corollary 6.2B gives conditional deterministic quasipolynomial-time nonadaptive $`\mathsf{NP}`$-hardness on triply promised tables (assuming HI25 Theorem V.7); Hirahara establishes $`\mathsf{NP}`$-completeness for partial $`\mathrm{MCSP}^*`$ under randomized polynomial-time reductions [FOCS 2022](https://eccc.weizmann.ac.il/report/2022/119/); Ilango (FOCS 2023) establishes $\mathsf{P/poly}$ hardness for *random-oracle* $\mathrm{MCSP}^{\mathcal O}$.
  - **Obstructions to proving $`\mathsf{NP}`$-hardness:** Under ETH, sparse 3-SAT reductions force $s = \Omega(v / \log v)$ (lifting to $s = \Omega(v)$ under a slope-2 decider, Theorems 6.3 & 6.3B); under $\mathrm{coNP} \not\subseteq \mathrm{NP/poly}$, general $`d`$-CNF many-one reductions cannot satisfy $`\log_2 \binom{L}{w} + O(\log v) = O(v^{d - \varepsilon})`$ (Theorem 6.4); direct clause-presence tables fail at exact size `1` (Theorem 6.5B, Lean-verified); constant-gap reductions require linear one-clause sensitivity (Theorem 6.5C, Lean-verified); **unconditionally**, no $`d`$-clause-local exact 3-SAT reduction exists whenever $L + d + d(2q + 4) U \lt n$ under the fixed-support, baseline and count hypotheses of Theorem 6.6C; and **every** uniform-parameter exact Karp reduction faces Theorem 6.7B's complete two-sided dichotomy (Lean-verified), giving the finite size-or-hash alternatives. Their complexity consequences use the efficient reduction and communication argument above.
  - **Obstruction to refuting $`\mathsf{NP}`$-hardness:** by the standard informal argument (the Lean statement of Theorem 6.7C is only the complexity-free trivial reduction), any unconditional refutation of polynomial-time Karp $`\mathsf{NP}`$-completeness of Exact Total $`B_2`$-MCSP implies **$`\mathsf{P} \neq \mathsf{NP}`$**.
  - *Concrete Research Directions Leaving All Barriers Intact:* (i) Non-local, adaptive or randomized polynomial-time reductions escaping both Theorem 6.6C and uniform-parameter rigidity (e.g., input-dependent thresholds $s(\varphi)$ or randomized reductions whose soundness leverages hardness-vs.-randomness without black-box natural-proof leakage); (ii) weakening Hirahara–Ilango's (FOCS 2025) three assumptions or compressing quasipolynomial nonadaptive truth-table lengths down to polynomial length without violating Dell–van Melkebeek (Theorem 6.4).

---

## Appendix A — Zero-Dependency Lean 4 Kernel Verification Archive & Computational Reproducibility Reference

### A.1 Complete Zero-Dependency Lean 4 Verification Archive (`McspLean`, 11 Modules, `10,237` Lines)

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib or external library dependencies).
- **Build & Static Audit:** `lake build` passes cleanly (`26 jobs`, `0` errors, `0` warnings). Static regex scan across `McspLean/*.lean` confirms `0` occurrences of `sorry`, `axiom`, `admit`, `native_decide`, or `unsafe` in code.
- **Axiom Audit (`#print axioms`):** All 30 top-level theorems depend exclusively on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, with `andPad_sizeLe`, `decideMCSP_eq_true_iff`, and `forcedCount_sum_eq` using only the constructive pair `[propext, Quot.sound]`.

| Module (`McspLean/`) | Lines | Monograph Theorems Mechanized | Key Kernel-Verified Declarations |
|---|---:|---|---|
| `B2Circuit.lean` | `642` | §1.1 (`Op2`, `Circuit`, gate surgery) | `Op2`, `Circuit`, `SizeLe`, `SizeGe`, `elimGate`, `sum_fanout` |
| `AndPadding.lean` | `406` | **Theorem I-v7A** (`#9`) | `andPad_sizeLe` (`[propext, Quot.sound]`), `andPad_sizeGe` |
| `AffinePairTest.lean` | `1,130` | **Theorem I-v8A** Part 1 (`#13`) | `no_single_gate_both_types`, `exists_reduced_le`, `endpoint_inj`, `starting_bound` |
| `AffineMaps.lean` | `1,040` | **Theorem I-v8A** Affine Setup (`#13`) | `AffineEmb`, `substEmb`, `R_t`, `restrictPrimary`, `inlinePrimaryParity` |
| `AffineGateElim.lean` | `1,536` | **Theorem I-v8A** Parts 2–3 (`#13`) | `affine_elim_three_gates`, `theorem_I_v8A`, `slope_two_necessity` |
| `LevinHardness.lean` | `866` | **Theorems 6.5A–C, 6.7B** (`#51–#53, #56`) | `sizeLe_toggle`, `sizeLe_hamming`, `circuit_lipschitz_gap`, `badClauseTable_unsat`, `badClauseTable_block_balanced`, `badClauseTable_sizeLe_one`, `badClauseTable_sizeGe_one`, `clause_table_soundness_refuted`, `constant_gap_one_clause_sensitivity`, `fixed_threshold_gap_sensitivity_corollary`, `uniform_param_karp_forces_explicit_lower_bound` |
| `FiniteR0Impossibility.lean` | `1,036` | **Theorem I-v9A** (`#46`) | `no_R0_of_pigeonhole_bound`, `no_four_input_R0`, `no_five_input_R0` |
| `CircuitCounting.lean` | `556` | **Theorems I-v10A–B** (`#49–#50`) | `allCircuitsLe`, `circuitCountBound`, `card_sizeLe_funcs_le`, `shannon_hard_function_exists`, `shannon_exponential_lb`, `decideMCSP_eq_true_iff` (`[propext, Quot.sound]`) |
| `LocalReductionBarrier.lean` | `1,942` | **Theorems 6.6A–C** (`#54–#55`) | `am_gm_nat`, `forcedCount_sum_eq` (`[propext, Quot.sound]`), `perm_last_count_ge`, `ppz_isolated_bound`, `d_local_parity_image_lb`, `local_reduction_parity_to_mcsp_barrier`, `parityTo3SAT_iff_parity`, `local_reduction_3sat_to_mcsp_barrier`, `local_reduction_3sat_impossible` |
| `KarpDichotomy.lean` | `468` | **Theorems 6.7A–C** (`#56–#57`) | `dotVec_eq_count`, `linear_hash_pair_collisions`, `linear_hash_collision_bound`, `uniform_karp_exact_dichotomy`, `decidable_3sat_implies_mcsp_karp_complete` |
| `SharpR0Boundary.lean` | `615` | **Theorems I-v9A–C** (`#46–#48`) | `no_two_input_R0`, `no_three_input_R0`, `no_R0_le_five`, `R_t_requires_six_remaining`, `R_t_zero_of_all_squares`, `R_t_zero_of_checkR0Fast`, `witness7_R0`, `witness7_sizeGe_12` |
| **Total (`McspLean`)** | **`10,237`** | **14 Ledger Entries Verified** | **Zero `sorry`, zero warnings, zero `native_decide`, standard axioms only** |

### A.2 Optional Computational Reproducibility Reference (Carried Forward & Reconciled from Version 16)

The table records the historical verification programs and data for v17. The 242 residual checks in Theorem 4.4I use the external rank-four archive named below. The later master monograph has its own embedded replays, and the graph and multiplexer packages have separate verification instructions.

| Section(s) | Machine-Checked Certificate | Reproducibility Artifact / Script |
|---|---|---|
| Sec 3.1–3.2 | Lemma 3 1,000-trial stress test (`1,556/1,556`), anchor-free $D(h)$ (`1,606` mods, `0` FP), 3-var audit (`1,090/1,090`), raw benchmarks ($n \le 15, e \le 2$) | `verify_excess_e_fpt_theorem.py`, `anchor_free_excess_e_solver.py` |
| Sec 3.3, 4.4 | Root-first DFS round-trip, 570/570 5-input & 117,008/124,928 first-pass 6-input replay (`knuthies.dat`, 9,241,860 bytes, SHA-256 `0cac5ce6...a1c0f`); triangular arrays `1,2,8,64` | `replay_rank.py` + `knuthies.dat` |
| Sec 3.5, 5.2D | Exact 3-input distribution `[(0,8),(1,30),(2,114),(3,80),(4,24)]`, `104/104` Schnorr pair-condition checks, `10/10` essential 2-input AND-padding checks, `55,904/55,904` balanced periodic swaps & `65,792` prefix-balancing inputs ($`n \in \{3, 4\}`$) | `v14_finite_replay.py` |
| Sec 3.4, 3.7, 5.2E | `333` live 4-gate 3-input leaf DFS round-trips (`5,328` sep-sets), `41,752` dim-4 affine Fourier identities, dim-6 inverse-trace Walsh `16, 32, 32`, `16+256` finite embeddings ($k=2$), `128` 3-input balanced crossings, `70` kernel regularity, `1,960` cube-path realizations, `37,808` size $\le 5$ 4-input tables, exact `C(0x96e1)=5` & `C(0x9578)=6` | `v15_frontier_replay.py` + `mcsp_rank4_replay.js` |
| Sec 3.6–3.8 | `3,248` coordinate-axis `CoordPairRich` vs `37,808` size $\le 5$ 4-input disjointness (reconciled in Section 3.8, where `0` pass full affine $`R_0`$); `194 / 4,096` 5-input `CoordPairRich` + affine-hyperplane checks (one restricted chart of `0x54c7d865` has size 3, while its full five-input table needs at least 8 gates and fails full $`R_0`$ on `6/252` pairs); 4-bit quotient low-bias (`1,145/30`, `17/140`); 18-input inverse-trace SHA-256 `b0ae1a9e...883d3a70` (mod `0x40027`, wt `131,072`); 3-input interface matching (`663,552` & `3,440,640`); 9-input simplex support (`130` coordinate sets); **kernel-verified 7-input `witness7` (`0xbd99508175a1f015cb63da49654984f4`, wt `60`, SHA-256 `e8791113...26ad94f`, all `16,002` ordered pairs)** | `v16_frontier_replay.py` + `McspLean/SharpR0Boundary.lean` |
| Sec 4.4–4.5 | Zero-dependency Node.js replay of all 47 hard six-input orbits (`2,332,553` states), all 314 five-input hints, 4-input atlas, AND independent $C(G=\texttt{0x9ac0fca6}) = 7$ check (`406` states) (executed on Node.js v24.16.0) | `mcsp_rank4_replay.js` |
| Sec 4.4I, 4.5 | Complete rank-four archive (`242` residual tests across `7,516,236` states, 12 cost tables SHA-256 `b217281e...85bf0b`) & `witness_lower.cpp` (`12,730,481` states for `0x9ac0fca6`) | External rank-four archive (`audit.py`, `witness_lower.cpp`) |
| Sec 3.7 | Complete 4-input formula vs circuit atlas, `222/222` Centroid-OV MFSP ($s=2..6$), $k=1$ `0x0661` $`4N`$-bit OV, 2-var contraction `600/600` | `general_mcsp_breakthrough_probe.py` |
| Sec 4.2–4.4 | Staged-lift round-trip (`4,264`), crosswalk (`559`/`1,533`), $d \le 3$ census (`5,888/5,888`), assumption-free $d=4, m=5$ ($C \le 7$, `376/376`) | `lift_normalizer.py`, `crosswalk_audit.py`, `lift_census.py`, `solve_all_d4_m5_size7.py` |
| Sec 4.6, 5, 6 | 4-vertex VC residual (`63/63`), Spider-Tree refutation ($n \le 226$), dominance & canonical level-ordering (`49,149`), $n=3$ partial census (`5,796`), `0x0912`/`0x6b`/`0x70000888`, `261,866` 1-coord period splits; **all 11 zero-dependency Lean 4 modules (`McspLean/*.lean`, `10,237` lines)** | `residual_and_verifier_tests.py`, `verify_spider_refutation.py`, `basis_dictionary_audit.py`, `canonical_level_and_boundary_audit.py`, `masked_fibre_partial_mcsp_audit.py`, `masked_fibre_deep_audit.py`, `McspLean.lean` |


---

[← Parts II–III (§4–§5)](./Parts_II_to_III_Lifting_and_Embeddings.md) · [Master Overview & Ledger](../MCSP_Compressed_Fourier_Dictionary_Lifting_Roadmap_v17_Master.md)
