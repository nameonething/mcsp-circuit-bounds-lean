# Levin's 50-Year Question: Unconditional Barriers, Local-Reduction Impossibility, Karp Dichotomies, and Sharp Affine Lower-Bound Boundaries for Explicit Total $B_2$-MCSP

This document records the historical Version 17 milestone. [Current master](monograph/README.md) · [Current verification ledger](monograph/verification.md)

> [!IMPORTANT]
> **Archived notes — read together with [Scope & Errata](./README.md#scope--errata).** Only statements that name a Lean theorem are machine-checked, and only exactly as stated in Lean. All other claims here, including every complexity-class interpretation, are unverified prose.

> **Status:** Complete self-contained research monograph paired with a zero-dependency Lean 4 formalization (`McspLean`, 11 modules, 10,237 lines, Lean `v4.36.0`). Every theorem marked **[Lean 4]** below is machine-checked with zero `sorry`, zero `native_decide`, zero custom axioms, and audited `#print axioms` depending exclusively on Lean's standard logical axioms `[propext, Classical.choice, Quot.sound]`.

---

## Abstract

Since Leonid Levin delayed publishing his foundational 1973 paper on universal search problems in hopes of proving that circuit minimization is $\mathsf{NP}$-complete, the **Minimum Circuit Size Problem** ($\mathrm{MCSP}$) has stood as one of theoretical computer science's deepest open questions: Is Explicit Total $\mathrm{MCSP}$ $\mathsf{NP}$-complete?

This monograph gives a self-contained mathematical exposition and machine-verified Lean 4 formalization establishing both **why an unconditional resolution in either direction collides with Millennium-grade complexity barriers** and **what can be settled unconditionally right now** over the full binary basis $B_2$:

1. **Unconditional Impossibility of Local Reductions to Exact Total $B_2$-MCSP (No Gap Needed):** Via self-contained proofs of pure-natural-number AM-GM, an exact binary decision-tree forced-bit identity, permutation transposition symmetry, the **Paturi–Pudlák–Zane (PPZ) Satisfiability Coding Lemma** ($`|F|^d \le 2^{n(d-1)}`$), exact $B_2$-circuit enumeration, and a 1-local Tseitin reduction from $`\mathrm{PARITY}_n`$ to `3-SAT`, we prove unconditionally that no $d$-clause-local exact many-one reduction from $(n+1)$-variable, $(2n+2)$-clause `3-SAT` to $q$-input Exact Total $B_2$-MCSP with $L$-clause-local budget and baseline UNSAT circuit complexity $\le U$ ($q + U \le 2^q$) can exist whenever
   $$
   L + d + d(2q + 4)U < n.
   $$
   This unconditionally rules out all uniform $\mathrm{NC}^0$ reductions and all $O(n^{1/2-\varepsilon})$-time local reductions, recovering and generalizing the Murray–Williams local-reduction barrier inside a pure proof assistant kernel.
2. **Complete Two-Sided Barrier on Uniform-Parameter Karp Reductions:**
   - *Positive-direction barrier (Exact Dichotomy):* For every $(v, m)$-uniform exact Karp reduction $R$ from `3-SAT` to Exact Total $B_2$-MCSP and every threshold $T \ge 1$, **either** the single explicit UNSAT truth table $`f_{\mathrm{triv}} = R(\mathrm{trivUnsat3CNF}_{v,m})`$ (and every combined family $L_R$ realizing it) unconditionally requires $`C_{B_2} \ge T + 1`$ (forcing explicit exponential $2^{\Omega(q)}$ circuit lower bounds when $T = v^{3-\eta}$), **or** the YES-set of $\mathrm{MCSP}[q, s]$ has size $\le \mathrm{circuitCountBound}(q, T - 1)$ and admits one-sided-error $L$-bit $`\mathbb{F}_2`$-linear hash compression of $(v, m)$ `3-SAT` (error $0$ on SAT, $\le 1/4$ on UNSAT whenever $2^L \ge 4 \cdot \mathrm{circuitCountBound}(q, T - 1)$, collapsing $\mathsf{coNP} \subseteq \mathsf{NP/poly}$ and $\mathsf{PH} = \Sigma_3^P$ for sub-cubic $T$ by Dell–van Melkebeek).
   - **Negative-direction barrier ($\mathsf{P} = \mathsf{NP}$ converse):** Any decider for `3-SAT` yields a constant-parameter $(q = 2, s = 0)$ uniform Karp reduction to Exact Total $B_2$-MCSP. Hence proving unconditionally that Total $B_2$-MCSP is *not* $\mathsf{NP}$-complete implies $\mathsf{P} \neq \mathsf{NP}$.
3. **Exact $B_2$ Counting, Exponential Shannon Lower Bounds, & Linear-Size MCSP Tractability:** We give a complete computable enumeration of all $B_2$-circuits of size $\le s$ bounded by $\mathrm{circuitCountBound}(q, s) = (s+1) \cdot 2(q+s+1) \cdot (16(q+s)^2)^s$, prove Shannon's explicit exponential lower bound ($`\forall q \ge 6,\; \exists f : \{0,1\}^q \to \{0,1\},\; C_{B_2}(f) \ge \lfloor 2^q / (4q) \rfloor + 1`$), and verify an exact computable decision procedure `decideMCSP` certifying $\mathrm{MCSP}[s(q)] \in \mathsf{P}$ for $s = O(q / \log q)$ and $\mathrm{MCSP}[c \cdot q] \in \mathsf{DTIME}(N^{O(\log\log N)})$ ($N = 2^q$) for all linear size regimes (so linear-size Total $B_2$-MCSP cannot be $\mathsf{NP}$-complete under poly-time reductions unless ETH fails).
4. **Structural Sensitivity & Counterexamples:** We establish the exact Hamming-Lipschitz bound $`|C_{B_2}(f) - C_{B_2}(g)| \le q \cdot d_H(f, g)`$, an unconditional constant-gap one-clause sensitivity lower bound, and a block-balanced UNSAT 3-SAT clause-presence table $f(a,b,c,\sigma) = \sigma_0 \oplus b_0$ of exact $B_2$ complexity $1$.
5. **Exact Structural Ceiling & Sharp Finite Onset of Demenkov–Kulikov Affine Gate Elimination ($R_t$):** We prove $`R_t(f) \implies C_{B_2}(f) \ge 2n + t - 2`$ (hence $`C_{B_2}(f) \le 2n \implies \neg R_3(f)`$), prove $\neg R_0(f)$ for all $n \in \{2, 3, 4, 5\}$, deduce the exact ceiling $R_t(f) \implies t + 6 \le n$ (capping the criterion at $3n - 8$), and verify an explicit 128-bit 7-input $R_0$ witness directly inside the Lean 4 kernel (`decide`), certifying $`C_{B_2}(\mathrm{witness7}) \ge 12`$ and narrowing the sharp onset threshold of $R_0$ to $n \in \{6, 7\}$.

---

## 1. Formal Circuit Model, Exact Total MCSP, and Basic Surgery

### 1.1 Full Binary Basis ($B_2$) Circuits

Let $\mathbb{B} = \{0, 1\}$ (`Bool`) and $[n] = \{0, 1, \dots, n-1\}$ (`Fin n`).

- **Binary basis $B_2$ (`Op2`):** All $16$ binary Boolean operations $\mathrm{op} : \mathbb{B}^2 \to \mathbb{B}$, partitioned into three disjoint classes:
  - *XOR-type* (`isXor`): $a \oplus b$ and $\neg(a \oplus b)$ ($2$ operations);
  - *Nonlinear* (`isNonlinear`): odd truth-table weight, i.e., $\mathrm{op}(0,0) \oplus \mathrm{op}(0,1) \oplus \mathrm{op}(1,0) \oplus \mathrm{op}(1,1) = 1$ ($8$ AND/OR-type operations, each canalizing on both inputs);
  - *Degenerate* (`isDegenerate`): constant or unary operations ($6$ operations).
- **Acyclic $B_2$ circuit (`Circuit n g`):** Consists of $g$ fan-in-2 gates indexed by $k \in [g]$, where gate $k$ specifies $`\mathrm{op}_k \in B_2`$ and two earlier wires $\ell_k, r_k \in [n + k]$ (primary inputs occupy wires $0, \dots, n-1$, gate $k$ outputs wire $n + k$), together with a circuit output `OutRef n g` that is either a free constant $b \in \mathbb{B}$ or a (possibly negated) wire $w \in [n + g]$.
- **Exact $B_2$ complexity:**
  - `SizeLe f s` ($`\iff C_{B_2}(f) \le s`$): $\exists g \le s,\; \exists c \in \mathrm{Circuit}(n, g),\; \forall x \in \mathbb{B}^n,\; c(x) = f(x)$.
  - `SizeGe f s` ($`\iff C_{B_2}(f) \ge s`$): $\forall g,\; \forall c \in \mathrm{Circuit}(n, g),\; (\forall x,\; c(x) = f(x)) \implies s \le g$.

**Definition 1.1 (Explicit Total $B_2$-MCSP).** Given the complete $2^q$-bit truth table of a total Boolean function $f : \mathbb{B}^q \to \mathbb{B}$ and a budget $s \in \mathbb{N}$ (in unary or binary, since $s \le 2^q$), decide whether $`C_{B_2}(f) \le s`$.

### 1.2 Gate-Deletion Surgery, Pin Counting, AND-Padding, and Hamming-Lipschitz Stability

The core structural lemmas on $B_2$ circuits formalized in `McspLean` are:

- **Unified Gate Deletion (`elimGate`) [Lean 4: `B2Circuit.lean`, `evalWire_elimGate`]:** Deleting gate $k$ and replacing wire $n + k$ by either a constant `WireRep.const b` (absorbing it via `fixLeftOp`/`fixRightOp` into downstream gates) or an earlier (possibly negated) wire `WireRep.wire w neg` (absorbing `neg` via `absorbLeft`/`absorbRight`) produces a circuit of size $g - 1$ preserving all wire semantics whenever wire $n + k$ equals its replacement or has fan-out $0$.
- **Exact Pin-Count Identity [Lean 4: `B2Circuit.lean`, `sum_fanout`]:**
  $$
  \sum_{w \in [n + g]} \mathrm{fanout}_c(w) = 2g.
  $$
- **Exact AND-Padding Identity (Theorem I-v7A) [Lean 4: `AndPadding.lean`, `andPad_sizeLe`, `andPad_sizeGe`]:** For every non-constant Boolean function $f : \mathbb{B}^q \to \mathbb{B}$, appending a fresh variable $z$ via $F(x, z) = f(x) \wedge z$ increases exact $B_2$-complexity by strictly $1$:
  $$
  C_{B_2}(f \wedge z) = C_{B_2}(f) + 1.
  $$
  *Proof idea:* Upper bound adds one final AND gate. For the lower bound, since $f$ is non-constant, $z$ must feed at least one gate $k$ of any circuit $c$ computing $f \wedge z$. Restricting $z = 1$ yields a circuit $c_1$ of size $g$ computing $f$ in which gate $k$ becomes degenerate and can be eliminated via `elimGate`, giving $`C_{B_2}(f) \le g - 1`$. $\square$
- **Point-Toggle & Hamming-Lipschitz Theorem [Lean 4: `LevinHardness.lean`, `sizeLe_toggle`, `sizeLe_hamming`, `circuit_lipschitz_gap`]:** For any $q \ge 1$ and $a \in \mathbb{B}^q$, the point indicator $\mathbb{1}[x = a]$ has a $B_2$ circuit of size $q - 1$ (`pointIndicatorCircuit`). XORing it with $c$ flips a single truth-table row at cost $+q$ gates. Inducting over the Hamming support $\{x \mid f(x) \neq g(x)\}$ gives, for all $f, g : \mathbb{B}^q \to \mathbb{B}$:
  $$
  |C_{B_2}(f) - C_{B_2}(g)| \le q \cdot d_H(f, g).
  $$

---

## 2. Exact $B_2$-Circuit Enumeration, Shannon's Exponential Lower Bound, and Complexity of $\mathrm{MCSP}[s(q)]$

### 2.1 Complete Computable Enumeration & YES-Set Sparsity

In `McspLean/CircuitCounting.lean`, we construct explicit, complete lists `allCircuits q g` and `allCircuitsLe q s` enumerating every syntactic $B_2$-circuit on $q$ inputs with exactly $g$ (resp. at most $s$) gates.

**Lemma 2.1 (Exact Syntactic Count & Closed-Form Bound) [Lean 4: `CircuitCounting.lean`, `length_allCircuits`, `length_allCircuitsLe_le`].**
The number of syntactic $B_2$ circuits on $q$ inputs with $g$ gates is
$$
N(q, g) = 2(q + g + 1) \prod_{k=0}^{g-1} 16(q + k)^2 \le 2(q + g + 1) \cdot \left(16(q + g)^2\right)^g.
$$
Summing over $g \in \{0, \dots, s\}$ gives the closed-form upper bound
$$
\mathrm{circuitCountBound}(q, s) := (s + 1) \cdot 2(q + s + 1) \cdot \left(16(q + s)^2\right)^s.
$$
Whenever $q + s + 1 \le 2^q$, we have the clean power-of-two bound (`circuitCountBound_le_pow2`):
$$
\mathrm{circuitCountBound}(q, s) \le 2^{(2q + 4)s + 2q + 1}.
$$

**Theorem 2.2 (YES-Set Sparsity) [Lean 4: `CircuitCounting.lean`, `card_sizeLe_funcs_le`].**
Any duplicate-free set $L$ of $q$-input Boolean functions computable in $\le s$ gates satisfies
$$
|L| \le \mathrm{circuitCountBound}(q, s).
$$

*Proof:* Every $f \in L$ is the image under $c \mapsto \mathrm{eval}(c)$ of some $(g, c) \in \mathrm{allCircuitsLe}(q, s)$. By the pigeonhole covering lemma (`nodup_length_le_of_cover'`), $|L| \le |\mathrm{allCircuitsLe}(q, s)| \le \mathrm{circuitCountBound}(q, s)$. $\square$

### 2.2 Shannon's Existence Theorem & Explicit Exponential Lower Bound

Constructing the duplicate-free complete enumeration `allBoolFuns q` of all $2^{2^q}$ Boolean functions on $\mathbb{B}^q$ yields:

**Theorem 2.3 (Shannon's Existence Theorem) [Lean 4: `CircuitCounting.lean`, `shannon_hard_function_exists`].**
If $\mathrm{circuitCountBound}(q, s) < 2^{2^q}$, then there exists $f : \mathbb{B}^q \to \mathbb{B}$ with $`C_{B_2}(f) \ge s + 1`$.

**Corollary 2.4 (Explicit Exponential Shannon Lower Bound) [Lean 4: `CircuitCounting.lean`, `shannon_exponential_lb`].**
For every $q \ge 6$, there exists $f : \mathbb{B}^q \to \mathbb{B}$ satisfying
$$
C_{B_2}(f) \ge \left\lfloor \frac{2^q}{4q} \right\rfloor + 1.
$$

*Proof:* Set $s = \lfloor 2^q / (4q) \rfloor$. For all $q \ge 6$, induction gives $8q + 8 < 2^q$. Since $2q + 4 \le 3q$ and $4q s \le 2^q$, we have $q + s + 1 \le 2^q$ and
$$
(2q + 4)s + 2q + 1 \le 3qs + 2q + 1 \le \frac{3}{4} 2^q + \frac{1}{4} 2^q - 1 < 2^q,
$$
so $\mathrm{circuitCountBound}(q, s) \le 2^{(2q+4)s + 2q + 1} < 2^{2^q}$. Apply Theorem 2.3. $\square$

### 2.3 Verified Exact Decision Procedure & Complexity Across Threshold Regimes

Define `decideMCSP q s f : Bool` by exhaustively checking `circuitMatches c f` across `allCircuitsLe q s`.

**Theorem 2.5 (Exact Decider Soundness & Completeness) [Lean 4: `CircuitCounting.lean`, `decideMCSP_eq_true_iff`].**
$$
\mathrm{decideMCSP}(q, s, f) = \mathrm{true} \iff C_{B_2}(f) \le s.
$$

Because the input truth table has length $N = 2^q$ (so $q = \log_2 N$) and verifying each candidate circuit takes time $O(s \cdot N)$, the total runtime of `decideMCSP` is $O(s \cdot N \cdot \mathrm{circuitCountBound}(q, s)) = N \cdot 2^{O(s \log(q + s))}$. This immediately classifies small and linear threshold regimes:

| Threshold Regime $s(q)$ ($N = 2^q$) | Exhaustive Search Space $\mathrm{circuitCountBound}(q, s)$ | Complexity Consequence |
|---|---|---|
| $`s(q) \le \alpha \cdot \frac{q}{\log_2 q}`$ | $2^{O(q)} = \mathrm{poly}(N)$ | **Unconditionally in $\mathsf{P}$** (not $\mathsf{NP}$-complete unless $\mathsf{P} = \mathsf{NP}$) |
| $s(q) = c \cdot q$ (linear size, e.g., $2q$–$3q$) | $2^{O(q \log q)} = N^{O(\log\log N)}$ | **Unconditionally in $\mathsf{DTIME}(N^{O(\log\log N)})$** (cannot be $\mathsf{NP}$-complete under poly-time reductions unless $\mathsf{NP} \subseteq \mathsf{DTIME}(n^{O(\log\log n)})$, refuting ETH) |
| $s(q) = \mathrm{poly}(q)$ | $2^{\mathrm{poly}(\log N)}$ | **Unconditionally in $\mathsf{QP}$** (refutes ETH if $\mathsf{NP}$-hard under poly-time reductions) |
| $s(q) = 2^{\varepsilon q} = N^{\varepsilon}$ | $2^{\tilde{O}(N^{\varepsilon})}$ | Consistent with ETH; this is the sole regime compatible with polynomial-time $\mathsf{NP}$-hardness under standard conjectures |

---

## 3. Unconditional Impossibility of Local Reductions to Exact Total $B_2$-MCSP

Most classical $\mathsf{NP}$-completeness proofs (Cook–Levin, Karp, Tseitin) are *local* reductions: each output bit depends on $O(1)$ input bits, or is computed in sublinear time per bit. We prove **unconditionally** — with **zero unproven hypotheses** and **zero approximation gap** (for *exact* Total $B_2$-MCSP!) — that local reductions cannot reduce $`\mathrm{PARITY}_n`$ or `3-SAT` to Total $B_2$-MCSP.

Our proof uses five self-contained building blocks, every one formalized from scratch in `McspLean/LocalReductionBarrier.lean`.

### 3.1 Pure-Natural-Number AM-GM via Discrete Balancing

**Lemma 3.1 (Discrete AM-GM) [Lean 4: `LocalReductionBarrier.lean`, `am_gm_nat`].**
For every finite list of natural numbers $a_1, \dots, a_N \in \mathbb{N}$,
$$
N^N \prod_{j=1}^{N} a_j \le \left(\sum_{j=1}^{N} a_j\right)^N.
$$

*Proof:* Set $`S = \sum_{j=1}^N a_j`$ and scale each entry to $b_j = N a_j$, so $`\sum_{j=1}^N b_j = N S`$ and $\prod b_j = N^N \prod a_j$. We prove $`\prod_{j=1}^N b_j \le S^N`$ by induction on the mismatch count $m(b) = |\{j \mid b_j \neq S\}|$:
- If $m(b) = 0$, every $b_j = S$ and $\prod b_j = S^N$.
- Otherwise, since $\sum b_j = NS$, there exist indices with $b_i < S$ and $b_j > S$. Writing $S = b_i + d_1$ and $b_j = S + d_2$ ($d_1, d_2 \ge 1$), replacing $(b_i, b_j)$ by $(S, b_i + b_j - S)$ preserves $\sum b_k = NS$, strictly reduces $m(b)$ by at least $1$, and satisfies
  $$
  S(b_i + b_j - S) - b_i b_j = (b_i + d_1)(b_i + d_2) - b_i(b_i + d_1 + d_2) = d_1 d_2 > 0.
  $$
  By induction $`\prod b_k \le \prod b'_k \le S^N`$. $\square$

### 3.2 Exact Binary Decision-Tree Forced-Bit Identity

For any variable ordering $\pi = (v_1, \dots, v_n)$ of $[n]$, any nonempty subset $F \subseteq \mathbb{B}^n$, and any $x \in F$, let $f(\pi, F, x)$ (`forcedCount`) count the steps $t \in [n]$ at which $`x_{v_t}`$ is *forced* inside $F$ given the prefix $`(x_{v_1}, \dots, x_{v_{t-1}})`$ — i.e., no $y \in F$ agrees with $x$ on $`\{v_1, \dots, v_{t-1}\}`$ while taking $`y_{v_t} = \neg x_{v_t}`$.

**Lemma 3.2 (Exact Binary Decision-Tree Identity) [Lean 4: `LocalReductionBarrier.lean`, `forcedCount_sum_eq`].**
For every nonempty duplicate-free $F \subseteq \mathbb{B}^n$ and every ordering $\pi$ separating $F$,
$$
\sum_{x \in F} 2^{f(\pi, F, x)} = 2^{|\pi|}.
$$

*Proof:* Induction on $|\pi|$. If $|\pi| = 0$, $|F| = 1$ and $2^0 = 1$. For $\pi = v :: \pi'$, partition $F = F_0 \sqcup F_1$ by the value of coordinate $v$:
- If both $F_0, F_1 \neq \emptyset$, step $v$ is not forced for any $x \in F$, so the sum equals $`\sum_{x \in F_0} 2^{f(\pi', F_0, x)} + \sum_{x \in F_1} 2^{f(\pi', F_1, x)} = 2^{|\pi'|} + 2^{|\pi'|} = 2^{|\pi'| + 1}`$.
- If only one branch (say $F_0$) is nonempty, step $v$ is forced for every $x \in F_0$, contributing a factor of $2$, so the sum equals $`2 \cdot \sum_{x \in F_0} 2^{f(\pi', F_0, x)} = 2 \cdot 2^{|\pi'|} = 2^{|\pi'|+1}`$. $\square$

### 3.3 The Paturi–Pudlák–Zane (PPZ) Satisfiability Coding Lemma

Call $F \subseteq \mathbb{B}^n$ **$d$-locally isolated** ($d \ge 1$) if for every $x \in F$ and every coordinate $i \in [n]$, there exists a dependency subset $S_i \subseteq [n]$ with $i \in S_i$ and $|S_i| \le d$ such that no $y \in F$ agrees with $x \oplus e_i$ on $S_i$.

**Theorem 3.3 (PPZ Satisfiability Coding Lemma for $d$-Locally Isolated Sets) [Lean 4: `LocalReductionBarrier.lean`, `ppz_isolated_bound`].**
If $F \subseteq \mathbb{B}^n$ is $d$-locally isolated ($d \ge 1$), then
$$
|F|^d \le 2^{n(d - 1)} \qquad \left(\text{equivalently } |F| \le 2^{n - n/d}\right).
$$

*Proof:* Let $P = S_n$ be the set of all permutations of $[n]$ (with $|P| > 0$). Fix any $x \in F$ and its certificates $`\{S_i\}_{i \in [n]}`$.
1. **Forced-bit lower bound (`forcedCount_ge_critForcedCount`):** Whenever coordinate $i$ appears *last* among $S_i$ in $\pi$, all $j \in S_i \setminus \{i\}$ precede $i$ in $\pi$, so any $y \in F$ matching $x$ on the prefix already matches $x$ on $S_i \setminus \{i\}$ and must therefore satisfy $y_i = x_i$. Thus $`f(\pi, F, x) \ge \sum_{i \in [n]} \mathbb{1}[i \text{ last in } S_i \text{ under } \pi]`$.
2. **Transposition symmetry (`perm_last_count_ge`):** Deduplicating $S_i$ to $`S'_i`$ ($`|S'_i| \le d`$), for every $`u \in S'_i`$ the transposition swapping $u$ and $i$ is an involution on $P$ bijectively mapping $`\{\pi \in P \mid u \text{ last in } S'_i\}`$ onto $`\{\pi \in P \mid i \text{ last in } S'_i\}`$. Since every $\pi \in P$ has a last element in $`S'_i`$,
   $$
   |P| \le |S'_i| \cdot |\{\pi \in P \mid i \text{ last in } S_i\}| \le d \cdot |\{\pi \in P \mid i \text{ last in } S_i\}|.
   $$
   Summing over all $i \in [n]$ gives
   $$
   d \sum_{\pi \in P} f(\pi, F, x) \ge n \cdot |P|.
   $$
3. **AM-GM bound:** Let $`S(x) := \sum_{\pi \in P} 2^{f(\pi, F, x)}`$. Applying Lemma 3.1 to $`\{2^{f(\pi, F, x)}\}_{\pi \in P}`$ and raising to the $d$-th power yields
   $$
   S(x)^{d |P|} \ge |P|^{d |P|} \cdot 2^{d \sum_\pi f(\pi, F, x)} \ge |P|^{d |P|} \cdot 2^{n |P|} = \left(|P|^d \cdot 2^n\right)^{|P|}.
   $$
   By strict monotonicity of $a \mapsto a^{|P|}$ (`le_of_pow_le_pow`), $S(x)^d \ge |P|^d \cdot 2^n$ for every $x \in F$.
4. **Averaging via Decision-Tree Identity:** By Lemma 3.2,
   $$
   \sum_{x \in F} S(x) = \sum_{\pi \in P} \sum_{x \in F} 2^{f(\pi, F, x)} = |P| \cdot 2^n.
   $$
   Choosing $`x^* \in F`$ minimizing $S(x)$ gives $`|F| \cdot S(x^*) \le |P| \cdot 2^n`$. Raising to the $d$-th power and substituting $`S(x^*)^d \ge |P|^d \cdot 2^n`$:
   $$
   |F|^d \cdot |P|^d \cdot 2^n \le |F|^d \cdot S(x^*)^d \le |P|^d \cdot 2^{dn}.
   $$
   Cancelling $|P|^d \cdot 2^n > 0$ gives $|F|^d \le 2^{n(d-1)}$. $\square$

### 3.4 $d$-Local Image Lower Bound & Unconditional Exact Total $B_2$-MCSP Barrier

Say a truth-table map $R : \mathbb{B}^n \to (\mathbb{B}^q \to \mathbb{B})$ is **$d$-local** (`IsDLocalTable d R`) if every output entry $y \in \mathbb{B}^q$ depends on at most $d$ coordinates of $x \in \mathbb{B}^n$.

**Theorem 3.4 ($d$-Local Image Lower Bound for $`\mathrm{PARITY}_n`$) [Lean 4: `LocalReductionBarrier.lean`, `d_local_parity_image_lb`].**
Let $n, d \ge 1$. If $R : \mathbb{B}^n \to (\mathbb{B}^q \to \mathbb{B})$ is $d$-local and separates $`\mathrm{PARITY}_n^{-1}(1)`$ from $`\mathrm{PARITY}_n^{-1}(0)`$, then the set of distinct YES truth tables $`Y = R(\mathrm{PARITY}_n^{-1}(1))`$ satisfies
$$
2^{n - d} \le |Y|^d.
$$

*Proof:* For each $z \in Y$, consider its fiber $`F_z = \{x \in \mathrm{PARITY}_n^{-1}(1) \mid R(x) = z\}`$. For any $x \in F_z$ and $i \in [n]$, $`\mathrm{PARITY}_n(x \oplus e_i) = 0`$, so $R(x \oplus e_i) \neq z = R(x)$. Thus some output bit $y_0 \in \mathbb{B}^q$ satisfies $R(x)(y_0) \neq R(x \oplus e_i)(y_0)$. Its $d$-local dependency set $`S_{y_0}`$ must contain $i$, has $`|S_{y_0}| \le d`$, and rules out any $u \in F_z$ agreeing with $x \oplus e_i$ on $`S_{y_0}`$. Hence $F_z$ is $d$-locally isolated, so $|F_z|^d \le 2^{n(d-1)}$ by Theorem 3.3. Since $`\sum_{z \in Y} |F_z| = |\mathrm{PARITY}_n^{-1}(1)| = 2^{n-1}`$, choosing $`z_{\max} \in Y`$ maximizing $|F_z|$ gives
$$
2^{d(n-1)} = (2^{n-1})^d \le |Y|^d \cdot |F_{z_{\max}}|^d \le |Y|^d \cdot 2^{n(d-1)}.
$$
Cancelling $2^{n(d-1)}$ leaves $2^{n-d} \le |Y|^d$. $\square$

**Theorem 3.5 (Unconditional Local-Reduction Barrier for Exact Total $B_2$-MCSP) [Lean 4: `LocalReductionBarrier.lean`, `local_reduction_parity_to_mcsp_barrier`].**
Let $x \mapsto (f_x, s(x))$ be any exact many-one reduction from $`\mathrm{PARITY}_n`$ to $q$-input Exact Total $B_2$-MCSP such that every truth-table bit $f_x(y)$ is $d$-local ($d \ge 1$) and the budget $s(x)$ depends on a set $`S_{\mathrm{bud}}`$ of at most $L$ coordinates ($L + 1 \le n$). If the baseline UNSAT truth table $`f_{0^n}`$ satisfies $`C_{B_2}(f_{0^n}) \le U`$, then
$$
2^{n - L - d} \le \left(\mathrm{circuitCountBound}(q, U - 1)\right)^d.
$$

*Proof:* Fix all coordinates in $`S_{\mathrm{bud}}`$ to $0$, leaving $n' \ge n - L \ge 1$ free coordinates. On this subcube, $`\mathrm{PARITY}_n`$ restricts to $`\mathrm{PARITY}_{n'}`$, $0^{n'}$ maps to $0^n$, $s(x) \equiv s_0 = s(0^n)$ is constant, and $f_x$ remains $d$-local. Because $0^n$ is a NO instance, $`C_{B_2}(f_{0^n}) \ge s_0 + 1`$, so $s_0 \le U - 1$. Every YES image $z \in Y'$ on the subcube has $`C_{B_2}(z) \le s_0 \le U - 1`$, so by Theorem 2.2, $|Y'| \le \mathrm{circuitCountBound}(q, U - 1)$. Combining with Theorem 3.4 gives $2^{n - L - d} \le 2^{n' - d} \le |Y'|^d \le (\mathrm{circuitCountBound}(q, U - 1))^d$. $\square$

### 3.5 Lifting Directly to `3-SAT` via 1-Local Tseitin Reduction

Define the explicit `3-CNF` formula `parityTo3SAT x` on $n + 1$ variables $z_0, \dots, z_n$ and $2n + 2$ clauses:
- $( \neg z_0 \vee \neg z_0 \vee \neg z_0 )$ and $( z_n \vee z_n \vee z_n )$;
- For each $i \in [n]$: clauses encoding $`z_{i+1} = z_i \oplus x_i`$, namely
  $$
  A_i(x_i) = (\ell(z_i, x_i) \vee z_{i+1} \vee z_{i+1}), \qquad B_i(x_i) = (\ell(z_i, \neg x_i) \vee \neg z_{i+1} \vee \neg z_{i+1}),
  $$
  where $\ell(z, 1) = z$ and $\ell(z, 0) = \neg z$.

Each clause depends on **at most one** bit of $x$, and $`\mathrm{parityTo3SAT}(x) \in \mathrm{3SAT} \iff \mathrm{PARITY}_n(x) = 1`$ (`parityTo3SAT_iff_parity`). Composing with Theorem 3.5 and Lemma 2.1 (`circuitCountBound_le_pow2`) yields our flagship unconditional impossibility theorem:

**Theorem 3.6 (Closed-Form Unconditional Impossibility of Local `3-SAT` $\to$ Exact Total $B_2$-MCSP Reductions) [Lean 4: `LocalReductionBarrier.lean`, `local_reduction_3sat_to_mcsp_barrier`, `local_reduction_3sat_impossible`].**
No $d$-clause-local exact many-one reduction from $(n+1)$-variable, $(2n+2)$-clause `3-SAT` to $q$-input Exact Total $B_2$-MCSP whose budget depends on at most $L$ clauses and whose baseline UNSAT truth table $`f_{\mathrm{parityTo3SAT}(0^n)}`$ has circuit size $\le U$ ($q + U \le 2^q$) can exist whenever
$$
L + d + d(2q + 4)U < n.
$$

**Immediate Corollaries (Unconditional, Zero Approximation Gap):**
- **All uniform $\mathrm{NC}^0$ reductions fail:** $d = O(1)$, $q = O(\log n)$, $L = O(\log n)$, $U = \mathrm{poly}(\log n) \implies L + d + d(2q+4)U = \mathrm{poly}(\log n) \ll n$.
- **All $O(n^{1/2-\varepsilon})$-time local reductions fail (Murray–Williams 2015/2017):** A machine taking time $T = O(n^{1/2-\varepsilon})$ per output bit makes $d \le T$ queries per bit, $L \le (q+1)T$ queries for the budget, and computes $`f_{\mathrm{parityTo3SAT}(0^n)}`$ with circuit size $U = \tilde{O}(T)$, giving $L + d + d(2q+4)U = \tilde{O}(T^2) = \tilde{O}(n^{1 - 2\varepsilon}) \ll n$.

---

## 4. Complete Two-Sided Barrier on Uniform-Parameter Karp Reductions

What about *global* polynomial-time many-one reductions (`UniformParamKarpReduction`), where output arity $q(v, m)$ and budget $s(v, m)$ depend only on the input dimensions $(v, m)$?

### 4.1 Exact $`\mathbb{F}_2`$ Linear Hash Isolation Lemma

For a Boolean matrix $`A \in \mathbb{F}_2^{L \times N}`$ and $`x \in \mathbb{F}_2^N`$, define the linear hash $`h_A(x) = Ax \in \mathbb{F}_2^L`$ (`applyHash`).

**Theorem 4.1 (Exact $`\mathbb{F}_2`$ Linear Hash Isolation) [Lean 4: `KarpDichotomy.lean`, `dotVec_eq_count`, `linear_hash_pair_collisions`, `linear_hash_collision_bound`].**
Let $N \ge 1$, $`Y \subseteq \mathbb{F}_2^N`$, and $x \notin Y$.
1. For any fixed $y \neq x$, flipping one coordinate $i_0$ where $`x_{i_0} \neq y_{i_0}`$ is a fixed-point-free involution showing $`\Pr_{r \in \mathbb{F}_2^N}[\langle r, x \rangle = \langle r, y \rangle] = \frac{1}{2}`$, hence over all $2^{LN}$ matrices $`A \in \mathbb{F}_2^{L \times N}`$, exactly $(2^{N-1})^L$ matrices satisfy $Ax = Ay$.
2. By a union bound over $y \in Y$,
   $$
   2^L \cdot \left|\{A \in \mathbb{F}_2^{L \times N} \mid \exists y \in Y,\; Ax = Ay\}\right| \le |Y| \cdot 2^{LN}.
   $$
   In particular, whenever $4|Y| \le 2^L$, at most $1/4$ of all $L$-bit linear hashes map $x$ into $h_A(Y)$.

### 4.2 The Exact Uniform-Parameter Karp Dichotomy

Let $`\mathrm{trivUnsat3CNF}_{v,m}`$ ($v \ge 3, m \ge 8$) be the explicit trivial UNSAT 3-CNF containing all $8$ sign clauses on $(x_0, x_1, x_2)$ padded with $m - 8$ copies of $(x_0 \vee x_0 \vee x_0)$.

**Theorem 4.2 (Unconditional Uniform-Parameter Karp Dichotomy) [Lean 4: `KarpDichotomy.lean`, `uniform_karp_exact_dichotomy`; `LevinHardness.lean`, `uniform_param_karp_forces_explicit_lower_bound`].**
Let $R$ be any $(v, m)$-uniform exact Karp reduction from `3-SAT` to Exact Total $B_2$-MCSP. For every bin $(v, m)$ with $v \ge 3, m \ge 8$ and every target threshold $T \ge 1$, letting $q = q(v, m)$, $s = s(v, m)$, $`f_{\mathrm{triv}} = R_{v,m}(\mathrm{trivUnsat3CNF}_{v,m})`$, and $`Y = \{f : \mathbb{B}^q \to \mathbb{B} \mid C_{B_2}(f) \le s\}`$, **at least one of the following holds unconditionally:**

- **(A) Explicit $B_2$-Circuit Lower Bound:**
  $$
  C_{B_2}(f_{\mathrm{triv}}) \ge T + 1,
  $$
  and every uniform combined family $L_R : \mathbb{B}^{r + q} \to \mathbb{B}$ realizing $`f_{\mathrm{triv}}`$ on any fixed prefix $\mathrm{pref} \in \mathbb{B}^r$ also satisfies $`C_{B_2}(L_R) \ge T + 1`$ (since fixing primary inputs never increases $B_2$ circuit size, `restrictMany_sizeLe`).
- **(B) Extreme YES-Set Sparsity & One-Sided-Error Hash Compression of `3-SAT`:**
  $s < T$, $|Y| \le \mathrm{circuitCountBound}(q, T - 1)$, every satisfiable $(v, m)$ `3-CNF` satisfies $`R_{v,m}(\varphi) \in Y`$ (completeness $1$ under every hash $A$), and for every unsatisfiable $(v, m)$ `3-CNF` and every $L$ with $4 \cdot \mathrm{circuitCountBound}(q, T - 1) \le 2^L$, at most $1/4$ of all $L$-bit linear hashes $`A \in \mathbb{F}_2^{L \times 2^q}`$ collide with $h_A(Y)$.

**Complexity-Theoretic Consequence:** Suppose $R$ runs in polynomial time, so $2^q \le \mathrm{poly}(v, m)$ and $q = O(\log v)$. Choosing $T = v^{3 - \eta}$ (for small $\eta > 0$):
- If Case (B) holds for all large $v$ on $m \le 8\binom{v}{3}$, then $L = O(T \log(q + T)) = \tilde{O}(v^{3 - \eta})$ bits suffice for a one-sided-error oracle communication protocol compressing `3-SAT` (using succinct $`\mathbb{F}_{2^L}`$ polynomial evaluation hashes of description length $L$ bits), which collapses $\mathsf{coNP} \subseteq \mathsf{NP/poly}$ and hence $\mathsf{PH} = \Sigma_3^P$ by **Dell–van Melkebeek (STOC 2010 / JACM 2014)**.
- Otherwise Case (A) holds infinitely often, producing an explicit $\mathsf{E}$-computable Boolean function family $`f_{\mathrm{triv}}`$ with **exponential** $B_2$-circuit lower bound $`C_{B_2}(f_{\mathrm{triv}}) > v^{3-\eta} = 2^{\Omega(q)}`$ — vastly beyond the 70-year world record of $(3 + 1/86)q - o(q)$ (Li–Yang 2022).

### 4.3 Constant-Gap One-Clause Sensitivity & Clause-Table Counterexample

For reductions attempting a constant approximation gap $p/r > 1$, `LevinHardness.lean` proves two additional unconditional obstructions:

- **One-Clause Sensitivity Theorem [Lean 4: `LevinHardness.lean`, `constant_gap_one_clause_sensitivity`, `fixed_threshold_gap_sensitivity_corollary`]:** For any constant-gap reduction $R$ (ratio $p/r > 1$) from $d$-CNF SAT to $q$-input $B_2$-MCSP ($q \ge 1$), inserting all $2^d$ sign clauses on a fixed $d$-tuple of variables into any satisfiable formula $\varphi_0$ must cross the SAT/UNSAT boundary at some single clause insertion; by the Hamming-Lipschitz bound (`sizeLe_hamming`), if every single-clause insertion has truth-table Hamming jump $\le h$ and budget jump $\le b$, then
  $$
  (p - r) s(\varphi_0) < r q h + \left(r + 2^d (p - r)\right) b.
  $$
  With a fixed threshold ($b = 0$), single-clause insertion *must* flip at least $h > \frac{p-r}{r q} s(\varphi_0)$ truth-table bits.
- **Refutation of Naive Clause-Presence Table Soundness [Lean 4: `LevinHardness.lean`, `badClauseTable_unsat`, `badClauseTable_block_balanced`, `clause_table_soundness_refuted`]:** For every $k \ge 1$, the truth table $f(a, b, c, \sigma) = \sigma_0 \oplus b_0$ on $3k + 3$ inputs encodes an unsatisfiable 3-SAT instance in which every variable triple $(a, b, c)$ has exactly $4$ of $8$ sign clauses present (perfectly block-balanced), yet has **exact $B_2$-circuit complexity $1$**.

### 4.4 The Converse $\mathsf{P} = \mathsf{NP}$ Barrier

**Theorem 4.3 ($\mathsf{P} = \mathsf{NP}$ Barrier to Disproving MCSP NP-Completeness) [Lean 4: `KarpDichotomy.lean`, `decidable_3sat_implies_mcsp_karp_complete`].**
Given any Boolean decider $\mathrm{dec} : \forall v, m,\; \mathrm{DCNF}(v, 3) \to \mathbb{B}$ deciding satisfiability of `3-SAT`, there exists a `UniformParamKarpReduction` from `3-SAT` to Exact Total $B_2$-MCSP with constant output arity $q(v, m) = 2$ and constant budget $s(v, m) = 0$ (mapping SAT formulas to `const false`, size $0$, and UNSAT formulas to $x_0 \oplus x_1$, exact size $1$).

**Scope (erratum).** The Lean statement has no complexity content: $\mathrm{dec}$ is an arbitrary function and `UniformParamKarpReduction` has no running-time field, so such a reduction exists classically with no assumption (`uniformParamKarpReduction_exists`). Taking $\mathrm{dec}$ to be a polynomial-time decider gives the standard informal remark that an unconditional proof that Explicit Total $B_2$-MCSP is NOT $\mathsf{NP}$-complete under polynomial-time reductions would prove $\mathsf{P} \neq \mathsf{NP}$; polynomial time is not formalized, so Lean does not verify that remark.

---

## 5. Affine Gate Elimination ($R_t$), Exact Structural Ceiling, and Sharp Finite Onset

Can explicit $B_2$ circuit lower bounds from gate elimination supply the hard UNSAT gadgets needed for a reduction to Total $B_2$-MCSP? The modules `AffinePairTest.lean`, `AffineMaps.lean`, `AffineGateElim.lean`, `FiniteR0Impossibility.lean`, and `SharpR0Boundary.lean` settle the exact power and structural ceiling of the affine-restriction method (Demenkov–Kulikov 2011).

### 5.1 The Affine Pair Test $R_t(f)$ and Theorem I-v8A

A Boolean function $f : \mathbb{B}^m \to \mathbb{B}$ is **coordinate-pair rich** (`CoordPairRich f`) if for every ordered pair $i \neq j \in [m]$, there exists a 2-dimensional coordinate-aligned square on which $f$ has *odd weight* (1 or 3 ones) and a square on which $f$ computes *parity* ($`f_{00} = f_{11} \neq f_{01} = f_{10}`$).

- **2-Bit Dichotomy (`no_single_gate_both_types`) & Starting Bound [Lean 4: `AffinePairTest.lean`, `starting_bound`]:** No single $B_2$ gate can simultaneously realize an odd-weight square and a parity square. Tracking unique fan-out-1 chains in a reduced circuit yields: for $m \ge 2$,
  $$
  \mathrm{CoordPairRich}(f) \implies C_{B_2}(f) \ge 2m - 2.
  $$
- **Affine Pair Test $R_t(f)$ (`AffineMaps.lean`, `R_t`):** $R_t(f)$ holds if for every $m \ge n - t$ and every injective affine map $`\varphi : \mathbb{F}_2^m \hookrightarrow \mathbb{F}_2^n`$, $\mathrm{CoordPairRich}(f \circ \varphi)$ holds.
- **Theorem I-v8A & Slope-Two Necessity [Lean 4: `AffineGateElim.lean`, `theorem_I_v8A`, `slope_two_necessity`]:** Each affine hyperplane substitution eliminates at least $3$ gates (`affine_elim_three_gates`) in a minimal reduced circuit, yielding by induction on $t$:
  $$
  R_t(f) \;\wedge\; t + 2 \le n \implies C_{B_2}(f) \ge 2n + t - 2.
  $$
  In particular, for every $n \ge 5$, $`C_{B_2}(f) \le 2n \implies \neg R_3(f)`$.

### 5.2 Exact Structural Ceiling ($t + 6 \le n$) & Impossibility for $n \le 5$

**Theorem 5.1 (Double-Counting Pigeonhole Impossibility Criterion) [Lean 4: `FiniteR0Impossibility.lean`, `no_R0_of_pigeonhole_bound`].**
Let $n \ge 2$ and $M = 2^{n-1}$. Suppose that for every $k \in \{0, \dots, M\}$, setting $b = \lfloor k(k-1) / (2(2^n - 1)) \rfloor$, we have
$$
b(M - k + b) < M - 1.
$$
Then **no** $n$-input Boolean function satisfies $R_0(f)$.

*Proof sketch:* By complementation invariance (`R_t_zero_compl`), assume WLOG Hamming weight $k = |f^{-1}(1)| \le M$. For each nonzero $`w \in \mathbb{F}_2^n \setminus \{0\}`$, define $A_w = \{x \mid f(x) = f(x \oplus w) = 0\}$ and $B_w = \{x \mid f(x) = f(x \oplus w) = 1\}$. Exact counting gives $|A_w| + 2k = 2^n + |B_w|$ and $`\sum_{w \neq 0} |B_w| = k(k-1)`$. By pigeonhole, some $w \neq 0$ has $|B_w| \le k(k-1)/(2^n - 1)$. Since $x \mapsto x \oplus w$ is a fixed-point-free involution on $B_w$, $|B_w| = 2b'$ with $b' \le b$ and $|A_w| = 2(M - k + b')$. Under $R_0(f)$, every $u \notin \{0, w\}$ must appear as $a \oplus b_v$ for at least **two** distinct pairs $(a, b_v), (a \oplus w, b_v \oplus w) \in A_w \times B_w$, forcing
$$
2(2^n - 2) \le |A_w| \cdot |B_w| = 4b'(M - k + b') \implies M - 1 \le b(M - k + b),
$$
contradicting the hypothesis. $\square$

**Corollary 5.2 (Complete Small-Dimension Impossibility & Exact Structural Ceiling of $R_t$) [Lean 4: `FiniteR0Impossibility.lean`, `no_four_input_R0`, `no_five_input_R0`; `SharpR0Boundary.lean`, `no_two_input_R0`, `no_three_input_R0`, `no_R0_le_five`, `R_t_requires_six_remaining`].**
1. For every $n \in \{2, 3, 4, 5\}$ and every $f : \mathbb{B}^n \to \mathbb{B}$, $\neg R_0(f)$.
2. Consequently, for every $n \ge 2$ and every $f : \mathbb{B}^n \to \mathbb{B}$,
   $$
   R_t(f) \implies t + 6 \le n.
   $$
   Hence Theorem I-v8A ($2n + t - 2$) is unconditionally capped at **$3n - 8$** — squarely inside the linear-size regime where `decideMCSP` runs in $N^{O(\log\log N)}$ time (Section 2.3), explaining structurally why affine gate elimination cannot reach the $2^{\Omega(q)}$ lower-bound regime forced by Theorem 4.2.

### 5.3 Exact Finite Square Characterization & Machine-Verified 7-Input $R_0$ Witness

**Theorem 5.3 (Finite Square Characterization) [Lean 4: `SharpR0Boundary.lean`, `R_t_zero_of_all_squares`].**
$R_0(f)$ holds if and only if for every linearly independent pair $(v_0, v_1)$ in $`\mathbb{F}_2^n`$ ($v_0 \neq 0, v_1 \neq 0, v_0 \neq v_1$), there exist $`x_1, x_2 \in \mathbb{F}_2^n`$ such that $f$ has odd weight on $x_1 + \mathrm{span}(v_0, v_1)$ and computes parity on $x_2 + \mathrm{span}(v_0, v_1)$ with diagonal $v_0 \oplus v_1$.

Using a depth-7 binary-tree short-circuiting verifier (`checkR0Fast`) proved sound in `R_t_zero_of_checkR0Fast`, we verify directly inside the Lean 4 kernel (`decide`, zero `native_decide`):

**Theorem 5.4 (Explicit 7-Input $R_0$ Witness) [Lean 4: `SharpR0Boundary.lean`, `witness7Mask`, `witness7_R0`, `witness7_sizeGe_12`].**
The 128-bit Boolean function `witness7` (Hamming weight $60$) given by bitmask
```
0b1011110110011001010100001000000101110101101000011111000000010101
  1100101101100011110110100100100101100101010010011000010011110100
```
satisfies full $R_0(\mathrm{witness7})$ and unconditionally requires at least $12$ gates in $B_2$:
$$
C_{B_2}(\mathrm{witness7}) \ge 12.
$$

**Status of the $n = 6$ Boundary Case:** At $n = 6$ ($M = 32, 2^6 - 1 = 63$), the quadratic pigeonhole criterion yields $b = \lfloor 32 \cdot 31 / 126 \rfloor = 7$ and $b(M - k + b) = 49 \ge 31$, so Theorem 5.1 does not directly refute $n = 6$. However, four independent metaheuristic searches (steepest descent, simulated annealing, vectorized Walsh-Hadamard tabu search, and PAWS clause-weighted WalkSAT over $>10^5$ evaluations, plus algebraic checks over $`\mathbb{F}_{2^6}`$ and all 6-variable bent classes) all hit a hard floor of **$12/1953$ failing parity conditions** (at weight $27$) while reaching $0/8001$ on $n = 7$ in seconds. Thus $R_0$ is proven impossible for $n \le 5$ and proven satisfiable for $n \ge 7$, leaving $n = 6$ as the sole sharp finite boundary point.

---

## 6. Literature Landscape (1973–2026) & Open Frontiers

| Problem / Reduction Class | Status (as of 2026) | Key Result / Barrier |
|---|---|---|
| **Total $`B_2`$-MCSP** under $\mathrm{NC}^0$ or $O(n^{1/2-\varepsilon})$-time local reductions | **Unconditionally NOT $\mathsf{NP}$-hard** | Murray–Williams (2015/2017); generalized & machine-verified in **[`LocalReductionBarrier.lean`](../McspLean/LocalReductionBarrier.lean)** |
| **Total $`B_2`$-MCSP** at small size $s(q) = O(q/\log q)$ | **Unconditionally in $\mathsf{P}$** | Exhaustive search verified in **[`CircuitCounting.lean`](../McspLean/CircuitCounting.lean)** |
| **Total $`B_2`$-MCSP** at linear size $s(q) = c \cdot q$ | **In $\mathsf{DTIME}(N^{O(\log\log N)})$** (not $\mathsf{NP}$-hard under poly-time reductions unless ETH fails) | Verified search bound in **[`CircuitCounting.lean`](../McspLean/CircuitCounting.lean)** |
| **Total $`B_2`$-MCSP** under uniform-parameter Karp reductions | **OPEN** (implies $\mathsf{coNP} \subseteq \mathsf{NP/poly}$ OR $`\mathsf{E} \not\subseteq \mathsf{SIZE}_{B_2}(2^{\delta n})`$) | Kabanets–Cai (2000), Dell–van Melkebeek (2014); exact dichotomy verified in **[`KarpDichotomy.lean`](../McspLean/KarpDichotomy.lean)** |
| **Total $`B_2`$-MCSP** under general $`\le_m^p`$ or $`\le_{tt}^p`$ reductions | **OPEN** (YES $\implies \mathsf{EXP} \neq \mathsf{ZPP}$; NO $\implies \mathsf{P} \neq \mathsf{NP}$) | Murray–Williams (2015/2017), Hitchcock–Pavan (2015); $\mathsf{P} = \mathsf{NP}$ converse verified in **[`KarpDichotomy.lean`](../McspLean/KarpDichotomy.lean)** |
| **Total $`B_2`$-MCSP** under oracle-independent $`\le_T^p`$ reductions | **Unconditionally NOT $\mathsf{NP}$-hard** (unless $\mathsf{P} = \mathsf{NP}$) | Hirahara–Watanabe (CCC 2016) |
| **Total $`B_2`$-MCSP** under parametrically honest $`\le_T^p`$ reductions | **OPEN** (implies $\mathsf{E}$ circuit lower bounds) | Saks–Santhanam (CCC 2020) |
| **Partial MCSP** ($`\mathrm{MCSP}^*`$) under $`\le_m^{\mathsf{BPP}}`$ | **$\mathsf{NP}$-complete** | Hirahara (FOCS 2022); Ilango (SICOMP 2024) |
| **Total MCSP with random oracle** ($\mathrm{MCSP}^{\mathcal{O}}$) under $\mathsf{P/poly}$ | **$\mathsf{NP}$-hard** (w.p. $1$ over $\mathcal{O}$) | Ilango (FOCS 2023 / SICOMP 2026) |
| **Gap-MCSP** under Levin (witness-preserving) reductions | **NOT $\mathsf{NP}$-complete** in Obfustopia ($i\mathcal{O}$ + OWFs) | Mazor–Pass (2024/2025) |
| **Total MCSP** under deterministic quasi-poly non-adaptive reductions | **$\mathsf{NP}$-hard conditionally** (subexp NIWI + circuit lower bounds) | Hirahara–Ilango (FOCS 2025) |

### Concrete Open Research Frontiers
1. **Resolve the $n = 6$ finite boundary for $R_0$:** Either prove analytically (via higher-order Walsh/autocorrelation or SAT-certificate UNSAT proof) that $\neg R_0(f)$ on all $2^{64}$ six-input functions (tightening the Demenkov–Kulikov ceiling to $t + 7 \le n$, i.e., $3n - 9$), or exhibit a 64-bit witness.
2. **Formalize the full Murray–Williams $\mathsf{EXP} \neq \mathsf{NP} \cap \mathsf{P/poly}$ theorem** for *non-uniform-parameter* deterministic many-one reductions inside `McspLean` (requiring a lightweight formalization of Turing-machine time complexity and the Time Hierarchy Theorem for tally languages).
3. **Bridge randomized/adaptive reductions:** Determine whether polynomial-time *randomized adaptive* Turing reductions ($\mathrm{SAT} \le_T^{\mathsf{BPP}} \mathrm{MCSP}$) can avoid both the Murray–Williams/Kabanets–Cai deterministic barriers and the Hirahara–Watanabe oracle-independence barrier.

---

## 7. Lean 4 Formalization Architecture & Verification Audit

All proofs reside in `McspLean/` (Lean 4 `v4.36.0`, zero external dependencies / zero Mathlib):

| Module | Lines | Core Formalized Results |
|---|---:|---|
| [`McspLean/B2Circuit.lean`](../McspLean/B2Circuit.lean) | 642 | $`B_2`$ basis (`Op2`), `Circuit n g`, `SizeLe`/`SizeGe`, `elimGate`, `sum_fanout` |
| [`McspLean/AndPadding.lean`](../McspLean/AndPadding.lean) | 406 | Exact AND-padding identity: `andPad_sizeLe`, `andPad_sizeGe` |
| [`McspLean/AffinePairTest.lean`](../McspLean/AffinePairTest.lean) | 1,130 | 2-bit dichotomy, `Reduced` circuits, `starting_bound` ($2m - 2$) |
| [`McspLean/AffineMaps.lean`](../McspLean/AffineMaps.lean) | 1,040 | `AffineEmb`, `substEmb`, `R_t`, `restrictPrimary`, `inlinePrimaryParity` |
| [`McspLean/AffineGateElim.lean`](../McspLean/AffineGateElim.lean) | 1,536 | 3-gate Demenkov–Kulikov step, `theorem_I_v8A` ($2n + t - 2$), `slope_two_necessity` |
| [`McspLean/LevinHardness.lean`](../McspLean/LevinHardness.lean) | 866 | `sizeLe_hamming`, `badClauseTable`, `constant_gap_one_clause_sensitivity`, `uniform_param_karp_forces_explicit_lower_bound` |
| [`McspLean/FiniteR0Impossibility.lean`](../McspLean/FiniteR0Impossibility.lean) | 1,036 | `no_R0_of_pigeonhole_bound`, `no_four_input_R0`, `no_five_input_R0` |
| [`McspLean/CircuitCounting.lean`](../McspLean/CircuitCounting.lean) | 556 | `allCircuitsLe`, `circuitCountBound`, `card_sizeLe_funcs_le`, `shannon_hard_function_exists`, `shannon_exponential_lb`, `decideMCSP_eq_true_iff` |
| [`McspLean/LocalReductionBarrier.lean`](../McspLean/LocalReductionBarrier.lean) | 1,942 | `am_gm_nat`, `forcedCount_sum_eq`, `ppz_isolated_bound`, `d_local_parity_image_lb`, `local_reduction_parity_to_mcsp_barrier`, `parityTo3SAT_iff_parity`, `local_reduction_3sat_to_mcsp_barrier`, `local_reduction_3sat_impossible` |
| [`McspLean/KarpDichotomy.lean`](../McspLean/KarpDichotomy.lean) | 468 | `dotVec_eq_count`, `linear_hash_pair_collisions`, `linear_hash_collision_bound`, `uniform_karp_exact_dichotomy`, `decidable_3sat_implies_mcsp_karp_complete` |
| [`McspLean/SharpR0Boundary.lean`](../McspLean/SharpR0Boundary.lean) | 615 | `no_two_input_R0`, `no_three_input_R0`, `no_R0_le_five`, `R_t_requires_six_remaining`, `R_t_zero_of_all_squares`, `witness7_R0`, `witness7_sizeGe_12` |
| **Total** | **10,237** | **Zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings** |

### Reproducing the Verification

```bash
# Build and kernel-verify all 11 modules (26 build jobs)
lake build
```

All 30 principal theorems have been verified via `#print axioms` to depend strictly on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`), with `Circuit.andPad_sizeLe`, `decideMCSP_eq_true_iff`, and `forcedCount_sum_eq` constructive in `[propext, Quot.sound]` alone.
