# Levin's 50-Year Question: Unconditional Barriers, Local-Reduction Impossibility, Karp Dichotomies, and Sharp Affine Lower-Bound Boundaries for Explicit Total $`B_2`$-MCSP

This document records the historical Version 17 milestone. [Current master](../../monograph/README.md) · [Current verification ledger](../../monograph/verification.md)

> [!IMPORTANT]
> **Archived notes — read together with [Scope & Errata](README.md#scope--errata).** Only statements that name a Lean theorem are machine-checked, and only exactly as stated in Lean. All other claims here, including every complexity-class interpretation, are unverified prose.

> **Status:** Complete self-contained research monograph paired with a zero-dependency Lean 4 formalization (`McspLean`, 11 modules, 10,237 lines, Lean `v4.36.0`). Every theorem marked **[Lean 4]** below is machine-checked with zero `sorry`, zero `native_decide`, zero custom axioms, and audited `#print axioms` depending exclusively on Lean's standard logical axioms `[propext, Classical.choice, Quot.sound]`.

---

## Abstract

Since Leonid Levin delayed publishing his foundational 1973 paper on universal search problems in hopes of proving that circuit minimization is $`\mathsf{NP}`$-complete, the **Minimum Circuit Size Problem** ($\mathrm{MCSP}$) has stood as one of theoretical computer science's deepest open questions: Is Explicit Total $\mathrm{MCSP}$ $`\mathsf{NP}`$-complete?

This monograph gives a self-contained mathematical exposition and machine-verified Lean 4 formalization establishing both **why an unconditional resolution in either direction collides with Millennium-grade complexity barriers** and **what can be settled unconditionally right now** over the full binary basis $`B_2`$:

1. **Unconditional Impossibility of Local Reductions to Exact Total $`B_2`$-MCSP (No Gap Needed):** Via self-contained proofs of pure-natural-number AM-GM, an exact binary decision-tree forced-bit identity, permutation transposition symmetry, the **Paturi–Pudlák–Zane (PPZ) Satisfiability Coding Lemma** ($`|F|^d \le 2^{n(d-1)}`$), exact $`B_2`$-circuit enumeration, and a 1-local Tseitin reduction from $`\mathrm{PARITY}_n`$ to `3-SAT`, we prove unconditionally that no $`d`$-clause-local exact many-one reduction from $`(n+1)`$-variable, $`(2n+2)`$-clause `3-SAT` to $`q`$-input Exact Total $`B_2`$-MCSP with $`L`$-clause-local budget and baseline UNSAT circuit complexity $\le U$ ($q + U \le 2^q$) can exist whenever
   $`\displaystyle L + d + d(2q + 4)U \lt n.`$
   The inequality applies when each output has a fixed support, the budget has a fixed support, and the baseline bound holds. The discussion following Theorem 3.6 distinguishes this criterion from the adaptive time lower bound of Murray and Williams.
2. **Complete Two-Sided Barrier on Uniform-Parameter Karp Reductions:**
   - **Positive-direction barrier.** At every $v\ge3$, $m\ge8$, and $T\ge1$, if the common budget $s\ge T$, the explicit UNSAT table $`f_{\mathrm{triv}}=R(\mathrm{trivUnsat3CNF}_{v,m})`$ and any function restricting to it require at least $T+1$ gates. If $s\lt T$, set $B=\mathrm{circuitCountBound}(q,T-1)$. A random $`L`$-row binary matrix preserves all positive instances and gives false positives with probability at most $1/4$ on each negative instance when $2^L\ge4B$. Section 4.2 gives the complexity consequences for a single polynomial-time reduction across parameter pairs.
   - **Negative-direction barrier ($\mathsf{P} = \mathsf{NP}$ converse):** Any decider for `3-SAT` yields a constant-parameter $(q = 2, s = 0)$ uniform Karp reduction to Exact Total $`B_2`$-MCSP. Hence proving unconditionally that Total $`B_2`$-MCSP is *not* $`\mathsf{NP}`$-complete implies $\mathsf{P} \neq \mathsf{NP}$.
3. **Exact $`B_2`$ Counting, Exponential Shannon Lower Bounds, & Linear-Size MCSP Tractability:** We give a complete computable enumeration of all $`B_2`$-circuits of size $\le s$ bounded by $\mathrm{circuitCountBound}(q, s) = (s+1) \cdot 2(q+s+1) \cdot (16(q+s)^2)^s$, prove Shannon's exponential lower bound by counting ($`\forall q \ge 6,\; \exists f : \{0,1\}^q \to \{0,1\},\; C_{B_2}(f) \ge \lfloor 2^q / (4q) \rfloor + 1`$), and verify an exact computable decision procedure `decideMCSP` certifying $`\mathrm{MCSP}[s(q)] \in \mathsf{P}`$ for $s = O(q / \log q)$ and $`\mathrm{MCSP}[c \cdot q] \in \mathsf{DTIME}(N^{O(\log\log N)})`$ ($N = 2^q$) for all linear size regimes (so linear-size Total $`B_2`$-MCSP cannot be $`\mathsf{NP}`$-complete under poly-time reductions unless ETH fails).
4. **Structural Sensitivity & Counterexamples:** We establish the exact Hamming-Lipschitz bound $`|C_{B_2}(f) - C_{B_2}(g)| \le q \cdot d_H(f, g)`$, an unconditional constant-gap one-clause sensitivity lower bound, and a block-balanced UNSAT 3-SAT clause-presence table $`f(a,b,c,\sigma) = \sigma_0 \oplus b_0`$ of exact $`B_2`$ complexity $1$.
5. **Affine gate elimination and its finite onset.** For $t+2\le n$, the Demenkov–Kulikov criterion $`R_t(f)`$ implies $`C_{B_2}(f)\ge 2n+t-2`$. In particular, circuits of size at most $2n$ fail $`R_3`$ for $n\ge5$. At arities $n\ge2$, $`R_t`$ requires $t+6\le n$, capping the certified bound at $3n-8$. Lean rules out $`R_0`$ for $2\le n\le5$ and checks a seven-input witness of circuit complexity at least 12. The least possible arity among $n\ge2$ is six or seven.

---

## 1. Formal Circuit Model, Exact Total MCSP, and Basic Surgery

### 1.1 Full Binary Basis ($`B_2`$) Circuits

Let $`\mathbb{B} = \{0, 1\}`$ (`Bool`) and $`[n] = \{0, 1, \dots, n-1\}`$ (`Fin n`).

- **Binary basis $`B_2`$ (`Op2`):** All $16$ binary Boolean operations $\mathrm{op} : \mathbb{B}^2 \to \mathbb{B}$, partitioned into three disjoint classes:
  - *XOR-type* (`isXor`): $a \oplus b$ and $\neg(a \oplus b)$ ($2$ operations);
  - *Nonlinear* (`isNonlinear`): odd truth-table weight, i.e., $\mathrm{op}(0,0) \oplus \mathrm{op}(0,1) \oplus \mathrm{op}(1,0) \oplus \mathrm{op}(1,1) = 1$ ($8$ AND/OR-type operations, each canalizing on both inputs);
  - *Degenerate* (`isDegenerate`): constant or unary operations ($6$ operations).
- **Acyclic $`B_2`$ circuit (`Circuit n g`):** Consists of $g$ fan-in-2 gates indexed by $`k \in [g]`$, where gate $k$ specifies $`\mathrm{op}_k \in B_2`$ and two earlier wires $`\ell_k, r_k \in [n + k]`$ (primary inputs occupy wires $0, \dots, n-1$, gate $k$ outputs wire $n + k$), together with a circuit output `OutRef n g` that is either a free constant $b \in \mathbb{B}$ or a (possibly negated) wire $`w \in [n + g]`$.
- **Exact $`B_2`$ complexity:**
  - `SizeLe f s` ($`\iff C_{B_2}(f) \le s`$): $`\exists g \le s,\; \exists c \in \mathrm{Circuit}(n, g),\; \forall x \in \mathbb{B}^n,\; c(x) = f(x)`$.
  - `SizeGe f s` ($`\iff C_{B_2}(f) \ge s`$): $`\forall g,\; \forall c \in \mathrm{Circuit}(n, g),\; (\forall x,\; c(x) = f(x)) \implies s \le g`$.

**Definition 1.1 (Explicit Total $`B_2`$-MCSP).** Given the complete $`2^q`$-bit truth table of a total Boolean function $f : \mathbb{B}^q \to \mathbb{B}$ and a budget $s \in \mathbb{N}$ (in unary or binary, since $s \le 2^q$), decide whether $`C_{B_2}(f) \le s`$.

### 1.2 Gate-Deletion Surgery, Pin Counting, AND-Padding, and Hamming-Lipschitz Stability

The core structural lemmas on $`B_2`$ circuits formalized in `McspLean` are:

- **Unified Gate Deletion (`elimGate`) [Lean 4: `B2Circuit.lean`, `evalWire_elimGate`]:** Deleting gate $k$ and replacing wire $n + k$ by either a constant `WireRep.const b` (absorbing it via `fixLeftOp`/`fixRightOp` into downstream gates) or an earlier (possibly negated) wire `WireRep.wire w neg` (absorbing `neg` via `absorbLeft`/`absorbRight`) produces a circuit of size $g - 1$ preserving all wire semantics whenever wire $n + k$ equals its replacement or has fan-out $0$.
- **Exact Pin-Count Identity [Lean 4: `B2Circuit.lean`, `sum_fanout`]:**
  $`\displaystyle \sum_{w \in [n + g]} \mathrm{fanout}_c(w) = 2g.`$
- **Exact AND-Padding Identity (Theorem I-v7A) [Lean 4: `AndPadding.lean`, `andPad_sizeLe`, `andPad_sizeGe`]:** For every non-constant Boolean function $f : \mathbb{B}^q \to \mathbb{B}$, appending a fresh variable $z$ via $F(x, z) = f(x) \wedge z$ increases exact $`B_2`$-complexity by strictly $1$:
  $`\displaystyle C_{B_2}(f \wedge z) = C_{B_2}(f) + 1.`$
  *Proof idea:* Upper bound adds one final AND gate. For the lower bound, since $f$ is non-constant, $z$ must feed at least one gate $k$ of any circuit $c$ computing $f \wedge z$. Restricting $z = 1$ yields a circuit $`c_1`$ of size $g$ computing $f$ in which gate $k$ becomes degenerate and can be eliminated via `elimGate`, giving $`C_{B_2}(f) \le g - 1`$. $\square$
- **Point-Toggle & Hamming-Lipschitz Theorem [Lean 4: `LevinHardness.lean`, `sizeLe_toggle`, `sizeLe_hamming`, `circuit_lipschitz_gap`]:** For any $q \ge 1$ and $a \in \mathbb{B}^q$, the point indicator $`\mathbb{1}[x = a]`$ has a $`B_2`$ circuit of size $q - 1$ (`pointIndicatorCircuit`). XORing it with $c$ flips a single truth-table row at cost $+q$ gates. Inducting over the Hamming support $`\{x \mid f(x) \neq g(x)\}`$ gives, for all $f, g : \mathbb{B}^q \to \mathbb{B}$:
  $`\displaystyle |C_{B_2}(f) - C_{B_2}(g)| \le q \cdot d_H(f, g).`$

---

## 2. Exact $`B_2`$-Circuit Enumeration, Shannon's Exponential Lower Bound, and Complexity of $`\mathrm{MCSP}[s(q)]`$

### 2.1 Complete Computable Enumeration & YES-Set Sparsity

In `McspLean/CircuitCounting.lean`, we construct explicit, complete lists `allCircuits q g` and `allCircuitsLe q s` enumerating every syntactic $`B_2`$-circuit on $q$ inputs with exactly $g$ (resp. at most $s$) gates.

**Lemma 2.1 (Exact Syntactic Count & Closed-Form Bound) [Lean 4: `CircuitCounting.lean`, `length_allCircuits`, `length_allCircuitsLe_le`].**
The number of syntactic $`B_2`$ circuits on $q$ inputs with $g$ gates is
```math
N(q, g) = 2(q + g + 1) \prod_{k=0}^{g-1} 16(q + k)^2 \le 2(q + g + 1) \cdot \left(16(q + g)^2\right)^g.
```
Summing over $`g \in \{0, \dots, s\}`$ gives the closed-form upper bound
```math
\mathrm{circuitCountBound}(q, s) := (s + 1) \cdot 2(q + s + 1) \cdot \left(16(q + s)^2\right)^s.
```
Whenever $q + s + 1 \le 2^q$, we have the clean power-of-two bound (`circuitCountBound_le_pow2`):
```math
\mathrm{circuitCountBound}(q, s) \le 2^{(2q + 4)s + 2q + 1}.
```

**Theorem 2.2 (YES-Set Sparsity) [Lean 4: `CircuitCounting.lean`, `card_sizeLe_funcs_le`].**
Any duplicate-free set $L$ of $`q`$-input Boolean functions computable in $\le s$ gates satisfies
```math
|L| \le \mathrm{circuitCountBound}(q, s).
```

*Proof:* Every $f \in L$ is the image under $c \mapsto \mathrm{eval}(c)$ of some $(g, c) \in \mathrm{allCircuitsLe}(q, s)$. By the pigeonhole covering lemma (`nodup_length_le_of_cover'`), $|L| \le |\mathrm{allCircuitsLe}(q, s)| \le \mathrm{circuitCountBound}(q, s)$. $\square$

### 2.2 Shannon's Existence Theorem & Explicit Exponential Lower Bound

Constructing the duplicate-free complete enumeration `allBoolFuns q` of all $2^{2^q}$ Boolean functions on $\mathbb{B}^q$ yields:

**Theorem 2.3 (Shannon's Existence Theorem) [Lean 4: `CircuitCounting.lean`, `shannon_hard_function_exists`].**
If $\mathrm{circuitCountBound}(q, s) \lt 2^{2^q}$, then there exists $f : \mathbb{B}^q \to \mathbb{B}$ with $`C_{B_2}(f) \ge s + 1`$.

**Corollary 2.4 (Explicit Exponential Shannon Lower Bound) [Lean 4: `CircuitCounting.lean`, `shannon_exponential_lb`].**
For every $q \ge 6$, there exists $f : \mathbb{B}^q \to \mathbb{B}$ satisfying
```math
C_{B_2}(f) \ge \left\lfloor \frac{2^q}{4q} \right\rfloor + 1.
```

*Proof:* Set $s = \lfloor 2^q / (4q) \rfloor$. For all $q \ge 6$, induction gives $8q + 8 \lt 2^q$. Since $2q + 4 \le 3q$ and $4q s \le 2^q$, we have $q + s + 1 \le 2^q$ and
```math
(2q + 4)s + 2q + 1 \le 3qs + 2q + 1 \le \frac{3}{4} 2^q + \frac{1}{4} 2^q - 1 \lt 2^q,
```
so $\mathrm{circuitCountBound}(q, s) \le 2^{(2q+4)s + 2q + 1} \lt 2^{2^q}$. Apply Theorem 2.3. $\square$

### 2.3 Verified Exact Decision Procedure & Complexity Across Threshold Regimes

Define `decideMCSP q s f : Bool` by exhaustively checking `circuitMatches c f` across `allCircuitsLe q s`.

**Theorem 2.5 (Exact Decider Soundness & Completeness) [Lean 4: `CircuitCounting.lean`, `decideMCSP_eq_true_iff`].**
```math
\mathrm{decideMCSP}(q, s, f) = \mathrm{true} \iff C_{B_2}(f) \le s.
```

Let $N=2^q$. Forward evaluation checks each candidate on all $N$ input rows. Including input, gate and output indices, this search takes $`N\,2^{O((s+1)\log(q+s+2))}`$ bit operations. This yields the following bounds for small and linear thresholds.

| Threshold Regime $s(q)$ ($N = 2^q$) | Exhaustive Search Space $\mathrm{circuitCountBound}(q, s)$ | Complexity Consequence |
|---|---|---|
| $`s(q) \le \alpha \cdot \frac{q}{\log_2 q}`$ | $2^{O(q)} = \mathrm{poly}(N)$ | **Unconditionally in $`\mathsf{P}`$** (not $`\mathsf{NP}`$-complete unless $\mathsf{P} = \mathsf{NP}$) |
| $s(q) = c \cdot q$ (linear size, e.g., $`2q`$–$`3q`$) | $2^{O(q \log q)} = N^{O(\log\log N)}$ | **Unconditionally in $`\mathsf{DTIME}(N^{O(\log\log N)})`$** (cannot be $`\mathsf{NP}`$-complete under poly-time reductions unless $\mathsf{NP} \subseteq \mathsf{DTIME}(n^{O(\log\log n)})$, refuting ETH) |
| $s(q) = \mathrm{poly}(q)$ | $2^{\mathrm{poly}(\log N)}$ | **Unconditionally in $`\mathsf{QP}`$** (refutes ETH if $`\mathsf{NP}`$-hard under poly-time reductions) |
| $s(q) = 2^{\varepsilon q} = N^{\varepsilon}$ | $2^{\tilde{O}(N^{\varepsilon})}$ | Consistent with ETH; this is the sole regime compatible with polynomial-time $`\mathsf{NP}`$-hardness under standard conjectures |

---

## 3. Unconditional Impossibility of Local Reductions to Exact Total $`B_2`$-MCSP

Most classical $`\mathsf{NP}`$-completeness proofs (Cook–Levin, Karp, Tseitin) are *local* reductions: each output bit depends on $O(1)$ input bits, or is computed in sublinear time per bit. We prove **unconditionally** — with **zero unproven hypotheses** and **zero approximation gap** (for *exact* Total $`B_2`$-MCSP!) — that local reductions cannot reduce $`\mathrm{PARITY}_n`$ or `3-SAT` to Total $`B_2`$-MCSP.

Our proof uses five self-contained building blocks, every one formalized from scratch in `McspLean/LocalReductionBarrier.lean`.

### 3.1 Pure-Natural-Number AM-GM via Discrete Balancing

**Lemma 3.1 (Discrete AM-GM) [Lean 4: `LocalReductionBarrier.lean`, `am_gm_nat`].**
For every finite list of natural numbers $`a_1, \dots, a_N \in \mathbb{N}`$,
```math
N^N \prod_{j=1}^{N} a_j \le \left(\sum_{j=1}^{N} a_j\right)^N.
```

*Proof:* Set $`S = \sum_{j=1}^N a_j`$ and scale each entry to $`b_j = N a_j`$, so $`\sum_{j=1}^N b_j = N S`$ and $`\prod b_j = N^N \prod a_j`$. We prove $`\prod_{j=1}^N b_j \le S^N`$ by induction on the mismatch count $`m(b) = |\{j \mid b_j \neq S\}|`$:
- If $m(b) = 0$, every $`b_j = S`$ and $`\prod b_j = S^N`$.
- Otherwise, since $`\sum b_j = NS`$, there exist indices with $`b_i \lt S`$ and $`b_j \gt S`$. Writing $`S = b_i + d_1`$ and $`b_j = S + d_2`$ ($`d_1, d_2 \ge 1`$), replacing $`(b_i, b_j)`$ by $`(S, b_i + b_j - S)`$ preserves $`\sum b_k = NS`$, strictly reduces $m(b)$ by at least $1$, and satisfies
  $`\displaystyle S(b_i + b_j - S) - b_i b_j = (b_i + d_1)(b_i + d_2) - b_i(b_i + d_1 + d_2) = d_1 d_2 \gt 0.`$
  By induction $`\prod b_k \le \prod b'_k \le S^N`$. $\square$

### 3.2 Exact Binary Decision-Tree Forced-Bit Identity

For any variable ordering $`\pi = (v_1, \dots, v_n)`$ of $`[n]`$, any nonempty subset $F \subseteq \mathbb{B}^n$, and any $x \in F$, let $f(\pi, F, x)$ (`forcedCount`) count the steps $`t \in [n]`$ at which $`x_{v_t}`$ is *forced* inside $F$ given the prefix $`(x_{v_1}, \dots, x_{v_{t-1}})`$ — i.e., no $y \in F$ agrees with $x$ on $`\{v_1, \dots, v_{t-1}\}`$ while taking $`y_{v_t} = \neg x_{v_t}`$.

**Lemma 3.2 (Exact Binary Decision-Tree Identity) [Lean 4: `LocalReductionBarrier.lean`, `forcedCount_sum_eq`].**
For every nonempty duplicate-free $F \subseteq \mathbb{B}^n$ and every ordering $\pi$ separating $F$,
```math
\sum_{x \in F} 2^{f(\pi, F, x)} = 2^{|\pi|}.
```

*Proof:* Induction on $|\pi|$. If $|\pi| = 0$, $|F| = 1$ and $2^0 = 1$. For $\pi = v :: \pi'$, partition $`F = F_0 \sqcup F_1`$ by the value of coordinate $v$:
- If both $`F_0, F_1 \neq \emptyset`$, step $v$ is not forced for any $x \in F$, so the sum equals $`\sum_{x \in F_0} 2^{f(\pi', F_0, x)} + \sum_{x \in F_1} 2^{f(\pi', F_1, x)} = 2^{|\pi'|} + 2^{|\pi'|} = 2^{|\pi'| + 1}`$.
- If only one branch (say $`F_0`$) is nonempty, step $v$ is forced for every $`x \in F_0`$, contributing a factor of $2$, so the sum equals $`2 \cdot \sum_{x \in F_0} 2^{f(\pi', F_0, x)} = 2 \cdot 2^{|\pi'|} = 2^{|\pi'|+1}`$. $\square$

### 3.3 The Paturi–Pudlák–Zane (PPZ) Satisfiability Coding Lemma

Call $F \subseteq \mathbb{B}^n$ **$`d`$-locally isolated** ($d \ge 1$) if for every $x \in F$ and every coordinate $`i \in [n]`$, there exists a dependency subset $`S_i \subseteq [n]`$ with $`i \in S_i`$ and $`|S_i| \le d`$ such that no $y \in F$ agrees with $`x \oplus e_i`$ on $`S_i`$.

**Theorem 3.3 (PPZ Satisfiability Coding Lemma for $`d`$-Locally Isolated Sets) [Lean 4: `LocalReductionBarrier.lean`, `ppz_isolated_bound`].**
If $F \subseteq \mathbb{B}^n$ is $`d`$-locally isolated ($d \ge 1$), then
```math
|F|^d \le 2^{n(d - 1)} \qquad \left(\text{equivalently } |F| \le 2^{n - n/d}\right).
```

*Proof:* Let $`P = S_n`$ be the set of all permutations of $`[n]`$ (with $|P| \gt 0$). Fix any $x \in F$ and its certificates $`\{S_i\}_{i \in [n]}`$.
1. **Forced-bit lower bound (`forcedCount_ge_critForcedCount`):** Whenever coordinate $i$ appears *last* among $`S_i`$ in $\pi$, all $`j \in S_i \setminus \{i\}`$ precede $i$ in $\pi$, so any $y \in F$ matching $x$ on the prefix already matches $x$ on $`S_i \setminus \{i\}`$ and must therefore satisfy $`y_i = x_i`$. Thus $`f(\pi, F, x) \ge \sum_{i \in [n]} \mathbb{1}[i \text{ last in } S_i \text{ under } \pi]`$.
2. **Transposition symmetry (`perm_last_count_ge`):** Deduplicating $`S_i`$ to $`S'_i`$ ($`|S'_i| \le d`$), for every $`u \in S'_i`$ the transposition swapping $u$ and $i$ is an involution on $P$ bijectively mapping $`\{\pi \in P \mid u \text{ last in } S'_i\}`$ onto $`\{\pi \in P \mid i \text{ last in } S'_i\}`$. Since every $\pi \in P$ has a last element in $`S'_i`$,
   $`\displaystyle |P| \le |S'_i| \cdot |\{\pi \in P \mid i \text{ last in } S_i\}| \le d \cdot |\{\pi \in P \mid i \text{ last in } S_i\}|.`$
   Summing over all $`i \in [n]`$ gives
   $`\displaystyle d \sum_{\pi \in P} f(\pi, F, x) \ge n \cdot |P|.`$
3. **AM-GM bound:** Let $`S(x) := \sum_{\pi \in P} 2^{f(\pi, F, x)}`$. Applying Lemma 3.1 to $`\{2^{f(\pi, F, x)}\}_{\pi \in P}`$ and raising to the $`d`$-th power yields
   $`\displaystyle S(x)^{d |P|} \ge |P|^{d |P|} \cdot 2^{d \sum_\pi f(\pi, F, x)} \ge |P|^{d |P|} \cdot 2^{n |P|} = \left(|P|^d \cdot 2^n\right)^{|P|}.`$
   By strict monotonicity of $a \mapsto a^{|P|}$ (`le_of_pow_le_pow`), $S(x)^d \ge |P|^d \cdot 2^n$ for every $x \in F$.
4. **Averaging via Decision-Tree Identity:** By Lemma 3.2,
   $`\displaystyle \sum_{x \in F} S(x) = \sum_{\pi \in P} \sum_{x \in F} 2^{f(\pi, F, x)} = |P| \cdot 2^n.`$
   Choosing $`x^* \in F`$ minimizing $S(x)$ gives $`|F| \cdot S(x^*) \le |P| \cdot 2^n`$. Raising to the $`d`$-th power and substituting $`S(x^*)^d \ge |P|^d \cdot 2^n`$:
   $`\displaystyle |F|^d \cdot |P|^d \cdot 2^n \le |F|^d \cdot S(x^*)^d \le |P|^d \cdot 2^{dn}.`$
   Cancelling $|P|^d \cdot 2^n \gt 0$ gives $|F|^d \le 2^{n(d-1)}$. $\square$

### 3.4 $`d`$-Local Image Lower Bound & Unconditional Exact Total $`B_2`$-MCSP Barrier

Say a truth-table map $R : \mathbb{B}^n \to (\mathbb{B}^q \to \mathbb{B})$ is **$`d`$-local** (`IsDLocalTable d R`) if every output entry $y \in \mathbb{B}^q$ depends on at most $d$ coordinates of $x \in \mathbb{B}^n$.

**Theorem 3.4 ($`d`$-Local Image Lower Bound for $`\mathrm{PARITY}_n`$) [Lean 4: `LocalReductionBarrier.lean`, `d_local_parity_image_lb`].**
Let $n, d \ge 1$. If $R : \mathbb{B}^n \to (\mathbb{B}^q \to \mathbb{B})$ is $`d`$-local and separates $`\mathrm{PARITY}_n^{-1}(1)`$ from $`\mathrm{PARITY}_n^{-1}(0)`$, then the set of distinct YES truth tables $`Y = R(\mathrm{PARITY}_n^{-1}(1))`$ satisfies
```math
2^{n - d} \le |Y|^d.
```

*Proof:* For each $z \in Y$, consider its fiber $`F_z = \{x \in \mathrm{PARITY}_n^{-1}(1) \mid R(x) = z\}`$. For any $`x \in F_z`$ and $`i \in [n]`$, $`\mathrm{PARITY}_n(x \oplus e_i) = 0`$, so $`R(x \oplus e_i) \neq z = R(x)`$. Thus some output bit $`y_0 \in \mathbb{B}^q`$ satisfies $`R(x)(y_0) \neq R(x \oplus e_i)(y_0)`$. Its $`d`$-local dependency set $`S_{y_0}`$ must contain $i$, has $`|S_{y_0}| \le d`$, and rules out any $`u \in F_z`$ agreeing with $`x \oplus e_i`$ on $`S_{y_0}`$. Hence $`F_z`$ is $`d`$-locally isolated, so $`|F_z|^d \le 2^{n(d-1)}`$ by Theorem 3.3. Since $`\sum_{z \in Y} |F_z| = |\mathrm{PARITY}_n^{-1}(1)| = 2^{n-1}`$, choosing $`z_{\max} \in Y`$ maximizing $`|F_z|`$ gives
```math
2^{d(n-1)} = (2^{n-1})^d \le |Y|^d \cdot |F_{z_{\max}}|^d \le |Y|^d \cdot 2^{n(d-1)}.
```
Cancelling $2^{n(d-1)}$ leaves $2^{n-d} \le |Y|^d$. $\square$

**Theorem 3.5 (Unconditional Local-Reduction Barrier for Exact Total $`B_2`$-MCSP) [Lean 4: `LocalReductionBarrier.lean`, `local_reduction_parity_to_mcsp_barrier`].**
Let $`x \mapsto (f_x, s(x))`$ be any exact many-one reduction from $`\mathrm{PARITY}_n`$ to $`q`$-input Exact Total $`B_2`$-MCSP such that every truth-table bit $`f_x(y)`$ is $`d`$-local ($d \ge 1$) and the budget $s(x)$ depends on a set $`S_{\mathrm{bud}}`$ of at most $L$ coordinates ($L + 1 \le n$). If the baseline UNSAT truth table $`f_{0^n}`$ satisfies $`C_{B_2}(f_{0^n}) \le U`$, then
```math
2^{n - L - d} \le \left(\mathrm{circuitCountBound}(q, U - 1)\right)^d.
```

*Proof:* Fix all coordinates in $`S_{\mathrm{bud}}`$ to $0$, leaving $n' \ge n - L \ge 1$ free coordinates. On this subcube, $`\mathrm{PARITY}_n`$ restricts to $`\mathrm{PARITY}_{n'}`$, $0^{n'}$ maps to $0^n$, $`s(x) \equiv s_0 = s(0^n)`$ is constant, and $`f_x`$ remains $`d`$-local. Because $0^n$ is a NO instance, $`C_{B_2}(f_{0^n}) \ge s_0 + 1`$, so $`s_0 \le U - 1`$. Every YES image $z \in Y'$ on the subcube has $`C_{B_2}(z) \le s_0 \le U - 1`$, so by Theorem 2.2, $|Y'| \le \mathrm{circuitCountBound}(q, U - 1)$. Combining with Theorem 3.4 gives $2^{n - L - d} \le 2^{n' - d} \le |Y'|^d \le (\mathrm{circuitCountBound}(q, U - 1))^d$. $\square$

### 3.5 Lifting Directly to `3-SAT` via 1-Local Tseitin Reduction

Define the explicit `3-CNF` formula `parityTo3SAT x` on $n + 1$ variables $`z_0, \dots, z_n`$ and $2n + 2$ clauses:
- $`( \neg z_0 \vee \neg z_0 \vee \neg z_0 )`$ and $`( z_n \vee z_n \vee z_n )`$;
- For each $`i \in [n]`$: clauses encoding $`z_{i+1} = z_i \oplus x_i`$, namely
  $`\displaystyle A_i(x_i) = (\ell(z_i, x_i) \vee z_{i+1} \vee z_{i+1}), \qquad B_i(x_i) = (\ell(z_i, \neg x_i) \vee \neg z_{i+1} \vee \neg z_{i+1}),`$
  where $\ell(z, 1) = z$ and $\ell(z, 0) = \neg z$.

Each clause depends on **at most one** bit of $x$, and $`\mathrm{parityTo3SAT}(x) \in \mathrm{3SAT} \iff \mathrm{PARITY}_n(x) = 1`$ (`parityTo3SAT_iff_parity`). Composing with Theorem 3.5 and Lemma 2.1 (`circuitCountBound_le_pow2`) yields our flagship unconditional impossibility theorem:

**Theorem 3.6 (Closed-Form Unconditional Impossibility of Local `3-SAT` $\to$ Exact Total $`B_2`$-MCSP Reductions) [Lean 4: `LocalReductionBarrier.lean`, `local_reduction_3sat_to_mcsp_barrier`, `local_reduction_3sat_impossible`].**
No $`d`$-clause-local exact many-one reduction from $`(n+1)`$-variable, $`(2n+2)`$-clause `3-SAT` to $`q`$-input Exact Total $`B_2`$-MCSP whose budget depends on at most $L$ clauses and whose baseline UNSAT truth table $`f_{\mathrm{parityTo3SAT}(0^n)}`$ has circuit size $\le U$ ($q + U \le 2^q$) can exist whenever
```math
L + d + d(2q + 4)U \lt n.
```

**Scope of Theorem 3.6.**
- For $d=O(1)$, $L,q=O(\log n)$ and $U=\mathrm{polylog}(n)$ with $q+U\le2^q$, the displayed inequality holds for all sufficiently large $n$. Each output bit has a set of at most $d$ supporting input clauses that works for every formula. Polynomial-time uniformity permits a circuit family to hardwire polynomial-time printable output bits and alone gives no polylogarithmic bound on the baseline complexity.
- A machine can read $k$ address bits and one selected data bit while its output depends on all $2^k$ data bits. Thus adaptive query depth alone gives no fixed support of the same size. Murray and Williams separately proved that PARITY has no reduction to MCSP in their $\mathrm{TIME}(n^\delta)$ reduction model for $\delta\lt 1/2$. [Murray and Williams, Theorem 1.3](https://www.theoryofcomputing.org/articles/v013a004/v013a004.pdf)

---

## 4. Complete Two-Sided Barrier on Uniform-Parameter Karp Reductions

What about *global* polynomial-time many-one reductions (`UniformParamKarpReduction`), where output arity $q(v, m)$ and budget $s(v, m)$ depend only on the input dimensions $(v, m)$?

### 4.1 Exact $`\mathbb{F}_2`$ Linear Hash Isolation Lemma

For a Boolean matrix $`A \in \mathbb{F}_2^{L \times N}`$ and $`x \in \mathbb{F}_2^N`$, define the linear hash $`h_A(x) = Ax \in \mathbb{F}_2^L`$ (`applyHash`).

**Theorem 4.1 (Exact $`\mathbb{F}_2`$ Linear Hash Isolation) [Lean 4: `KarpDichotomy.lean`, `dotVec_eq_count`, `linear_hash_pair_collisions`, `linear_hash_collision_bound`].**
Let $N \ge 1$, $`Y \subseteq \mathbb{F}_2^N`$, and $x \notin Y$.
1. For any fixed $y \neq x$, flipping one coordinate $`i_0`$ where $`x_{i_0} \neq y_{i_0}`$ is a fixed-point-free involution showing $`\Pr_{r \in \mathbb{F}_2^N}[\langle r, x \rangle = \langle r, y \rangle] = \frac{1}{2}`$, hence over all $2^{LN}$ matrices $`A \in \mathbb{F}_2^{L \times N}`$, exactly $(2^{N-1})^L$ matrices satisfy $Ax = Ay$.
2. By a union bound over $y \in Y$,
   $`\displaystyle 2^L \cdot \left|\{A \in \mathbb{F}_2^{L \times N} \mid \exists y \in Y,\; Ax = Ay\}\right| \le |Y| \cdot 2^{LN}.`$
   In particular, whenever $4|Y| \le 2^L$, at most $1/4$ of all $`L`$-bit linear hashes map $x$ into $`h_A(Y)`$.

### 4.2 The Exact Uniform-Parameter Karp Dichotomy

Let $`\mathrm{trivUnsat3CNF}_{v,m}`$ ($v \ge 3, m \ge 8$) be the explicit trivial UNSAT 3-CNF containing all $8$ sign clauses on $`(x_0, x_1, x_2)`$ padded with $m - 8$ copies of $`(x_0 \vee x_0 \vee x_0)`$.

**Theorem 4.2 (Unconditional Uniform-Parameter Karp Dichotomy) [Lean 4: `KarpDichotomy.lean`, `uniform_karp_exact_dichotomy`; `LevinHardness.lean`, `uniform_param_karp_forces_explicit_lower_bound`].**
Let $R$ be any $`(v, m)`$-uniform exact Karp reduction from `3-SAT` to Exact Total $`B_2`$-MCSP. For every bin $(v, m)$ with $v \ge 3, m \ge 8$ and every target threshold $T \ge 1$, letting $q = q(v, m)$, $s = s(v, m)$, $`f_{\mathrm{triv}} = R_{v,m}(\mathrm{trivUnsat3CNF}_{v,m})`$, and $`Y = \{f : \mathbb{B}^q \to \mathbb{B} \mid C_{B_2}(f) \le s\}`$, **at least one of the following holds unconditionally:**

- **(A) Explicit $`B_2`$-Circuit Lower Bound:**
  $`\displaystyle C_{B_2}(f_{\mathrm{triv}}) \ge T + 1,`$
  and every uniform combined family $`L_R : \mathbb{B}^{r + q} \to \mathbb{B}`$ realizing $`f_{\mathrm{triv}}`$ on any fixed prefix $\mathrm{pref} \in \mathbb{B}^r$ also satisfies $`C_{B_2}(L_R) \ge T + 1`$ (since fixing primary inputs never increases $`B_2`$ circuit size, `restrictMany_sizeLe`).
- **(B) Extreme YES-Set Sparsity & One-Sided-Error Hash Compression of `3-SAT`:**
  $s \lt T$, $|Y| \le \mathrm{circuitCountBound}(q, T - 1)$, every satisfiable $(v, m)$ `3-CNF` satisfies $`R_{v,m}(\varphi) \in Y`$ (completeness $1$ under every hash $A$), and for every unsatisfiable $(v, m)$ `3-CNF` and every $L$ with $4 \cdot \mathrm{circuitCountBound}(q, T - 1) \le 2^L$, at most $1/4$ of all $`L`$-bit linear hashes $`A \in \mathbb{F}_2^{L \times 2^q}`$ collide with $`h_A(Y)`$.

**Complexity-theoretic consequence.** Suppose one deterministic polynomial-time reduction $R$ has common $q(v,m),s(v,m)$ for all formulas of each size. Delete repeated clauses to obtain $m\le8v^3$, and handle $v\lt 3$ or $m\lt 8$ directly. Its explicit output then has $q=O(\log v)$. Fix rational $0\lt \eta\lt 3$ and take $`T=\max(1,\lfloor v^{3-\eta}/\lceil\log_2(v+2)\rceil\rfloor)`$.
- Let $N=2^q$ and $B=\mathrm{circuitCountBound}(q,T-1)$ for $T\ge1$. Then $`\log_2 B=O(T\log(q+T+2))`$. To charge the hash as well as its description, take $`h=\lceil\log_2(4NB)\rceil`$ and view a truth word as a binary-coefficient polynomial of degree $\lt N$ in $`\mathbb F_{2^h}[X]`$. For a negative word, a uniform evaluation point collides with the image of any of the at most $B$ positive words with probability at most $B(N-1)/2^h\le1/4$. An input from the positive set always collides with itself. Send $v,m$, the field description, the evaluation point and the value, using $O(\log v+h)$ bits when $m=O(v^3)$. The first player can guess a monic irreducible modulus of degree $h$ and check it in polynomial time. Invalid guesses accept. The second player tests for a matching positive word by enumeration. Every satisfiable input accepts on every valid choice and every unsatisfiable input has a rejecting choice, as required for conondeterministic oracle communication. If $s\lt T$ for all relevant pairs at all sufficiently large $v$, this costs $O(v^{3-\eta})$ bits and implies $\mathsf{coNP}\subseteq\mathsf{NP/poly}$. [Dell and van Melkebeek, Theorem 1](https://pages.cs.wisc.edu/~dieter/Papers/sparsification-jacm.pdf)
- If the large-budget branch occurs on infinitely many parameter pairs, define one language on words $\mathrm{enc}(v)\mathrm{enc}(m)x$, where the first two fields use self-delimiting binary integer encodings of length $O(\log(v+2))$ and $O(\log(m+2))$. On valid parameters $v\ge3$, $8\le m\le 8v^3+8$ and $\lvert x\rvert=q(v,m)$, return the addressed bit of $R(\mathrm{trivUnsat3CNF}(v,m))$. Reject malformed words. For input length $\ell$, polynomial time in $v,m$ is $2^{O(\ell)}$, so this language belongs to $\mathsf E$. Fixing both prefixes recovers each designated table; on the hard pairs, $\ell=O(\log v)$ and the lower bound exceeds $2^{\delta\ell}$ for a fixed $\delta\gt 0$ at infinitely many distinct lengths. This gives $\mathsf E\not\subseteq\mathrm{SIZE}(2^{\delta'\ell})$ for some $\delta'\gt 0$. An almost-everywhere lower bound would require an additional argument. For historical comparison, Find, Golovnev, Hirsch and Kulikov proved the linear bound $(3+1/86)n-o(n)$ in 2016. Li and Yang proved $3.1n-o(n)$ in 2022. [Li and Yang](https://eccc.weizmann.ac.il/report/2021/023/download/)

### 4.3 Constant-Gap One-Clause Sensitivity & Clause-Table Counterexample

For reductions attempting a constant approximation gap $p/r \gt 1$, `LevinHardness.lean` proves two additional unconditional obstructions:

- **One-Clause Sensitivity Theorem [Lean 4: `LevinHardness.lean`, `constant_gap_one_clause_sensitivity`, `fixed_threshold_gap_sensitivity_corollary`]:** For any constant-gap reduction $R$ (ratio $p/r \gt 1$) from $`d`$-CNF SAT to $`q`$-input $`B_2`$-MCSP ($q \ge 1$), inserting all $2^d$ sign clauses on a fixed $`d`$-tuple of variables into any satisfiable formula $`\varphi_0`$ must cross the SAT/UNSAT boundary at some single clause insertion; by the Hamming-Lipschitz bound (`sizeLe_hamming`), if every single-clause insertion has truth-table Hamming jump $\le h$ and budget jump $\le b$, then
  $`\displaystyle (p - r) s(\varphi_0) \lt r q h + \left(r + 2^d (p - r)\right) b.`$
  With a fixed threshold ($b = 0$), single-clause insertion *must* flip at least $`h \gt \frac{p-r}{r q} s(\varphi_0)`$ truth-table bits.
- **Refutation of Naive Clause-Presence Table Soundness [Lean 4: `LevinHardness.lean`, `badClauseTable_unsat`, `badClauseTable_block_balanced`, `clause_table_soundness_refuted`]:** For every $k \ge 1$, the truth table $`f(a, b, c, \sigma) = \sigma_0 \oplus b_0`$ on $3k + 3$ inputs encodes an unsatisfiable 3-SAT instance in which every variable triple $(a, b, c)$ has exactly $4$ of $8$ sign clauses present (perfectly block-balanced), yet has **exact $`B_2`$-circuit complexity $`1`$**.

### 4.4 The Converse $\mathsf{P} = \mathsf{NP}$ Barrier

**Theorem 4.3 ($\mathsf{P} = \mathsf{NP}$ Barrier to Disproving MCSP NP-Completeness) [Lean 4: `KarpDichotomy.lean`, `decidable_3sat_implies_mcsp_karp_complete`].**
Given any Boolean decider $`\mathrm{dec} : \forall v, m,\; \mathrm{DCNF}(v, 3) \to \mathbb{B}`$ deciding satisfiability of `3-SAT`, there exists a `UniformParamKarpReduction` from `3-SAT` to Exact Total $`B_2`$-MCSP with constant output arity $q(v, m) = 2$ and constant budget $s(v, m) = 0$ (mapping SAT formulas to `const false`, size $0$, and UNSAT formulas to $`x_0 \oplus x_1`$, exact size $1$).

**Scope (erratum).** The Lean statement has no complexity content: $\mathrm{dec}$ is an arbitrary function and `UniformParamKarpReduction` has no running-time field, so such a reduction exists classically with no assumption (`uniformParamKarpReduction_exists`). Taking $\mathrm{dec}$ to be a polynomial-time decider gives the standard informal remark that an unconditional proof that Explicit Total $`B_2`$-MCSP is NOT $`\mathsf{NP}`$-complete under polynomial-time reductions would prove $\mathsf{P} \neq \mathsf{NP}$; polynomial time is not formalized, so Lean does not verify that remark.

---

## 5. Affine Gate Elimination ($`R_t`$), Exact Structural Ceiling, and Sharp Finite Onset

Can explicit $`B_2`$ circuit lower bounds from gate elimination supply the hard UNSAT gadgets needed for a reduction to Total $`B_2`$-MCSP? The modules `AffinePairTest.lean`, `AffineMaps.lean`, `AffineGateElim.lean`, `FiniteR0Impossibility.lean`, and `SharpR0Boundary.lean` settle the exact power and structural ceiling of the affine-restriction method (Demenkov–Kulikov 2011).

### 5.1 The Affine Pair Test $`R_t(f)`$ and Theorem I-v8A

A Boolean function $f : \mathbb{B}^m \to \mathbb{B}$ is **coordinate-pair rich** (`CoordPairRich f`) if for every ordered pair $`i \neq j \in [m]`$, there exists a 2-dimensional coordinate-aligned square on which $f$ has *odd weight* (1 or 3 ones) and a square on which $f$ computes *parity* ($`f_{00} = f_{11} \neq f_{01} = f_{10}`$).

- **2-Bit Dichotomy (`no_single_gate_both_types`) & Starting Bound [Lean 4: `AffinePairTest.lean`, `starting_bound`]:** No single $`B_2`$ gate can simultaneously realize an odd-weight square and a parity square. Tracking unique fan-out-1 chains in a reduced circuit yields: for $m \ge 2$,
  $`\displaystyle \mathrm{CoordPairRich}(f) \implies C_{B_2}(f) \ge 2m - 2.`$
- **Affine Pair Test $`R_t(f)`$ (`AffineMaps.lean`, `R_t`):** $`R_t(f)`$ holds if for every $m \ge n - t$ and every injective affine map $`\varphi : \mathbb{F}_2^m \hookrightarrow \mathbb{F}_2^n`$, $\mathrm{CoordPairRich}(f \circ \varphi)$ holds.
- **Theorem I-v8A & Slope-Two Necessity [Lean 4: `AffineGateElim.lean`, `theorem_I_v8A`, `slope_two_necessity`]:** Each affine hyperplane substitution eliminates at least $3$ gates (`affine_elim_three_gates`) in a minimal reduced circuit, yielding by induction on $t$:
  $`\displaystyle R_t(f) \;\wedge\; t + 2 \le n \implies C_{B_2}(f) \ge 2n + t - 2.`$
  In particular, for every $n \ge 5$, $`C_{B_2}(f) \le 2n \implies \neg R_3(f)`$.

### 5.2 Exact Structural Ceiling ($t + 6 \le n$) & Impossibility for $2 \le n \le 5$

**Theorem 5.1 (Double-Counting Pigeonhole Impossibility Criterion) [Lean 4: `FiniteR0Impossibility.lean`, `no_R0_of_pigeonhole_bound`].**
Let $n \ge 2$ and $M = 2^{n-1}$. Suppose that for every $`k \in \{0, \dots, M\}`$, setting $b = \lfloor k(k-1) / (2(2^n - 1)) \rfloor$, we have
```math
b(M - k + b) \lt M - 1.
```
Then **no** $`n`$-input Boolean function satisfies $`R_0(f)`$.

*Proof sketch:* By complementation invariance (`R_t_zero_compl`), assume WLOG Hamming weight $k = |f^{-1}(1)| \le M$. For each nonzero $`w \in \mathbb{F}_2^n \setminus \{0\}`$, define $`A_w = \{x \mid f(x) = f(x \oplus w) = 0\}`$ and $`B_w = \{x \mid f(x) = f(x \oplus w) = 1\}`$. Exact counting gives $`|A_w| + 2k = 2^n + |B_w|`$ and $`\sum_{w \neq 0} |B_w| = k(k-1)`$. By pigeonhole, some $w \neq 0$ has $`|B_w| \le k(k-1)/(2^n - 1)`$. Since $x \mapsto x \oplus w$ is a fixed-point-free involution on $`B_w`$, $`|B_w| = 2b'`$ with $b' \le b$ and $`|A_w| = 2(M - k + b')`$. Under $`R_0(f)`$, every $`u \notin \{0, w\}`$ must appear as $`a \oplus b_v`$ for at least **two** distinct pairs $`(a, b_v), (a \oplus w, b_v \oplus w) \in A_w \times B_w`$, forcing
```math
2(2^n - 2) \le |A_w| \cdot |B_w| = 4b'(M - k + b') \implies M - 1 \le b(M - k + b),
```
contradicting the hypothesis. $\square$

**Corollary 5.2 (Complete Small-Dimension Impossibility & Exact Structural Ceiling of $`R_t`$) [Lean 4: `FiniteR0Impossibility.lean`, `no_four_input_R0`, `no_five_input_R0`; `SharpR0Boundary.lean`, `no_two_input_R0`, `no_three_input_R0`, `no_R0_le_five`, `R_t_requires_six_remaining`].**
1. For every $`n \in \{2, 3, 4, 5\}`$ and every $f : \mathbb{B}^n \to \mathbb{B}$, $`\neg R_0(f)`$.
2. Consequently, for every $n \ge 2$ and every $f : \mathbb{B}^n \to \mathbb{B}$,
   $`\displaystyle R_t(f) \implies t + 6 \le n.`$
   Hence Theorem I-v8A ($2n + t - 2$) is unconditionally capped at **$`3n - 8`$** — squarely inside the linear-size regime where `decideMCSP` runs in $N^{O(\log\log N)}$ time (Section 2.3), explaining structurally why affine gate elimination cannot reach the $2^{\Omega(q)}$ lower-bound regime forced by Theorem 4.2.

### 5.3 Exact Finite Square Characterization & Machine-Verified 7-Input $`R_0`$ Witness

**Theorem 5.3 (Finite square characterization).**
$`R_0(f)`$ holds if and only if for every linearly independent pair $`(v_0, v_1)`$ in $`\mathbb{F}_2^n`$ ($`v_0 \neq 0, v_1 \neq 0, v_0 \neq v_1`$), there exist $`x_1, x_2 \in \mathbb{F}_2^n`$ such that $f$ has odd weight on $`x_1 + \mathrm{span}(v_0, v_1)`$ and computes parity on $`x_2 + \mathrm{span}(v_0, v_1)`$ with diagonal $`v_0 \oplus v_1`$. The sufficient implication is the declaration `R_t_zero_of_all_squares` in `SharpR0Boundary.lean`. For the converse, extend the specified independent pair to a basis. The invertible chart with those first two basis directions belongs to the test defining $`R_0`$; coordinate-pair richness in that chart supplies both required parallel squares.

Using a depth-7 binary-tree short-circuiting verifier (`checkR0Fast`) proved sound in `R_t_zero_of_checkR0Fast`, we verify directly inside the Lean 4 kernel (`decide`, zero `native_decide`):

**Theorem 5.4 (Explicit 7-Input $`R_0`$ Witness) [Lean 4: `SharpR0Boundary.lean`, `witness7Mask`, `witness7_R0`, `witness7_sizeGe_12`].**
The 128-bit Boolean function `witness7` (Hamming weight $60$) given by bitmask
```
0b1011110110011001010100001000000101110101101000011111000000010101
  1100101101100011110110100100100101100101010010011000010011110100
```
satisfies full $`R_0(\mathrm{witness7})`$ and unconditionally requires at least $12$ gates in $`B_2`$:
```math
C_{B_2}(\mathrm{witness7}) \ge 12.
```

**Status at six inputs.** At balanced weight $k=M=32$, the pigeonhole test gives $b=\lfloor32\cdot31/126\rfloor=7$ and $b(M-k+b)=49\ge31$. The strict inequality needed to exclude the dimension fails at that weight. A checked weight-27 example has odd-weight deficit zero and parity deficit 12 among the 1,953 unordered direction pairs. This proves an upper bound of 12 on the minimum parity deficit. The restricted exhaustive searches and heuristic searches leave both that minimum and the existence of a six-input $`R_0`$ function open. At arities at least two, the first witness is therefore at six or seven inputs.

---

## 6. Literature Landscape (1973–2026) & Open Frontiers

| Problem / Reduction Class | Status (as of 2026) | Key Result / Barrier |
|---|---|---|
| **Total $`B_2`$-MCSP** under local reductions | Theorem 3.6 excludes fixed-support reductions with its baseline and counting hypotheses. Murray and Williams exclude $\mathrm{TIME}(n^\delta)$ reductions from PARITY for $\delta\lt 1/2$. | [Lean fixed-support theorem](../../../McspLean/LocalReductionBarrier.lean), [Murray and Williams, Theorem 1.3](https://www.theoryofcomputing.org/articles/v013a004/v013a004.pdf) |
| **Total $`B_2`$-MCSP** at small size $s(q) = O(q/\log q)$ | **Unconditionally in $`\mathsf{P}`$** | Exhaustive search verified in **[`CircuitCounting.lean`](../../../McspLean/CircuitCounting.lean)** |
| **Total $`B_2`$-MCSP** at linear size $s(q) = c \cdot q$ | **In $`\mathsf{DTIME}(N^{O(\log\log N)})`$** (not $`\mathsf{NP}`$-hard under poly-time reductions unless ETH fails) | Verified search bound in **[`CircuitCounting.lean`](../../../McspLean/CircuitCounting.lean)** |
| **Total $`B_2`$-MCSP** under uniform-parameter Karp reductions | **OPEN** (implies $\mathsf{coNP} \subseteq \mathsf{NP/poly}$ OR $`\mathsf{E} \not\subseteq \mathsf{SIZE}_{B_2}(2^{\delta n})`$) | Kabanets–Cai (2000), Dell–van Melkebeek (2014); exact dichotomy verified in **[`KarpDichotomy.lean`](../../../McspLean/KarpDichotomy.lean)** |
| **Total $`B_2`$-MCSP** under general $`\le_m^p`$ or $`\le_{tt}^p`$ reductions | **OPEN** (YES $\implies \mathsf{EXP} \neq \mathsf{ZPP}$; NO $\implies \mathsf{P} \neq \mathsf{NP}$) | Murray–Williams (2015/2017), Hitchcock–Pavan (2015); $\mathsf{P} = \mathsf{NP}$ converse follows from the constant-parameter construction in **[`KarpDichotomy.lean`](../../../McspLean/KarpDichotomy.lean)** |
| **Total MCSP** with an arbitrary gate oracle $A$ | $`\bigcap_A\mathsf P^{\mathrm{MCSP}^A}=\mathsf P`$. | [Hirahara and Watanabe, Theorem 1.1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2016.18) |
| **Total $`B_2`$-MCSP** under parametrically honest $`\le_T^p`$ reductions | **OPEN** (implies $\mathsf{E}$ circuit lower bounds) | Saks–Santhanam (CCC 2020) |
| **Partial MCSP** under randomized polynomial-time many-one reductions | Hirahara proved $`\mathsf{NP}`$-completeness. Ilango separately derived hardness under ETH. | [Hirahara](https://eccc.weizmann.ac.il/report/2022/119/), [Ilango](https://doi.org/10.1137/20M1383562) |
| **Total MCSP with random oracle** ($\mathrm{MCSP}^{\mathcal{O}}$) under $\mathsf{P/poly}$ | **$`\mathsf{NP}`$-hard** (w.p. $1$ over $\mathcal{O}$) | Ilango (FOCS 2023 / SICOMP 2026) |
| **Gap-MCSP** under randomized Levin reductions | For the gap in their theorem, Mazor and Pass exclude $`\mathsf{NP}`$-completeness assuming indistinguishability obfuscation and subexponentially secure one-way functions. | [Mazor and Pass](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2024.36) |
| **Total MCSP** under deterministic quasi-poly non-adaptive reductions | **$`\mathsf{NP}`$-hard conditionally** (subexp NIWI + circuit lower bounds) | Hirahara–Ilango (FOCS 2025) |

### Concrete Open Research Frontiers
1. **Resolve the $n = 6$ finite boundary for $`R_0`$:** Either prove analytically (via higher-order Walsh/autocorrelation or SAT-certificate UNSAT proof) that $`\neg R_0(f)`$ on all $2^{64}$ six-input functions (tightening the Demenkov–Kulikov ceiling to $t + 7 \le n$, i.e., $3n - 9$), or exhibit a 64-bit witness.
2. **Formalize the full Murray–Williams $\mathsf{EXP} \neq \mathsf{NP} \cap \mathsf{P/poly}$ theorem** for *non-uniform-parameter* deterministic many-one reductions inside `McspLean` (requiring a lightweight formalization of Turing-machine time complexity and the Time Hierarchy Theorem for tally languages).
3. **Bridge randomized/adaptive reductions:** Determine whether polynomial-time *randomized adaptive* Turing reductions ($`\mathrm{SAT} \le_T^{\mathsf{BPP}} \mathrm{MCSP}`$) can avoid both the Murray–Williams/Kabanets–Cai deterministic barriers and the Hirahara–Watanabe oracle-independence barrier.

---

## 7. Lean 4 Formalization Architecture & Verification Audit

All proofs reside in `McspLean/` (Lean 4 `v4.36.0`, zero external dependencies / zero Mathlib):

| Module | Lines | Core Formalized Results |
|---|---:|---|
| [`McspLean/B2Circuit.lean`](../../../McspLean/B2Circuit.lean) | 642 | $`B_2`$ basis (`Op2`), `Circuit n g`, `SizeLe`/`SizeGe`, `elimGate`, `sum_fanout` |
| [`McspLean/AndPadding.lean`](../../../McspLean/AndPadding.lean) | 406 | Exact AND-padding identity: `andPad_sizeLe`, `andPad_sizeGe` |
| [`McspLean/AffinePairTest.lean`](../../../McspLean/AffinePairTest.lean) | 1,130 | 2-bit dichotomy, `Reduced` circuits, `starting_bound` ($2m - 2$) |
| [`McspLean/AffineMaps.lean`](../../../McspLean/AffineMaps.lean) | 1,040 | `AffineEmb`, `substEmb`, `R_t`, `restrictPrimary`, `inlinePrimaryParity` |
| [`McspLean/AffineGateElim.lean`](../../../McspLean/AffineGateElim.lean) | 1,536 | 3-gate Demenkov–Kulikov step, `theorem_I_v8A` ($2n + t - 2$), `slope_two_necessity` |
| [`McspLean/LevinHardness.lean`](../../../McspLean/LevinHardness.lean) | 866 | `sizeLe_hamming`, `badClauseTable`, `constant_gap_one_clause_sensitivity`, `uniform_param_karp_forces_explicit_lower_bound` |
| [`McspLean/FiniteR0Impossibility.lean`](../../../McspLean/FiniteR0Impossibility.lean) | 1,036 | `no_R0_of_pigeonhole_bound`, `no_four_input_R0`, `no_five_input_R0` |
| [`McspLean/CircuitCounting.lean`](../../../McspLean/CircuitCounting.lean) | 556 | `allCircuitsLe`, `circuitCountBound`, `card_sizeLe_funcs_le`, `shannon_hard_function_exists`, `shannon_exponential_lb`, `decideMCSP_eq_true_iff` |
| [`McspLean/LocalReductionBarrier.lean`](../../../McspLean/LocalReductionBarrier.lean) | 1,942 | `am_gm_nat`, `forcedCount_sum_eq`, `ppz_isolated_bound`, `d_local_parity_image_lb`, `local_reduction_parity_to_mcsp_barrier`, `parityTo3SAT_iff_parity`, `local_reduction_3sat_to_mcsp_barrier`, `local_reduction_3sat_impossible` |
| [`McspLean/KarpDichotomy.lean`](../../../McspLean/KarpDichotomy.lean) | 468 | `dotVec_eq_count`, `linear_hash_pair_collisions`, `linear_hash_collision_bound`, `uniform_karp_exact_dichotomy`, `decidable_3sat_implies_mcsp_karp_complete` |
| [`McspLean/SharpR0Boundary.lean`](../../../McspLean/SharpR0Boundary.lean) | 615 | `no_two_input_R0`, `no_three_input_R0`, `no_R0_le_five`, `R_t_requires_six_remaining`, `R_t_zero_of_all_squares`, `witness7_R0`, `witness7_sizeGe_12` |
| **Total** | **10,237** | **Zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings** |

### Reproducing the Verification

```bash
# Build and kernel-verify all 11 modules (26 build jobs)
lake build
```

All 30 principal theorems have been verified via `#print axioms` to depend strictly on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`), with `Circuit.andPad_sizeLe`, `decideMCSP_eq_true_iff`, and `forcedCount_sum_eq` constructive in `[propext, Quot.sound]` alone.
