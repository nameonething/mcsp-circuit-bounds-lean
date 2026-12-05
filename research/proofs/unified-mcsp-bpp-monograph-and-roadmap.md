# Unified Monograph: Circuit Minimization, Explicit Dispersers, Cutoff Dichotomies, and Randomized Computation

**Scope & Provenance · December 2026**  
This monograph unifies the complete body of formal Lean 4 theorems, constructive reductions, structural impossibility results, exact finite syntheses, and randomized-circuit phase transitions established across [`mcsp-circuit-bounds-lean`](../../README.md) (branch `theory/cutoff-and-4n-frontier`), our four theory and replay suites ([Suite 1](../../research/proofs/single-budget-cubic-cutoff.md), [Suite 2](../../research/proofs/polynomial-hadamard-obstructions-and-frontier.md), [Suite 3](../../research/proofs/minimal-circuit-4n-analysis.md), [Suite 4](../../research/proofs/six-input-r0-impossibility.md)), our multi-step unmasking and anisotropic cubic-kernel cutwidth analyses, and the 11-chapter investigation in `research-findings.md`. Part VI formulates a concrete, falsifiable breakthrough roadmap (with Phase 1's six-input $`R_0`$ settlement and single-budget PH §14 obstructions now completed).

---

## Master Architecture & Logical Dependency Map

```mermaid
flowchart TD
    subgraph Pillar1["Part I: Lean-Verified Circuit Lower Bounds (McspLean & Monograph)"]
        L2["Demenkov-Kulikov R_t: 2n + t - 2 (n*=7 exact R_0 onset; n=6 R_0 IMPOSSIBLE -> 3n - 9)"]
        L25["Inverse Trace: C >= 38 at n=18; 2.5n - 7 via Kloosterman"]
        L3["Affine Dispersers: 3n - 4d + 1 (tight 2m-1 on Inner Product)"]
        L305["Quadratic Dispersers: 3.05n - 5.1t + Kraft Ceiling < 5.15n"]
        LBench["Exact Benchmarks: Ascon MC=5, 8-Mux=21, Matching=2r+1, Rect=m+tau(G)"]
    end

    subgraph Pillar2["Part II: Writers, Cutoffs & Levin's Question"]
        CTag["Tagged Writer T_G: All-Budgets & Single-Budget K(N)=N/2+floor(sqrt(N)) Cubic Cutoff <=> P=NP"]
        CPH["Polynomial-Hadamard: Pascal d^2 >= Q/8, N=2^k Lucas Invariant, N=16,24 c=1 Exclusion & Tight-Adversary Drift Barrier"]
        CGram["Anchored Grammar Writer: Two-Parameter Cutoff s(n,k) REFUTED on Cycles/3-SAT; Cycle-List <=> IW97"]
        CCond["Conditional 1-Query SAT->MCSP (H1-H4), M/log M Completion & Hard NO Trees"]
    end

    subgraph Pillar3["Part III: Explicit 3.05n & 4n Disperser Frontiers"]
        Q305["Explicit 3.05n Subfamilies: Acyclic Bipartite Horn [1/3,2/3] & p <= n - h + O(log n) + Li Extractor"]
        A4n["4n Affine Frontier: AGL(5,2) 206-Orbit Census, 4-Way Pincer, Product-Mask & Self-Masked Spine Barriers"]
    end

    subgraph Pillar4["Part IV: Randomized Circuits & P vs. BPP Phase Transitions"]
        B1["H1, H2, H3 => IW97 (P=BPP) & Quotient-Rank K = rank[A B] - rank A Simulator (2^K poly)"]
        B2["3 Sharp Transitions: Horn deg 6 vs 7 vs 672 | Strength k=1,2 PTAS vs k=3 BPP | Bias sum t_v^2 <= K vs G^(-1/2+eps)"]
        B3["Global Barriers: Linear-Degree Real SoS Collapse, log_2 g Error-Filter Degree, W/200 Cut Privacy"]
    end

    L305 --> Q305
    L3 --> A4n
    LBench --> CTag
    CCond --> B1
    Q305 --> BT2["Breakthrough Campaign 2: Unconditional Explicit 3.05n Disperser"]
    A4n --> BT1["Breakthrough Campaign 1 (World-Record Target): Explicit (4 + eps)n - O(log n) Bound"]
    CTag --> BT3["Breakthrough Campaign 3: Single-Budget PH Cutoff Closure"]
    CPH --> BT3
    B2 --> BT4["Breakthrough Campaign 4: Sharp Derandomization Thresholds"]
```

### Verification Taxonomy Used Throughout
Every theorem below carries an explicit verification tag:
- **`[Lean]`** — Kernel-checked in Lean 4.36.0 (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`, zero `native_decide`).
- **`[Written + Replay]`** — Complete mathematical proof accompanied by deterministic, zero-dependency Python / LRAT / C# verification of finite cases, identities, or exhaustive censuses.
- **`[Conditional]`** — Rigorous implication from an explicitly named complexity, cryptographic, or number-theoretic hypothesis.
- **`[Open]`** — Unresolved mathematical obligation, with exact proven obstructions delimiting what any proof must supply.

---

## Part I. Formal Foundations and Machine-Checked Circuit Lower Bounds

### 1.1 The Circuit Model, Exact MCSP, and Structural Reduction Barriers
Let $`B_2`$ denote the complete binary Boolean basis of all $`16`$ operations $`\{0,1\}^2 \to \{0,1\}`$, with free constants, free wire negations, and unrestricted fan-out. For $`f : \mathbb{F}_2^n \to \mathbb{F}_2`$, $`C_{B_2}(f)`$ is the minimum number of binary gates in a directed acyclic $`B_2`$-circuit computing $`f`$.

1. **Exact Enumeration, Shannon Lower Bound & Partial Multi-Output Equivalence `[Lean]`:** `McspLean` formalizes a sound and complete finite-table MCSP decider, proves Shannon's counting theorem (`shannon_exponential_lb`), and establishes exact equivalence between partial multi-output $`B_2`$-circuit synthesis and single-output tagged truth tables ([McspLean/README.md](../../McspLean/README.md)).
2. **Unconditional Structural Barriers Against Restricted SAT-to-MCSP Reductions `[Lean]`:** Without assuming complexity-class separations (and without formalizing Turing runtimes in Lean), `McspLean` rules out exact 3-SAT-to-Total-$`B_2`$-MCSP maps across three structural regimes:
   - *Local reductions (PPZ coding barrier):* Under an unsatisfiable-baseline bound, bounded-locality reductions cannot separate all YES and NO instances.
   - *Uniform-parameter Karp dichotomy:* Reductions with input-oblivious structural routing collapse on planted symmetries.
   - *Low algebraic degree, low $`\mathbb{F}_2`$-rank, and set-disjointness:* Bounded-degree or low-rank table maps cannot carry unrestricted $`B_2`$-circuit separations.

### 1.2 The Gate-Elimination Hierarchy (`2n` $`\to`$ `2.5n` $`\to`$ `3n` $`\to`$ `3.05n`)

| Rung | Property Class / Function | Unrestricted $`B_2`$ Bound | Ceiling / Boundary Proven | Status |
| :--- | :--- | :--- | :--- | :--- |
| **`2n`–`3n`** | Affine pair test $`R_t`$ ($`t + 2 \le n`$) | $`C_{B_2}(f) \ge 2n + t - 2`$ | $`R_0`$ impossible for $`n \le 5`$ in Lean and **impossible at $`n = 6`$** across all $`2^{64}`$ functions ($`\mathrm{parDef}(f) \ge 1`$, [six-input-r0-impossibility.md](../../research/proofs/six-input-r0-impossibility.md)); $`n^* = 7`$ witness $`C \ge 12`$; `seven_remaining_of_no_six` sharpens ceiling to **$`t + 7 \le n`$ ($`3n - 9`$)** ($`t+8 \le n`$ for $`t \ge 2`$). | `[Lean + Written + Replay]` |
| **`2.5n`** | Inverse trace $`\mathrm{Tr}(x^{-1})`$ on $`\mathbb{F}_{2^n}`$ | $`C_{B_2} \ge 2n + \lfloor n/2 \rfloor - 7`$ ($`n \ge 10`$); **$`C_{B_2} \ge 38`$ at $`n = 18`$** | $`n = 18`$ satisfies $`R_4`$ unconditionally (Walsh spectrum $`[-1020, 1024]`$) and fails $`R_7`$ on an explicit $`11`$-flat; general $`n`$ reduced to Kloosterman bound $`2\sqrt{2^n}+1`$. | `[Lean]` ($`n=18`$ uncond.; family cond.) |
| **`3n`** | Dimension-$`d`$ affine disperser | $`C_{B_2}(f) \ge 3n - 4d + 1`$ | Existential $`3n - O(\log n)`$ (`affine_disperser_exists`); symplectic inner product $`I_m`$ has $`d = m + 1`$ and exact $`C_{B_2}(I_m) = 2m - 1`$. | `[Lean]` |
| **`3n`–`4n`** | Reed–Muller rank certificates | $`C_{B_2}(f) \ge 4D + 1 - n`$ | Soundness proved from `FullRMRank n D` on $`f`$ and $`\neg f`$ (`fullRMRank_implies_sizeGe`). | `[Lean]` |
| **`3.05n`** | Quadratic disperser `QuadDisperser K s f` ($`50K \ge 102n+50,\ 4s \le 2^t`$) | $`C_{B_2}(f) \ge \lceil (61n - 102t)/20 \rceil`$ | `Kraft.fixed_drops_cannot_reach_103`: symmetric `(102, 102)` branching drops cap fixed-potential Golovnev–Kulikov analyses strictly below $`103/20 = 5.15`$ (`3.05` after subtracting $`2.1`$). Counting gives $`t = O(\log n)`$ + Hamming-ball robustness (`quad_extractor_hamming_ball_305n`). | `[Lean]` *(non-explicit)* |

### 1.3 Exact Concrete Circuit & Cryptographic Benchmarks
- **NIST SP 800-232 Ascon 5-bit S-box `[Lean]`:** Multiplicative complexity (AND gates with XOR/XNOR/NOT free) is **exactly $`5`$** (`Ascon.lower_bound`, `Ascon.five_gates`).
- **Eight-Data De Morgan Multiplexer `[Written + Replay]`:** Over $`\{\land, \lor, \neg\}`$ ($`3`$ selectors + $`8`$ data bits), minimum size is **exactly $`21`$ gates** ($`19`$ whenever any single datum is fixed), with exact minima cataloged across all $`3^8 = 6{,}561`$ cofactor restrictions ([masked-keys/README.md](../../research/replays/masked-keys/README.md)).
- **Distance-Three Code Membership & Endpoint Tables `[Written + Replay]`:** Accepting a $`2^k`$-word code of length $`p`$ at distance $`\ge 3`$ requires $`\ge p + k - 1`$ $`B_2`$ gates, with equality iff the code admits a triangular weight-3 affine basis (still affine at $`p + k`$ gates); the total endpoint-index table requires **exactly $`2r_L + 2r_R + 3`$** gates for $`r_L, r_R \ge 2`$ ([09-current-results.md](../../docs/monograph/parts/09-current-results.md)).

---

## Part II. Truth-Table Writers, Cutoff Dichotomies, and Levin's Question

### 2.1 Tagged Edge-Incidence Tables: Rectangles vs. Gates and All-Budgets Cutoffs
For a simple graph $`G`$ with $`m = |E(G)|`$ numbered edges and minimum vertex cover $`\tau(G)`$, the tagged table on row $`(b, e)`$ and column $`(c, f)`$ is

```math
T_G((b, e), (c, f)) = \begin{pmatrix} D \lor A & D \\ A & D \end{pmatrix}_{b, c}, \qquad D = [e = f \text{ valid}],\quad A = [e \ne f \text{ incident}].
```

- **Exact Rectangle Cost vs. Gate Collapse `[Lean]`:** On every simple triangle-free graph, the minimum combinatorial all-ones rectangle cover of $`T_G`$ is **exactly $`m + \tau(G)`$** ([TaggedRectangles.lean](../../McspLean/TaggedRectangles.lean)). Yet unrestricted gate sharing compresses $`T_G`$ exponentially on structured graphs: a $`2^r`$-edge matching requires $`2^{r+1}`$ rectangles ($`64`$ at $`r = 5`$) and **exactly $`2r + 1`$ gates** ($`11`$ at $`r = 5`$, [TaggedMatching.lean](../../McspLean/TaggedMatching.lean)); the $`32`$-vertex Möbius ladder ($`m = 48, \tau = 17`$) requires $`65`$ rectangles while satisfying $`13 \le C_{B_2}(T_G) \le 52`$ ([MobiusLadder.lean](../../Monograph/MobiusLadder.lean)).
- **All-Budgets Cutoff Equivalence `[Written + Lean Components + Replay]`:** A polynomial-time rule $`s(G, k)`$ satisfying $`\tau(G) \le k \iff C_{B_2}(T_G) \le s(G, k)`$ across all budgets $`k`$ exists **if and only if $`\mathrm{P} = \mathrm{NP}`$**, even restricted to **connected, simple, triangle-free cubic graphs** ([09-current-results.md](../../docs/monograph/parts/09-current-results.md), [IntervalPruning.lean](../../Monograph/IntervalPruning.lean), [EdgeCellKernels.lean](../../Monograph/EdgeCellKernels.lean)).

### 2.2 Single-Budget Connected Cubic Cutoff & Sublinear-Wrapper Meta-Theorem `[Written + Replay]`
A natural attempt to escape the all-budgets barrier is to restrict the cutoff to a **single fixed budget function** $`K(N) = N/2 + \lfloor \sqrt{N} \rfloor`$ on $`N`$-vertex connected cubic graphs. Within-coordinate edge renumbering preserves the line graph $`L(G)`$, so by Whitney's theorem ($`N \ge 5`$) it cannot alter $`\tau(G)`$.

> [!IMPORTANT]
> **Cross-Wire Parity Swap & Single-Budget Equivalence ([single-budget-cubic-cutoff.md](../../research/proofs/single-budget-cubic-cutoff.md)):** Exchanging the least-significant row-edge wire $`e_0`$ with the least-significant column-edge wire $`f_0`$ fixes $`[e = f]`$ pointwise, preserves $`[e \lt  M \land f \lt  M]`$ for every even $`M`$, leaves **every** variable-symmetric complexity measure ($`C_{B_2}`$, formula size, $`\mathrm{AC}^0/\mathrm{TC}^0`$, decision-tree complexity, $`\mathbb{F}_2`$-degree) unchanged ($`T_{G'} = T_G \circ \sigma`$), and transposes cross-parity incidences $`A'(2p, 2q+1) = A(2p+1, 2q)`$ across Whitney's barrier — already separating $`\tau(G_6) = 2`$ from $`\tau(G'_6) = 3`$ (`rect` $`8`$ vs. $`9`$) on $`6`$-vertex connected bipartite subcubic graphs.

- **Theorem (Single-Budget Connected Cubic Dichotomy):** Coupling $`C_{\text{keep}} / C_{\text{kill}}`$ caps across a $`4`$-vertex cross-hub and padding with matched zero-excess $`Q_3 - (000, 001)`$ splices ($`\Delta N = +8, \Delta \tau = +4`$) establishes at the single budget $`K(N) = N/2 + \lfloor \sqrt{N} \rfloor`$ on connected simple triangle-free cubic graphs of even edge count:
  1. Deterministic polynomial-time cutoff $`s(G) \iff \mathbf{\mathrm{P} = \mathrm{NP}}`$;
  2. Non-uniform `FP/poly` cutoff $`\iff \mathbf{\mathrm{NP} \subseteq \mathrm{P}/\mathrm{poly}}`$ ($`\implies \mathrm{PH} = \Sigma_2^p`$);
  3. Two-sided `BPP` cutoff $`\iff \mathbf{\mathrm{NP} \subseteq \mathrm{BPP}}`$ ($`\implies \mathrm{NP} = \mathrm{RP}`$).
- **Sublinear-Wrapper Meta-Theorem:** Two-grid interval pruning remains $`\mathrm{NP}`$-hard under $`O(\log^2 |V|)`$ budget windows around $`K(N)`$, polynomial promise slack $`\tau \le k`$ vs. $`\tau > k + |V|^{1-\varepsilon}`$, lexicographic edge sorting ($`\Delta = O(\log |V|)`$ via ripple division by $`3 \cdot 2^q`$), and local WL + BFS-from-beacon canonization on rigid cubic cells ([check_single_budget_cubic.py](../../research/replays/single-budget-cubic/check_single_budget_cubic.py)).

### 2.3 The Polynomial–Hadamard Single-Budget Frontier `[Lean + Written + Replay]`
For Revision 5's Polynomial–Hadamard (PH) graph writer at $`K(N) = N/2 + \lfloor \sqrt{N} \rfloor`$:
- **Field-Translation Rigidity `[Lean]` & Signed Isolation `[Written + Replay]`:** Every nonzero $`\mathbb{F}_Q`$-translation ($`6N \le Q \lt  12N`$) alters $`d \ge \sqrt{Q/8}`$ coefficient words ([PascalSupport.lean](../../Monograph/PascalSupport.lean)), and at $`Q = 2^{2^k}`$ (odd $`k`$, checked at degree $`32`$) every eligible connected cubic core admits a labeling isolated in its signed-coordinate orbit ([signed-isolation.md](../../research/proofs/signed-isolation.md)).
- **Exact Obstructions to Naive Vertex-Labeling Attacks ([polynomial-hadamard-obstructions-and-frontier.md](../../research/proofs/polynomial-hadamard-obstructions-and-frontier.md)):**
  1. *Band-2 Linear Self-Closure:* Under row-$`512`$ translation $`(a, b, c) \mapsto (a \oplus c, b \oplus c, c)`$ on Band 2 (`512..575`), strict sorting $`1 \le a' \lt  b' \lt  c'`$ survives iff $`c_{\mathrm{msb}(a \oplus b)} = 0`$ and $`c_{\mathrm{msb}(b)} = 1`$ ($`2{,}790 / 39{,}711 \approx 7.03\%`$).
  2. *$`0.75\times`$ Permutation-Entropy Deficit:* Twice-subdivided simple cubic graphs on $`N = 8m`$ vertices satisfy $`\log_2 |\mathcal{P}_N| = \frac{9}{8} N \log_2 N - 1.924912\,N + O(\log N)`$ ($`2.25 N \log_2 N`$ bits per pair vs. $`3 N \log_2 N`$ polynomial bits; at $`N = 600`$, $`7{,}625.00`$ bits vs. $`13{,}500\text{--}18{,}000`$ bit equations).
  3. *Degree-$`(D-2)`$ Switch Barrier, $`N = 2^k`$ MSB Lucas Invariant, Exhaustive $`N = 16, 24`$ $`c = 1`$ Exclusion & Tight-Adversary Drift Barrier:* At all $`N = 2^k`$ ($`k \ge 4`$), constant-term evaluation, modulo-$`4`$ top-row invariance, and Lucas submask inclusion-exclusion force $`\deg(2^k - 1) = 2`$ with identical neighbors in $`H, H'`$ drawn from just $`\lceil \frac{k+2}{2} \rceil \lfloor \frac{k+2}{2} \rfloor - 1 = O(\log^2 N)`$ power-of-two exponent pairs; exhaustive branch-and-bound proves **$`0`$** admissible pairs obey $`P_{H'}(X) = P_H(X + 1)`$ at $`N = 16`$ ($`16!`$ labelings) and $`N = 24`$ ($`24!`$ labelings across $`K_{3,3}`$ and the triangular prism). Moreover, the valid tight adversary $`s^*(H) = C_{B_2}(T_H) - \mathbf{1}_{[\tau(H) \gt K(N)]}`$ outputs a constant across any calibration ladder whenever $`C_{B_2}(T_{\text{NO}}) = C_{B_2}(T_{\text{YES}}) + 1`$, refuting multi-step drift amortization without width-$`1`$ gate-difference control $`C_+ - C_- \in [L_N, L_N + 1]`$, while writer injectivity forces UNSAT images of instance-preserving reductions into $`C_{B_2}(T_{H_\phi}) = \Omega(|\phi|/\log|\phi|)`$ where short negative exact-size certificates require $`\mathrm{NP}`$ witnesses for $`\mathrm{coMCSP}`$.

### 2.4 Anchored Grammar Cutoffs Refuted & Hard Cycle Words `[Written + Replay]`
Monograph §9.5 proved a cutoff reversal on arbitrary binary words for the tagged indexed-bit / substring-equality table $`T_w`$, leaving open whether a cutoff $`s(n, k)`$ depending on word length $`n`$ and grammar budget $`k`$ could still work on **legal images of Chen's anchored reduction**. Chapters 1–2 of `research-findings.md` resolve this negatively and extract an exact $`\mathrm{P}`$ vs. $`\mathrm{BPP}`$ connection:
- **Refutation of $`(n, k)`$-Cutoffs on Legal Reduction Images (Ch. 1):** Matching **labeled degree sequences** forces identical word length $`n`$ and grammar budget $`k`$ across Chen's $`K = 3{,}073`$-copy reduction. Comparing an $`N`$-cycle ($`\tau = N/2`$, YES) against $`N/3`$ consecutive triangles ($`\tau = 2N/3`$, NO) — and likewise comparing $`t!`$ satisfiable 3-CNFs $`F_\pi`$ against an unsatisfiable 72-vertex-periodic 3-CNF $`F_0`$ inside Chen's Theorem 8.1 — yields
  
```math
g(w_{\text{YES}}) \le k \lt  g(w_{\text{NO}}), \qquad C_{B_2}(T(w_{\text{NO}})) = (\log N)^{O(1)}, \qquad C_{B_2}(T(w_{\text{YES}})) > \lfloor N / 4 \rfloor.
```

  Even an **uncomputable** cutoff $`s(n, k)`$ fails on legal 3-SAT reduction outputs.
- **Cycle-Word Hardness Transfer & IW97 Equivalence (Ch. 2):** Encoding $`f : \{0,1\}^m \to \{0,1\}`$ into local $`\{2 \leftrightarrow 3\}`$ swaps on a $`6 \cdot 2^m`$-cycle gives uniform group starts independent of $`f`$, so an indexed bit makes $`\le 1`$ oracle call to $`f`$ and any substring-equality query touches $`\le 6`$ groups (since touching $`\ge 4`$ groups contains two full consecutive groups, whose Casel et al. separator marker uniquely fixes the start):
  
```math
C_{B_2}(f) - \mathrm{poly}(m) \le C_{B_2}(I_f) \le C_{B_2}(T_f) \le 6 C_{B_2}(f) + \mathrm{poly}(m).
```

  Consequently, Impagliazzo–Wigderson's $`\mathrm{E}`$-hardness hypothesis ($`\implies \mathrm{P} = \mathrm{BPP}`$) is **equivalent** to a $`2^{O(m)}`$-time generator outputting $`\le 2^{am}`$ legal cycles containing one with $`C_{B_2}(T_f) \ge 2^{\delta m}`$ (achieved unconditionally in $`\mathrm{S}_2\mathrm{E}`$ via Chen–Hirahara–Li–Ren; direct decoders from $`\ell \le C s m`$ description bits require coordinate algebraic degree $`\Omega(m)`$).

### 2.5 Conditional One-Query SAT-to-MCSP, Partial Completions & Hard NO Trees
- **Conditional One-Query Reduction (Part 2):** Under four explicit hypotheses — certified hard key (H1), independent hard hitting word (H2), exponentially nondeterministically secure 1-bit-stretch generator (H3), and compact NIWI proof (H4) — SAT reduces deterministically in polynomial time to **one** MCSP instance with arbitrary constant multiplicative gap $`h \ge 1`$.
- **Partial Completions & Evidence Laws (Parts 3, 5, §9.4–9.5):** Minimum full-$`B_2`$ size across completions of the $`M`$-row masked-share table is $`(1 + o(1)) M / \log_2 M`$ (with near-optimal completions recovering satisfying assignments); table-specific parity evidence at budget $`s = n^2`$ has sharp order $`(1+o(1)) s \log_2 s`$; and assuming subexponentially one-way public permutations, every deterministic SAT-to-MCSP reduction admits sparse unsatisfiable 3-CNFs producing $`2^{\Omega(n^\eta)}`$ signed-inequivalent hard NO tables ([HardOutputCounting.lean](../../Monograph/HardOutputCounting.lean)).

---

## Part III. Explicit Dispersers, Pincer Laws, and Masking Barriers (`3.05n` and `4n`)

### 3.1 Structured Explicit Quadratic Dispersal Toward `3.05n` (Part 6 & Codex Ch. 7)
To turn `WeightedQuadElim.lean`'s existential $`3.05n - 5.1t`$ theorem into an explicit bound in $`\mathrm{P}`$, one needs a single polynomial-time function dispersing every nonempty common zero set $`V \subseteq \mathbb{F}_2^n`$ ($`|V| \ge s`$) of $`K \approx 2.04n`$ rank-two quadratic equations $`a_i(x) b_i(x) = \ell_i(x)`$. Chapter 7 of `research-findings.md` establishes two unconditional positive theorems:
1. **Sharp $`[1/3, 2/3]`$ Parity Dispersal on Acyclic Bipartite Horn 2-CNFs:** On any bipartite binary/unary constraint system where every model has a Hamming-distance-$`1`$ neighbor (in particular, every satisfiable acyclic bipartite Horn 2-CNF with $`|V| \ge 2`$), even and odd input-parity counts satisfy **$`E \le 2O`$ and $`O \le 2E`$** (tight on $`\neg x \lor \neg y`$).
2. **Slice-Anchored Minimal-Block Cubes + Li's Explicit Affine Extractor:** For any 2-CNF model set $`S \subseteq \mathbb{F}_2^p`$ and codimension-$`c`$ affine slice $`H`$, translating a model in $`S \cap H`$ to $`0`$ and independently deleting minimal active upward-closed SCC blocks yields an affine $`k`$-flat inside $`S \cap H`$ whenever $`|S \cap H| > \sum_{j=0}^{k+c-1} \binom{p}{j}`$. Slicing $`a_i b_i = \ell_i`$ across $`2^h`$ fibers ($`h = \mathrm{rank}(\ell)`$) with $`p`$ distinct nonzero factor directions gives an **unconditional explicit disperser** (via Li's explicit affine extractor at $`k = \lceil C \log_2 n \rceil`$) at threshold
   
```math
|V| > 2^{h + u} \sum_{j=0}^{k + p - (n - h) - 1} \binom{p}{j} = \begin{cases} 2^{O(\log^2 n)} & \text{if } h = O(\log^2 n) \text{ and } p \le n - h + O(\log n), \\ 2^{o(n)} & \text{if } h = o(n) \text{ and } p \le n - h + o(n). \end{cases}
```

   **Exact Remaining `3.05n` Obstacle:** Systems at budget $`K \approx 2.04n`$ with **excess distinct factor directions** $`p > n - h + \Omega(n)`$.

### 3.2 Minimum-Circuit Collapses and Constructive Pincer Laws at `4n` (Part 7 & Suite 3)
Mishra–Santhanam's potential $`W_t = s_t + 4 q_t + 6 I_t`$ proves $`C_{B_2}(f) \ge 4n - 10d - 10`$ for any dimension-$`d`$ affine disperser (giving an explicit **$`4n - O(\log n)`$** bound via Li's extractor). In [minimal-circuit-4n-analysis.md](../../research/proofs/minimal-circuit-4n-analysis.md) and [probe_4n_minimal_cycles.py](../../research/replays/minimal-circuit-4n/probe_4n_minimal_cycles.py), we proved why fixed-basis counterexamples collapse and classified local/2-step pincer surpluses $`\sigma = (W_0 - W_1) - 10(a_0 - a_1)`$:

- **$`\mathrm{AGL}(I_t, 2)`$-Orbit Minimality Collapses (Theorem 2.3 & Part 8 Census):** Maintaining basis minimality over active unpaired coordinates $`\mathrm{AGL}(I_t, 2) \times \mathrm{Id}_{m - I_t}`$ at $`q_t = 0`$ preserves $`a_t`$ and $`\Delta I_t \le 0`$ while collapsing:
  - **$`n = 4`$ (`65,536` functions):** $`\max_f \min_{M \in \mathrm{AGL}(4,2)} C_{B_2}(f \circ M) = \mathbf{4}`$ (`0x1897`: $`7 \to 3`$).
  - **$`n = 5`$ (`206` $`\mathrm{AGL}(5,2) \times \mathbb{Z}_2`$ orbits = all $`2^{32}`$ functions, [agl5_206_check.py](../../research/replays/minimal-circuit-4n/agl5_206_check.py)):** Collapses $`\max C_{B_2}`$ from $`11\text{--}12 \to \le 9`$ (`197` orbits $`\le 7`$, `7` exact $`= 8`$, `2` in $`\{8, 9\}`$). Under full Mishra–Santhanam `Case 2 -> 1a` + the 4-Way Pincer, **`192 / 192` (`100%`) of canonical $`\le 9`$-gate orbit witnesses with $`g \ge 3`$ achieve $`\sigma \ge +4`$** (sole $`\sigma = 0`$ orbit across $`2^{32}`$ functions: $`2`$-gate $`x_0 x_4 \oplus x_1`$).
  - **$`n = 6`$ & Universal Escape-A2:** Fixed-basis obstacle `f_B = 0x66666666800f3c3c` collapses $`10 \to 9`$ in $`\mathrm{GL}(6, 2)`$ (and constructively yields $`\sigma = +2, +16, +26`$ on internal bridge restrictions $`x_3=0, x_4=0, x_5=1`$); every Escape-A2 cone $`(\neg(x_0 \land x_1) \land x_2) \oplus x_4`$ collapses $`5 \to 3`$.
- **Five Constructive Elimination Laws Forcing a Rigid Skeleton at $`\sigma \le 0`$:**
  1. *Universal $`t \ge 2`$ Bridge Restriction Lemma (Thm 6.1):* Any unbranched unique-bottom prefix $`H = v_0 \to \dots \to v_t`$ into a non-output canalizing gate $`v_t = v_{t-1}^\pm \land \ell_t^\pm`$ yields $`\sigma \ge t - 1 \ge +1`$ for $`t \ge 2`$ (and $`\sigma \ge +1`$ at $`t = 1`$ when $`\ell_t \in \text{eqs}`$).
  2. *Canalizing-$`H`$ Pincer Law (Thm 6.2):* Eliminates Part 7 §7.1's unmasked and 4-product masked tight circuits, `OR-H`, and `Bare-H` on Step 1 ($`\sigma_1 \ge +2`$).
  3. *2-Step Degree Inheritance (Thm 6.3):* Equation-coupled XOR gates $`H_i = g_i \oplus e_i`$ achieve $`\sigma_1 = 0`$ on Step 1 and $`\sigma_2 \ge +3`$ on Step 2 as $`H_i, e_i`$ collapse onto $`y_{i+1}`$.
  4. *2-Step Reparameterization–D4 Domino Cascade:* Whenever a variable $`y_0`$ in $`g_0 = x_0 \land y_0`$ has $`\deg_{\text{eq}}(y_0) = 1`$ (`e = x' ^ y_0`) and $`\deg_{\text{gate}}(y_0) = 1`$, setting $`x_0 = 0`$ reparameterizes $`y_0 \leftarrow e`$, stripping $`e`$ from $`x'`$ and triggering a Step-2 D4 cascade ($`\Delta I = -2,\ \Sigma_2 \ge +5`$).
  5. *2-Step Pure-`AND` Cycle Collapse:* A 2-regular cycle of bare `AND` gates ($`g'_j = s_j \land s_{j+1}`$ with $`\deg_{\text{eq}}(s_j) = 0`$) drops $`\deg(s_1)`$ to $`1`$ when $`s_0 = 0`$, so setting $`s_2 = 0`$ triggers D4 on $`s_1`$ for $`\Sigma_2 = +6`$.

### 3.3 Product-Masked & Self-Masked Barriers vs. Bilinear Collapse

| Adversarial Family | Size vs. $`4n`$ | 1-Step Pincer + `D_SEM` | Multi-Step Unmasking Surplus | Global / $`\mathrm{GL}(n,2)`$ Resynthesis |
| :--- | :--- | :--- | :--- | :--- |
| **Fixed-Seed Product-Mask (Thm 7.1(1))** | $`8k + 31 = \mathbf{4n - 1}`$ | $`\sigma_t = 0`$ for all $`k`$ main steps (`0` `D_SEM` dups) | **2-step seed kill** (`sx0=0, sy1=0`) gives $`\Sigma_2 = k + 6 \ge \mathbf{+9}`$ | Collapses to **$`2.5n + O(1)`$** via $`\mathbb{F}_2`$-bilinear factoring (Cor. 7.2) |
| **Uniform $`O(\log n)`$-Seed Disperser (Thm 7.1(2))** | $`\mathrm{poly}(n)`$ ($`d = O(\log n)`$) | $`\sigma_t = 0`$ for $`(n - O(\log n))/2`$ main steps | $`O(\log n)`$-seed kill unmasks $`+\Omega(n)`$ gates at cost $`\Delta a = -O(\log n)`$ | Masks cancel semantically; true $`C_{B_2}(F)`$ drops wrapper |
| **Self-Masked Balanced Spine ($`P_0, P_1`$ of width $`r = n/4`$)** | **Arbitrary $`> 4n`$** ($`6.92n`$ tested; `0` `D_SEM` dups) | $`\sigma_1 = \dots = \sigma_{r-1} = \mathbf{0}`$ across **all $`(\lt  n/4)`$-step paths** | **$`r`$-step spine kill** gives $`\Sigma_r \ge +2r`$ (**$`+2.0`$ amortized surplus/step**) | Requires $`2k`$ cyclic weight-2 equations of $`\mathbb{F}_2`$-rank $`2k - 1 \lt  2k`$ |

> [!TIP]
> **Why This Pinpoints the Exact Path Past $`4n`$ (and Global Cutwidth Context):** Bounded-horizon ($`O(1)`$-step) gate elimination without minimality is **provably false** above $`4n`$ because the Self-Masked Balanced Spine hides arbitrarily large top circuits behind $`r = n/4`$ steps of $`\sigma = 0`$. Moving from local top-down elimination to **global cubic-kernel cutwidth** (McGuire–Schlesinger–Williams 2026) already breaks $`4n`$ cleanly on Li's affine extractor: optimizing anisotropic tree weights $`(\alpha, \beta) = (41/59, 30/41)`$ gives $`1 + 1/M = 281/60851^{-1} \approx 4.6178n - O(\log^C n)`$ (`> 4.6177n`), while publicly tracked `CircuitBreaker` constructions push the explicit linear tier to $`5.0872n\text{--}5.1336n`$ (with a provisional superlinear tier citing Nov 2026 `openai/math` Theorem 2.2 whose infinite-dimensional Hilbert placement step remains unformalized in Lean).

---

## Part IV. Randomized Circuits, Phase Transitions, and $`\mathrm{P}`$ vs. $`\mathrm{BPP}`$

### 4.1 Monograph Assumptions Imply $`\mathrm{P} = \mathrm{BPP}`$ & Quotient-Rank Simulation
1. **H1, H2, H3 Each Independently Imply $`\mathrm{P} = \mathrm{BPP}`$ (Ch. 3.1):** Enumerating linear-length certificates places H1's key language in $`\mathrm{E}`$ against $`2^{m/2}`$-gate circuits; advice-encoded $`2^{\varepsilon m}`$-gate circuits are deterministic (hence nondeterministic) recognizers violating H2; and accepting the complement of $`g_d`$'s range in $`2^d`$ steps gives an $`\mathrm{E}`$ language violating H3. By Impagliazzo–Wigderson (STOC 1997), each implies $`\mathrm{P} = \mathrm{BPP}`$.
2. **Exact Simulation via Quotient Rank $`K = \mathrm{rank}[A\;B] - \mathrm{rank}\,A`$ `[Lean + Replay]` (Ch. 3.2–4.8):** Writing the $`2t`$ nonlinear product operands of $`C(r)`$ ($`m`$ fair coins) as $`w = c + A r + B z`$ ($`z_i = w_{2i-1} w_{2i}`$), character orthogonality over the $`K`$-dimensional quotient $`U / \mathrm{im}\,A`$ evaluates $`\mu = \mathbb{E}_r[(-1)^{C(r)}]`$ in **$`2^K \mathrm{poly}(|C| + m)`$ deterministic time** via quadratic Gauss sums (and Viola's sum-of-two-LFSRs generator gives seed length $`O(\log m + K + \log(1/\varepsilon))`$, though short binary recurrence detection $`r_{i+L} = \sum c_j r_{i+j}`$ defeats that fixed generator on general $`\mathrm{BPP}`$ machines):
   - *Minimum-size exponential speedup:* $`z_i = (r_i \oplus z_{i-1}) s_i`$ has $`\mathrm{rank}\,B = t - 1`$ yet $`K = 0`$ ($`1`$ Gauss sum vs. $`2^{t-1}`$).
   - *Unconditional probability & correlation lower bounds on $`K`$:* Any circuit with $`\Pr[\text{out}=b] > 0`$ satisfies $`\Pr[\text{out}=b] \ge 2^{-(K+2)}`$ (forcing **$`K \ge m - 2`$** on $`m`$-coin `AND`, even with extra coins), interior dyadic biases with $`h - 1`$ binary runs force $`2^K \ge h - 1`$, and agreeing on $`1 - \alpha`$ of individual tapes with $`b \oplus s(v \oplus \sum_{j=1}^t x_j y_j z_j)`$ forces $`K \ge t \log_2(4/3) + \log_2(1 - 4\alpha)`$.
   - *Trace graph dichotomy:* Quadratic trace graphs without $`3`$-edge paths (stars and triangles) have quadratic full-support slice signs; **one $`4`$-vertex path** $`xy + b yu + uv + ax + cv`$ realizes $`(1/4)(-1)^{abc}`$, encoding any $`g`$-gate $`\mathrm{BPP}`$ circuit at normalized margin $`2^{-g}/3`$.

### 4.2 Three Sharp Algorithmic-to-$`\mathrm{BPP}`$-Completeness Phase Transitions

| Model & Control Parameter | Deterministic $`\mathrm{P}`$ Regime | Critical / Intermediate Boundary | Full $`\mathrm{BPP}`$-Encoding Regime |
| :--- | :--- | :--- | :--- |
| **1. Pairwise Horn Core Degree $`\Delta`$** *(Ch. 8, `[Lean + Replay]`)* | **$`\Delta \le 6`$:** Deterministic FPTAS for $`Z`$ and additive PTAS for marginals (log-odds contraction $`5(3 - 2\sqrt{2}) \lt  7/8`$). | **$`\Delta = 7`$:** Distant tree leaves flip root probability between $`\lt  0.437`$ and $`> 0.610`$ ($`\Phi_4 \circ \Phi_3`$ barrier). Purely attractive ($`\mathrm{MTP}_2`$) gauges can depend on $`\le 1`$ fair input. | **$`\Delta \le 672`$** (and $`\Delta = 3`$ with 3-literal Horn witnesses in Ch. 7.5): Uniform `PromiseBPP`-complete with known exact $`Z = Z_{\text{coin}}^m M^G`$ and polynomial model bijection. |
| **2. Noisy NAND Guard Strength $`k`$ ($`u = 2^k`$)** *(Ch. 9, `[Lean + Replay]`)* | **$`k = 1`$ ($`u=2`$):** 5-rule branching exposure gives FPTAS in $`\mathrm{poly}(|C|, 1/\varepsilon)`$ (`#P`-complete for *exact* marked count at $`\Delta = 21`$ via virtual Lagrange extrapolation).<br>**$`k = 2`$ ($`u=4`$):** Two-channel KL contraction $`\rho = \frac{1241}{1250} \lt  1`$ gives PTAS on arbitrary shared-wire DAGs. | **Complex partition zeros:** Zero-free complex disk exists for all $`\theta_0 \in [0, 1/2)`$; Hadamard three-circles forces zeros of $`Q(\theta)`$ within $`O(1/\log L)`$ of **$`[1/2, 7/9]`$**. | **$`k = 3`$ ($`u=8, \theta=7/9`$):** Fixed-point restoration ($`f^{160}(0.36) \lt  0.292`$, $`f^{160}(0.62) > 0.876`$) + Pippenger bundles encode every $`\mathrm{BPP}`$ language at constant gap ($`\lt 0.32`$ vs. $`>0.85`$), even at bounded degree. |
| **3. Weak Independent NAND/NOR Biases $`t_v`$** *(Ch. 11, `[Lean + Replay]`)* | **$`\sum_{v=1}^G t_v^2 \le K = O(1)`$** (incl. $`|t_v| \le C/\sqrt{G}`$): Reverse-topological spin truncation at order $`d = O_K(1)`$ decides gap in $`G^{O(d)}`$ time. Single $`k`$-gate parity influence satisfies $`|\hat{h}(S)| \le 2^{-\lfloor k/2 \rfloor}`$ (tight). | **Gap window:** $`t_v \in \big(\omega(1/\sqrt{G}),\, G^{-1/2+o(1)}\big)`$, e.g. $`t = (\log G)/\sqrt{G}`$. Locally $`(M-1)`$-wise independent unbiased selectors ($`M = \Theta(\log N)`$) still encode $`\mathrm{BPP}`$. | **Common dyadic bias $`t \le G^{-1/2+\varepsilon}`$** ($`\forall \varepsilon \in (0, 1/2)`$): Gabber–Galil torus consensus sweeps amplify bias in $`O(t^{-2}\log^2(1/\delta))`$ gates ($`\Omega(t^{-2}\log(1/\delta))`$ KL-tight). Also reduces to subcubic Max-Cut with exact $`2^m`$ pinned maximizers. |

### 4.3 Global Barriers Against Local Relaxations, Error Filters, and Cut Summaries
1. **Linear-Degree Real Sum-of-Squares Collapse (Ch. 5):** Attaching two $`\mathbb{Z}/4\mathbb{Z}`$ spanning-tree charge contradictions $`(C \land \neg Z_0) \lor Z_1`$ over a degree-$`\Delta`$, expansion-$`h`$ graph preserves every original tape output identically while admitting feasible degree-$`2d`$ real SoS pseudo-expectations across the **entire interval $`[0, 1]`$** whenever $`6(d+1)\Delta \lt  hN`$ ($`d = \Omega(N)`$ on bounded-degree expanders; word-linear congruences mod $`2^w`$ have an exact $`2^{q+k}\mathrm{poly}`$ solver).
2. **Gate-Error Conditioning Tradeoff `[Lean + Replay]` (Ch. 6):** Adding gate-error bits $`e_i = y_i \oplus \mathrm{gate}_i`$, a single half-density bilinear check $`z = a \cdot u`$ preserves exact sign with bias $`2^{1-g}\mu`$ (matching the universal input-oblivious ceiling $`\rho_g(\delta) = \min\{1, (2^g \delta)^{-1}, (1-\delta)/\delta\}`$). Yet on explicit minimum-size read-once $`\mathrm{BPP}`$ formulas, **any** polynomial filter of density $`\ge g^{-A}`$ preserving bias $`\ge 1/3`$ requires equation degree **$`\log_2 g + O(\log \log g)`$**.
3. **Macroscopic Cut-Marginal Indistinguishability `[Lean + Replay]` (Ch. 10):** Encoding $`nm/2 \ge W/800`$ data bits via Shamir secret sharing over $`\mathbb{F}_{2^m}`$, dual-distance-$`D`$ coset masking, and exact-symmetry 72-level noisy parity trees produces $`W`$-wire cuts where **every joint observation of $`\le W/200`$ wires** has an identical, efficiently computable distribution on YES and NO, while a common depth-$`O(\log W)`$ suffix separates acceptance $`\lt  0.301`$ vs. $`> 0.849`$ (forcing real approximating degree $`> W/200`$).

### 4.4 Planar Counting, Shared Weak Wires, Input Exploration, Activity & Entropy Cutoffs (Ch. 12–18)
*(Full multi-page exposition: [`docs/randomness-and-circuits/README.md`](../../docs/randomness-and-circuits/README.md) · Executable 7-suite replay: [`check_randomness_monograph.py`](../replays/randomness-and-circuits/check_randomness_monograph.py))*

| Chapter & Theme | Deterministic Polynomial-Time / Exact Regime | Sharp Information, Counting, or `PromiseBPP` Barrier |
| :--- | :--- | :--- |
| **Ch. 12: Planar + 1-Reference Max-Cut** | Deleting reference $`r`$ leaves planar subcubic $`H - r`$; any single selector Walsh coefficient $`\widehat{h}(S)`$ is in $`\mathrm{P}`$ via Pfaffians, and covering $`N(r)`$ by $`f`$ faces solves the gap in $`2^{O(f)}\mathrm{poly}(|H|)`$. | Single-face boundary gates err $`\ge 1/3`$ (tight); $`n`$ crossed boundary wires succeed w.p. $`\le 2^{-\lfloor n/2\rfloor}`$; $`8k+1`$-gate `XOR`-padded pairs accept w.p. $`1/4`$ vs. $`3/4`$ while agreeing through degree $`2k`$, with max common-filter density $`\frac{3}{2\cdot 64^k}`$ (affine rank $`6k`$) and oracle bound $`\ge \frac{(64/13)^k}{3(8k+1)}`$. |
| **Ch. 13: Formulas vs. Shared Weak Wires** | Backward 3-way decomposition decides $`G`$-gate formulas in $`\mathrm{P}`$ at $`|t| \le C/\log_2(G+1)`$; shared-wire compiler simulates size-$`S`$ circuits in $`O(t^{-2} S \log(S+2))`$ gates; solving $`t \le (\log_2 G)/\sqrt{G}`$ gives **$`2^{O(\sqrt{S\log S})}`$ deterministic simulation** of size-$`S`$ `BPP` circuits (e.g. zero-error symbolic PIT). | 1-`NAND` formula error is $`\Theta(N^{\log_2(1-t)})`$ ($`2^{\Theta(1/t)}`$ leaves vs. $`O(t^{-2})`$ shared gates); $`n`$-bit parity needs $`H = \Omega(n)`$ and $`G = \Omega(n\log n / \ln(2/(1-\tau)))`$, leaving $`\Omega(n\log n)`$ vs. $`O(n\log^2 n)`$ at $`t = 1/\lceil\sqrt{\log_2 n}\rceil`$. |
| **Ch. 14: Input Exploration & `#W[1]` Sharing** | Arbitrary shared-wire weak circuits reach $`\mathbb{E}[K] \le 1 + 3q + 50H`$ distinct primary inputs (`\|\hat{F}\|_1 <= \sqrt{2} 4^q e^{16H}`), replacing $`m`$ coins by $`O(q + H + \log(1/\eta) + \log\log m)`$ seed bits (`P` when $`H, w = O(\log n)`$). | Universal private-selector lists at $`H = 0`$ require $`\Omega(G/\log G)`$ tapes; **one** exact acceptance probability at $`H = k - 1`$ or **one** $`(k-1)`$-selector Walsh coefficient at $`H = 0`$ recovers $`k! m_k`$ bipartite $`k`$-matchings (`#W[1]`-hard). |
| **Ch. 15–16: Private Activity $`V = \sum t_v^2 I_v`$** | Damped analytic continuation decides gap in $`\mathrm{P}`$ at rate $`a \ge \kappa(\tau) = d(\tau)/\tau^2`$ (`a >= 1/2` for vanishing bias, incl. endpoints), and at $`a = 1/4, g = 1/3`$ for every fixed moment budget $`\mathbb{E}_0[e^{V/4}] \le M \lt 3/2`$. | `PromiseBPP`-hard for all $`0 \lt a \lt \kappa(\tau)`$ (`0 < a < 1/2`), and **at the exact cutoff $`\mathbb{E}_0[e^{V/4}] \le 3/2`$** via coarse-step + fine-walk concentration (`11110000` 8-site audit separates $`9/16`$ true drift from $`5/8`$). |
| **Ch. 17–18: Reverse Entropy & Two-Gate $`D_2`$** | Degree-7 spin integration of $`e^y \ge 1 + y + \alpha y^2`$ decides gap in $`\mathrm{P}`$ **at and below** $`D_{\mathrm{KL}}(P_0 \Vert P_t) \le \ell = \ln(3/2)`$, and two-gate exclusive routing extends $`\mathrm{P}`$ to $`D_2 \le \ell + 2^{-CN}`$. | Dyadic guards are `PromiseBPP`-hard at $`0 \lt D - \ell \le 2^{-N^\eta}`$ ($`\forall \eta \lt 1/2`$) with $`\frac{1}{2}\mathbb{E}_0[V] \le \ell`$; 3-check endpoint guards reach $`0 \lt D_2 - \ell \le 2^{-N^\eta}`$ ($`\forall \eta \lt 1`$); serial guards under $`P_0`$ obey the tight $`2^{-\Theta(\sqrt{N})}`$ law. |

---

## Part V. Unified Ledger of Open Mathematical Obligations

| # | Open Problem | Best Proven Result to Date | Exact Remaining Mathematical Barrier |
| :--- | :--- | :--- | :--- |
| **O1** | **Explicit Unrestricted $`B_2`$ Bound Beyond $`5n`$ / Formalizing Cutwidth** | $`4n - O(\log n)`$ via local elimination; $`> 4.6177n`$ via anisotropic `(41/59, 30/41)` cubic-kernel cutwidth on Li's extractor (vs. `5.0872n`–`5.1336n` external linear record). | Formalize global cubic-kernel / Hilbert-placement invariants in zero-dependency Lean, or push multi-step spine unmasking + Blum minimality. |
| **O2** | **Unconditional Explicit `3.05n` Quadratic Disperser** | `3.05n - 5.1t` Lean theorem (`WeightedQuadElim.lean`) + explicit disperser when $`h = o(n)`$ and $`p \le n - h + o(n)`$ (Ch. 7). | Handle gate-elimination-reachable systems $`a_i b_i = \ell_i`$ ($`K \le 2.04n`$) with excess factor directions $`p > n - h + \Omega(n)`$. |
| **O3** | **Single-Budget Polynomial–Hadamard Cutoff** | Closed for tagged $`T_G`$ ($`\iff \mathrm{P}=\mathrm{NP}`$, Suite 1); $`N=16, 24`$ $`c=1`$ collisions excluded, $`N=2^k`$ Lucas invariant proved, and multi-step drift amortization refuted by $`s^*`$ (Suite 2). | Prove width-$`1`$ circuit-size concentration $`C_+ - C_- \in [L_N, L_N+1]`$ on unmodified PH switches, or establish conditional hardness/independence of single-budget PH. |
| **O4** | **Six-Input Exclusion for Affine Pair Test $`R_0`$** *(RESOLVED)* | **Settled negatively (`[Written + Replay]`):** $`\forall f : \mathbb{F}_2^6 \to \mathbb{F}_2,\ \mathrm{parDef}(f) \ge 1 \implies \neg R_0(f)`$, fixing $`n^* = 7`$ and $`t + 7 \le n`$ ($`3n - 9`$, Suite 4). | Optional kernel formalization of the `3,011`-orbit / `4,590,592`-lift quotient certificate in Lean (`FiniteWitness.lean`). |
| **O5** | **Sharp $`\mathrm{P}`$ vs. $`\mathrm{BPP}`$ & Weak-Gate Thresholds** | Activity rate $`a \ge 1/2`$ (`P`) vs. $`a \lt 1/2`$ (`BPP`); moment $`M \lt 3/2`$ (`P`) vs. $`M = 3/2`$ (`BPP`); $`D_2 \le \ln(3/2)+2^{-CN}`$ (`P`) vs. $`+2^{-N^\eta}`$ (`BPP`). | Close weak-gate parity ($`\Omega(n\log n)`$ vs. $`O(n\log^2 n)`$ at $`t = \Theta((\log n)^{-1/2})`$), 4-address half-parity mux, and $`t \le (\log_2 G)/\sqrt{G}`$ ($`\implies 2^{O(\sqrt{S\log S})}`$ `BPP`). |
| **O6** | **Levin's Question (Unconditional NP-Hardness of MCSP)** | Conditional 1-query reduction (H1–H4); single-budget cubic $`T_G`$ cutoff $`\iff \mathrm{P}=\mathrm{NP}`$; Chen $`(n,k)`$ grammar cutoff refuted. | Construct one uniform total writer + computable cutoff surviving **unrestricted** $`B_2`$ minimization on NO instances without H1–H4. |

---

## Part VI. Concrete Strategic Plan Toward an Actual Mathematical Breakthrough

> [!IMPORTANT]
> **Strategic Triage Principle:** Attempting to prove $`\mathrm{P} = \mathrm{BPP}`$ or unconditional $`\mathrm{NP}`$-hardness of MCSP head-on runs directly into classical relativization, natural-proofs, and black-box derandomization barriers. By contrast, **four concrete problems in Table V (O1, O2, O3, O4/O5)** sit at the exact boundary of techniques we have *already built and verified*, carry **zero** Razborov–Rudich natural-proofs obstruction (explicit disperser gate elimination and finite/reduction dichotomies evade natural proofs because disperser properties have tiny constructive projections or concern specific writers), and would each constitute a **major, publishable unconditional breakthrough**.

Below is the ranked four-campaign roadmap, ordered by **(Scientific Impact $`\times`$ Concrete Mathematical Tractability)**, with explicit lemmas, falsification gates, and fallback theorems so **every campaign is guaranteed to yield a sharp theorem**.

---

### Flagship Campaign 1 (World-Record Target): Breaking $`4n`$ for Explicit Unrestricted $`B_2`$ Circuits
**Goal:** Prove an unconditional **$`C_{B_2}(f) \ge (4 + \varepsilon_0) n - C \log_2 n`$** lower bound ($`\varepsilon_0 \in [1/20, 1/4]`$) for Li's explicit polynomial-time affine extractor $`f \in \mathrm{P}`$ — surpassing the standing $`4n - O(\log n)`$ barrier on unrestricted $`B_2`$ circuits.

#### Why This Is Newly Within Reach
Suite 3 + our multi-step experiments stripped away every decoy mechanism and isolated the **exact** reason $`4n`$ held:
1. At $`q = 0`$, any $`\mathrm{AGL}(I_t, 2)`$-minimal circuit $`C_t`$ failing all 1-step and 2-step pincer moves ($`\sigma_1 \le 0`$ and $`\sigma_1 + \sigma_2 \le 0`$) **cannot** have:
   - unbranched unique-bottom bridges of depth $`\ge 2`$ (Bridge Lemma Thm 6.1);
   - canalizing $`H_i`$ above bottom `AND` gates (Canalizing-$`H`$ Thm 6.2);
   - equation-coupled $`H_i = g_i \oplus e_i`$ (Prop. 1.1 at fan-out $`1`$; Step-2 Degree Inheritance $`\sigma_2 \ge +3`$ at fan-out $`\ge 2`$);
   - variables with $`\deg(p) = 1`$ ($`\sigma_1 \ge +4`$ via partner kill + D4) or $`\deg_{\text{eq}}(p) = 1, \deg_{\text{gate}}(p) = 1`$ ($`\Sigma_2 \ge +5`$ via the Reparameterization–D4 Domino Cascade);
   - 2-regular cycles of bare `AND` gates with $`\deg_{\text{eq}} = 0`$ ($`\Sigma_2 = +6`$ via Step-2 Cycle-D4);
   - overlapping butterfly $`g`$-XOR DAGs ($`\Sigma_2 \ge +1`$ via Fan-Out Inheritance).
2. The **only** surviving $`\sigma_1 = \sigma_2 = 0`$ skeleton is a **disjoint/layered mask spine** (such as the Self-Masked Balanced Spine), where killing an $`r`$-product mask $`P_\ell`$ in $`r`$ hyperplane steps yields **$`\Sigma_r \ge M_\ell - \text{deficit}(P_\ell) \approx +2r`$** ($`+2.0`$ surplus/step!) whenever $`M_\ell`$ is at least twice $`r`$, while low-mask-rank bilinear combiners $`\bigoplus_i (e_i \oplus P_0)(f_i \oplus P_1)`$ violate $`\mathrm{AGL}(I_t, 2)`$-minimality by Corollary 7.2 ($`4n - 1 \to 2.5n + O(1)`$).

#### Concrete 4-Milestone Execution Plan
- **Milestone 1.1 (Formalize the Zero-Surplus Skeleton Theorem at $`q = 0`$):** Prove on paper that if $`(C_t, I_t)`$ is $`\mathrm{AGL}(I_t, 2)`$-minimal and D1–D4 + `D_SEM` normalized at $`q_t = 0`$, and every $`\le 2`$-step Constructive Pincer move achieves $`-\Delta W_t^{(\varepsilon)} + (10 + \beta + \varepsilon)\Delta a_t \lt  0`$ under
  
```math
W_t^{(\varepsilon)} = s_t + 4 q_t + (6 + \beta) I_t,
```

  then $`(C_t, I_t)`$ decomposes into bottom `AND` pairs $`g_1, \dots, g_B`$ ($`B \le I_t / 2`$), a forest of XOR mask spines $`P_1, \dots, P_L`$, and a 2-regular / weight-$`\ge 3`$ equation-and-mask layer feeding $`C_{\text{top}}`$.
- **Milestone 1.2 (Falsification Gate — Deep Masking Pyramid & Weight-$`\ge 3`$ Equation Audit):** Write a symbolic (truth-table-free!) Python linear-programming / graph-search solver over `SemiState` (handling $`n = 20..60`$ in milliseconds by replacing `wire_tts` with symbolic $`\mathbb{F}_2`$-polynomial / rank checks) to test the **two remaining candidate escapes**:
  1. *Multi-layer masking pyramids* ($`P^{(1)} \to Q^{(2)} \to P^{(3)} \dots`$);
  2. *Bounded-fan-out ternary/weight-$`\ge 3`$ affine DAGs* ($`u = x_1 \oplus x_2`$ feeding $`\le 3`$ weight-3 equations $`v_j = u \oplus x_{2+j}`$).
  Optimize an adversary LP to find the **exact infimum** $`\varepsilon^* \ge 0`$ of $`\max_{\text{macro-move } M,\, |\Delta a_M| \le 0.4 I_t} \frac{-\Delta s_M - 6|\Delta I_M|}{|\Delta a_M|} - 4`$ subject to $`\mathrm{AGL}(I_t, 2)`$-minimality and bilinear non-factorability.
- **Milestone 1.3 (Prove Either $`(4 + \varepsilon^*)n - O(\log n)`$ or the Exact Pyramid Conservation Barrier):**
  - *If $`\varepsilon^* > 0`$ (e.g. $`\varepsilon^* \ge 1/12`$):* Prove the **Macro-Unmasking + Blum Win–Win Theorem**, yielding an **unconditional world-record $`(4 + \varepsilon^*)n - O(\log n)`$ explicit $`B_2`$ circuit lower bound**!
  - *If $`\varepsilon^* = 0`$ via a concrete pyramid/ternary-affine family:* That LP immediately outputs an explicit $`>4n`$ family defeating *all* $`o(n)`$- and macro-step elimination rules — a landmark impossibility theorem extending Part 7 §7.1 from bounded windows to unrestricted macro-restrictions!
- **Milestone 1.4 (Resolve `q = 1` Pair-State Transitions Cleanly):** Ensure any macro-restriction starts and ends at $`q = 0`$ (using `fix_param` / `fix_eq` / completed `Case 4 + res/diag` cycles) so $`q > 0`$ never accumulates across macro-epochs.

---

### Campaign 2 (Lean-Backed `3.05n` Explicitisation): Closing the $`p > n - h`$ Quadratic-Disperser Gap
**Goal:** Construct an explicit polynomial-time function $`F : \mathbb{F}_2^n \to \mathbb{F}_2`$ satisfying `QuadDisperser K s F` at $`K = \lceil 2.04n \rceil + 1`$ and $`s = 2^{o(n)}`$ (or $`2^{\mathrm{polylog}\,n}`$), immediately unlocking `WeightedQuadElim.lean`'s machine-checked **$`C_{B_2}(F) \ge 3.05n - o(n)`$** theorem (and providing a second independent route to explicit $`>3n`$ bounds on quadratic varieties).

#### Concrete 3-Milestone Execution Plan
- **Milestone 2.1 (Exploit Gate-Elimination Reachability — Obligation O2 + O5):** Audit `WeightedQuadElim.lean` to extract the **exact structural invariants** of the quadratic list $`\mathcal{Q}_T = \{a_i b_i = \ell_i\}_{i=1}^K`$ generated along a `< 3.05n` gate-elimination trace! Unlike arbitrary 2-CNF Horn encodings (Ch. 7.5), every equation introduced in `WeightedQuadElim.lean` eliminates at least $`3.05`$ gates of the *same* circuit, tightly bounding the total fan-out and incidence structure of $`\{a_i, b_i, \ell_i\}`$.
- **Milestone 2.2 (Crossing-Rank vs. Upward-Closure Win–Win):** Combine the two halves of Codex Chapter 7 (§7.2–7.3 and §7.7) into a single **Rank–Closure Dichotomy** on fibers of $`\ell(x) = c`$:
  - *Low factor-direction redundancy ($`p - r`$ small):* Theorem 7.2 extracts a $`(\Omega(\log n))`$-dimensional affine flat directly, where **Li's explicit affine extractor** disperses.
  - *High factor-direction redundancy ($`p > n - h + \Omega(n)`$):* Test whether decomposing the 2-CNF implication/conflict graph into high-treewidth/high-crossing-rank vs. product components allows XORing Li's affine extractor with an explicit **sum-of-small-bias / Bourgain–Chattopadhyay–Li non-linear extractor** (whose failure under degree-2 / 2-CNF conditioning is controlled by §7.7's $`(1 - \delta^2)^r`$ crossing-rank decay!).
- **Milestone 2.3 (Small-$`n`$ SAT / Python Calibration):** Test candidate explicit combiners $`F(x) = \mathrm{Li}(x) \oplus Q_{\text{aux}}(x)`$ against worst-case high-$`p`$ rank-two varieties (such as $`\bigwedge_{j=1}^{n/3} \text{clause-gadget}_j`$) at $`n = 12..18`$.

---

### Campaign 3 (Phase 1 Executed — `n = 6` $`R_0`$ Settled & Single-Budget PH §14 Routes Obstructed)
**Outcome of Phase 1 Execution ([six-input-r0-impossibility.md](../../research/proofs/six-input-r0-impossibility.md), [polynomial-hadamard-obstructions-and-frontier.md](../../research/proofs/polynomial-hadamard-obstructions-and-frontier.md)):**
1. **Six-Input $`R_0`$ (`README.md` line 85) — COMPLETELY RESOLVED NEGATIVELY:**
   - Proved across all $`2^{64}`$ six-input Boolean functions that **$`\mathrm{parDef}(f) \ge 1`$** on parity squares alone (hence $`\neg R_0(f)`$): minimum monochromatic chord multiplicity $`b_0 \le 2`$ is analytically impossible (forcing $`b(w) \ge 3`$ on all $`63`$ shifts and $`k \ge 20`$), $`b_0 = 3`$ forces $`|S_A| \ge 15`$ across the $`8`$ cosets of $`\{0,1,2,3\}`$ (eliminating $`k = 21, 22`$), and bit-sliced verification over the $`12`$ shift-free $`\mathrm{AGL}(5, 2)`$ orbits, $`3{,}011`$ canonical $`(S_B, S_A)`$ hitting-set pairs, and $`4{,}590{,}592`$ shear-reduced lifts yields **$`0`$** functions with $`\mathrm{parDef} = 0`$ (with minimum $`(\mathrm{parDef}, \mathrm{oddDef}) = (12, 0)`$ matching `nearWitness6`). Combined with `seven_remaining_of_no_six`, this fixes $`n^* = 7`$ and sharpens Demenkov–Kulikov's universal $`R_t`$ ceiling to **$`t + 7 \le n`$ ($`3n - 9`$)**.
2. **Single-Budget PH Cutoff at $`K(N) = N/2 + \lfloor\sqrt{N}\rfloor`$ — Both §14 Routes Analytically Obstructed:**
   - *Refutation of multi-graph drift amortization across $`\lfloor\sqrt{N + 8s}\rfloor`$ jumps:* The valid tight adversary $`s^*(H) := C_{B_2}(T_H) - \mathbf{1}_{[\tau(H) \gt K(N)]}`$ satisfies $`s^*(\mathcal{G}^{(s)}) \equiv C_0`$ whenever $`C_{B_2}(T_{\text{NO}}) = C_{B_2}(T_{\text{YES}}) + 1`$, proving that unlike fixed-graph multi-budget queries $`s(H, k)`$, multi-candidate pruning **cannot** amortize even $`+1`$ gate of upward drift across distinct padded graphs without width-$`1`$ interval control $`C_+ - C_- \in [L_N, L_N + 1]`$.
   - *Resolution of the concrete $`c = 1`$ translation feasibility test (§14.2):* Proved the exact MSB bit-slice Lucas + modulo-$`4`$ top-row invariant at all $`N = 2^k`$ ($`k \ge 4`$) reducing $`u_* = 2^k - 1`$ to $`\lceil \frac{k+2}{2} \rceil \lfloor \frac{k+2}{2} \rfloor - 1`$ power-of-two pairs, and exhaustively proved **$`0`$** admissible graph pairs obey $`P_{H'}(X) = P_H(X + 1)`$ at $`N = 16`$ ($`16!`$ labelings) and $`N = 24`$ ($`24!`$ labelings across $`K_{3,3}`$ and the triangular prism).
   - *Injectivity-counting barrier on short negative exact-size certificates (§14.1):* Lagrange interpolation proves $`H \mapsto T_H`$ is injective on all labeled graphs, forcing UNSAT images of instance-preserving reductions into $`C_{B_2}(T_{H_\phi}) = \Omega(|\phi|/\log|\phi|) = N^{\Omega(1)}`$ where $`\mathrm{NP}`$ exact-size certificates require $`\mathrm{NP}`$ lower-bound witnesses for $`\mathrm{coMCSP}`$.

---

### Campaign 4 (Randomized-Circuit Phase-Transition Sharpness)
**Goal:** Tighten the quantitative derandomization vs. `BPP`-completeness phase transitions in Part IV:
1. **Parameterized / Bounded-Treewidth Weak-Bias Simulation (`H = \omega(1)`):** Test color-coding / tree-decomposition contraction on Ch. 11.2's reverse-topological Walsh spin recurrence to replace $`G^{O(d)}`$ by $`2^{O(d \cdot \mathrm{tw}(C))} \mathrm{poly}(G)`$ (pushing deterministic gap decision from $`H = O(1)`$ to $`H = O(\log G / \mathrm{tw}(C))`$!) or prove `#W[1]`-hardness of the order-$`d`$ Walsh-spin sum on general DAGs.
2. **Collapsing the Pairwise Horn Degree Gap $`\Delta \in [7, 672]`$:** Replace Ch. 8.5's 256-permutation Pippenger voter with constant-arity iterated majority / expander restoration (as in Ch. 9.5's fan-in-2 tree!) using fresh auxiliary core bits per binary vote gate so every core bit has fan-in $`2`$ and fan-out $`2`$ — potentially dropping the `PromiseBPP`-completeness degree bound from **$`672`$ all the way down to $`\approx 15\text{--}21`$** (within a factor of $`2\text{--}3`$ of the exact $`\Delta = 6 / 7`$ tree threshold!).

---

## Summary Execution Schedule & Go/No-Go Checkpoints

```mermaid
flowchart LR
    P1["Phase 1 (COMPLETED): Campaign 3 — n=6 R_0 Settled Negatively (n*=7, 3n-9) + PH c=1 & Drift Barriers"] --> P2["Phase 2 (Active Frontier): Campaign 1 — Global Cutwidth (>4.6177n) & Formal Hilbert/Bilinear Bounds"]
    P2 --> P3["Phase 3 (Explicit 3.05n): Campaign 2 — Reachable Rank-Two Crossing-Rank + Upward-Closure Disperser"]
    P3 --> P4["Phase 4 (BPP Sharpness): Campaign 4 — Horn Degree 672 -> ~21 Compression & FPT Weak-Bias Expansion"]
```

| Phase | Target | Concrete First Verification Gate | Guaranteed Scientific Payoff |
| :--- | :--- | :--- | :--- |
| **Phase 1 *(Done)*** | **Single-Budget PH Cutoff & $`n=6`$ $`R_0`$** (Campaign 3) | Verified $`3{,}011`$-orbit / $`4{,}590{,}592`$-lift $`n=6`$ $`R_0`$ exclusion + $`N=16,24`$ $`c=1`$ PH exclusion & $`s^*`$ drift barrier. | **Achieved:** Settled `README.md` $`n=6`$ $`R_0`$ (`n* = 7`, `3n - 9`) and resolved `ordinary-open-problems.md` §1–2 obstructions. |
| **Phase 2** | **Explicit $`(4 + \varepsilon)n - O(\log n)`$ $`B_2`$ Lower Bound** (Campaign 1) | Symbolic truth-table-free `SemiState` pyramid & ternary-affine solver at $`n = 20..60`$ computing exact $`\varepsilon^*`$. | **Either** a world-record $`>4n`$ explicit $`B_2`$ circuit lower bound ($`\varepsilon^* > 0`$) **or** an unconditional macro-elimination barrier theorem ($`\varepsilon^* = 0`$). |
| **Phase 3** | **Explicit `3.05n` Quadratic Disperser** (Campaign 2) | Audit `WeightedQuadElim.lean` reachable variety degrees + test `Li(x) ^ Q_aux(x)` at $`n = 12..18`$. | Bridges `McspLean`'s flagship `3.05n` Lean proof from non-explicit counting toward $`\mathrm{P}`$. |
| **Phase 4** | **Horn Degree & Weak-Bias Thresholds** (Campaign 4) | Re-compile Ch. 8 voter via fan-in-2 tree restoration ($`k`$ small) + test FPT Walsh recurrence. | Compresses the $`6 \leftrightarrow 672`$ Horn gap by $`>30\times`$ and sharpens Ch. 11's $`1/\sqrt{G}`$ frontier. |
