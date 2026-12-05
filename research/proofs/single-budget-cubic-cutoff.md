# Single-budget cubic cutoffs via cross-wire transposition and the decomposable-writer meta-theorem

Let $T_G((b, e), (c, f))$ be the repository's four-block tagged edge-incidence truth table $(D \lor A,\ D;\ A,\ D)$ on an edge-numbered simple triangle-free graph $G$, with unused binary edge addresses padded by zero. Part 9 proved two results for this table:

1. Its minimum all-ones rectangle cover is **exactly** $m + \tau(G)$ (`TaggedRectangles.lean`), so $(G, k) \mapsto (T_G, m + k)$ is an unconditional deterministic polynomial-time reduction from Triangle-Free Cubic Vertex Cover to Minimum Rectangle Cover.
2. When a polynomial-time cutoff $s(G, k)$ must work at **every** cover budget $k$ on the same graph $G$, such a cutoff exists on connected simple triangle-free cubic graphs if and only if $\mathrm{P} = \mathrm{NP}$ (`connected-cubic.md`, `IntervalPruning.lean`).

That left open whether a polynomial-time cutoff $s(G)$ can exist at **one single fixed budget schedule** $K(N)$—in particular at the monograph's square-root budget $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$, where $N = |V(G)|$ and no auxiliary integer $k$ is supplied. It also left open whether internal edge-renumbering policies (lexicographic edge sorting or Babai–Luks graph canonization), polynomial cover slack, or non-uniform $\mathrm{P}/\mathrm{poly}$ advice can evade the multi-budget barrier.

This note settles all of those questions:

- **Theorem 1 (Single-budget connected cubic cutoff equivalence).** Fix $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$. On connected simple triangle-free cubic graphs $G$ of even genuine edge count $M$, a deterministic polynomial-time cutoff $s(G)$ satisfying $\tau(G) \le K(|V(G)|) \iff C_{B_2}(T_G) \le s(G)$ exists **if and only if $\mathrm{P} = \mathrm{NP}$**. Moreover, a $\mathrm{FP}/\mathrm{poly}$ circuit family for $s$ exists **if and only if $\mathrm{NP} \subseteq \mathrm{P}/\mathrm{poly}$** (collapsing $\mathrm{PH} = \Sigma_2^p$), and a bounded-error randomized algorithm for $s$ exists **if and only if $\mathrm{NP} \subseteq \mathrm{BPP}$**.
- **Proposition 1 (One wire transposition separates rectangle cover from $C_{B_2}$).** Swapping the least-significant row-edge bit $e_0$ with the least-significant column-edge bit $f_0$ preserves $C_{B_2}(T_G)$ identically, fixes the equality diagonal $D$ pointwise, and yet changes the minimum rectangle cover $m + \tau(G)$. Already on $6$ vertices and $6$ edges there is a connected bipartite subcubic pair $(G_6, G'_6)$ with $\mathrm{rect}(T_{G_6}) = 8$, $\mathrm{rect}(T_{G'_6}) = 9$, and $T_{G'_6}(e, f, b, c) = T_{G_6}((f_0, e_1, e_2), (e_0, f_1, f_2), b, c)$ on all $256$ inputs.
- **Theorem 2 (Sublinear-wrapper cutoff meta-theorem: advice, randomized error, polynomial slack, $O(\log^2 |V|)$ windows, and local-neighborhood canonized graphs).** Any polynomial-time writer $W(G)$ whose $L \times L$ triangular instance grids satisfy $|C_{B_2}(W(\mathcal{G}_+)) - C_{B_2}(W(\mathcal{G}_-))| = o(L)$ admits no polynomial-time (resp. $\mathrm{FP}/\mathrm{poly}$, $\mathrm{BPP}$) cutoff unless $\mathrm{P} = \mathrm{NP}$ (resp. $\mathrm{NP} \subseteq \mathrm{P}/\mathrm{poly}$, $\mathrm{NP} \subseteq \mathrm{BPP}$), even when restricted to a window of $O(\log^2 |V|)$ budgets around $K(N)$, even under polynomial promise slack $\tau(G) \le k$ vs. $\tau(G) > k + |V|^{1-\varepsilon}$, and even if the writer discards caller edge labels via lexicographic edge sorting or local-neighborhood (WL + BFS-from-beacon) canonization on rigid cubic graphs.

---

## 1. Breaking Whitney's theorem by a cross-wire transposition

Why can't one simply permute edge labels to make two non-isomorphic connected graphs share the same circuit minimum? Any bijection $\pi$ applied *separately* to the row edge $e$ and column edge $f$ maps the off-diagonal incidence block $A_G(e, f)$ to $A_G(\pi(e), \pi(f))$, inducing an isomorphism of line graphs $L(G') \cong L(G)$. By **Whitney's line-graph isomorphism theorem** (1932), for connected simple graphs of order at least $5$ (excluding the $(K_3, K_{1,3})$ exception), $L(G') \cong L(G)$ implies $G' \cong G$ and hence $\tau(G') = \tau(G)$.

In ordinary single-output $B_2$-MCSP, however, all $2r + 2$ input bits $(e_0, \dots, e_{r-1}, f_0, \dots, f_{r-1}, b, c)$ of $T_G$ are **primary wires of one Boolean circuit**, and permuting any two primary wires preserves $C_{B_2}$ identically. Define the **cross-wire transposition** $\sigma$ on $`\{0,1\}^r \times \{0,1\}^r \times \{0,1\}^2`$ by exchanging only the least-significant bits $e_0$ and $f_0$:

```math
\sigma(e, f, b, c) = \bigl((f_0, e_1, \dots, e_{r-1}),\ (e_0, f_1, \dots, f_{r-1}),\ b,\ c\bigr).
```

Write each address $0 \le e \lt  2^r$ as $e = 2p + \varepsilon$ with $0 \le p \lt  2^{r-1}$ and $`\varepsilon \in \{0, 1\}`$.

**Lemma 1 (Cross-wire incidence involution).** *Suppose $G$ and $G'$ are simple graphs with the same **even** number $M = 2P$ of genuine edges ($M \le 2^r$). Then $T_{G'} = T_G \circ \sigma$ holds on all $4 \cdot 2^{2r}$ inputs if and only if, for all $0 \le p, q \lt  P$:*
1. $A_{G'}(2p, 2q) = A_G(2p, 2q)$ *(even-even incidences agree)*,
2. $A_{G'}(2p+1, 2q+1) = A_G(2p+1, 2q+1)$ *(odd-odd incidences agree)*,
3. $A_{G'}(2p, 2p+1) = A_G(2p, 2p+1)$ *(within-pair incidences agree)*, and
4. $A_{G'}(2p, 2q+1) = A_G(2p+1, 2q)$ for all $p \ne q$ *(cross-parity incidences transpose)*.

*Whenever these four conditions hold, $C_{B_2}(T_{G'}) = C_{B_2}(T_G)$.*

**Proof.** Because $M = 2P$ is even, $e \lt  M \iff p \lt  P$. Writing $\sigma(2p + \varepsilon, 2q + \delta, b, c) = (2p + \delta, 2q + \varepsilon, b, c)$, validity $[e \lt  M \land f \lt  M] = [p \lt  P \land q \lt  P]$ is unchanged by $\sigma$. Moreover,

```math
(2p + \delta = 2q + \varepsilon) \iff (p = q \land \delta = \varepsilon) \iff (2p + \varepsilon = 2q + \delta),
```

so the equality diagonal $D(e, f) = [e \lt  M \land e = f]$ is fixed pointwise by $\sigma$. Since $b, c$ are untouched, $T_{G'} = T_G \circ \sigma$ holds everywhere iff $A_{G'}(2p + \varepsilon, 2q + \delta) = A_G(2p + \delta, 2q + \varepsilon)$ for all $0 \le p, q \lt  P$ and $`\varepsilon, \delta \in \{0,1\}`$. Setting $(\varepsilon, \delta) = (0,0)$ and $(1,1)$ gives (1) and (2). On $p = q$, symmetry of $A_G$ gives $A_G(2p+1, 2p) = A_G(2p, 2p+1)$, yielding (3). On $p \ne q$, $(\varepsilon, \delta) = (0,1)$ and $(1,0)$ reduce by symmetry to (4). Finally, precomposing any $B_2$ circuit with a transposition of two primary input wires leaves its gate count unchanged, so $C_{B_2}(T_{G'}) = C_{B_2}(T_G)$. $\square$

### Minimal 6-vertex witness ($8$ rectangles vs. $9$ rectangles)

On $`V = \{0, 1, 2, 3, 4, 5\}`$ with $M = 6$ edges ($P = 3$, $r = 3$), set:
- $G_6 = \bigl((0,2),\ (0,3),\ (0,4),\ (1,2),\ (1,4),\ (1,5)\bigr)$,
- $G'_6 = \bigl((0,1),\ (0,4),\ (0,5),\ (1,3),\ (2,5),\ (3,5)\bigr)$.

Both graphs are simple, connected, bipartite (hence triangle-free), and of maximum degree $3$. In $G_6$, $`\{0, 1\}`$ covers all six edges, and two disjoint edges $(0,3), (1,5)$ give $\tau(G_6) = 2$. In $G'_6$, the three pairwise disjoint edges $(0,4), (1,3), (2,5)$ form a perfect matching covered by $`\{0, 3, 5\}`$, giving $\tau(G'_6) = 3$. One checks directly that $(G_6, G'_6)$ satisfies Lemma 1(1)–(4):
- Even edges $(0, 2, 4)$ form a $3$-edge path in both graphs;
- Odd edges $(1, 3, 5)$ form a $2$-edge path $(e_3, e_5)$ plus disjoint edge $e_1$ in both graphs;
- Within-pair incidences are $(1, 0, 1)$ at $p = 0, 1, 2$ in both graphs;
- Nonzero cross-parity incidences ($p \ne q$) transpose between $G_6$ and $G'_6$: in $G_6$, $e_0=(0,2)$ meets $e_3=(1,2)$, $e_2=(0,4)$ meets $e_1=(0,3)$, and $e_4=(1,4)$ meets $e_3=(1,2)$ and $e_5=(1,5)$, matching $A_{G'_6}(2p, 2q+1) = A_{G_6}(2p+1, 2q)$ across all $p \ne q$; checking all $256$ entries confirms $T_{G'_6} = T_{G_6} \circ \sigma$ identically (`check_single_budget_cubic.py`).

By `TaggedRectangles.lean`, $\mathrm{rect}(T_{G_6}) = 6 + 2 = 8$ whereas $\mathrm{rect}(T_{G'_6}) = 6 + 3 = 9$, because rectangle covers are defined relative to the fixed bipartition $((b,e), (c,f))$, which $\sigma$ crosses.

---

## 2. Paired connected cubic SAT selector at $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$

To prove Theorem 1, we construct for any two 3-CNFs $(\phi_0, \phi_1)$ two **connected, simple, triangle-free, 3-regular** graphs $(G_{\text{left}}, G_{\text{right}})$ of common order $N$ and even edge count $M = 3N/2$ satisfying Lemma 1, with

```math
\tau(G_{\text{left}}) = K(N) + 1 - \mathbf{1}_{\phi_0 \in \mathrm{SAT}}, \qquad
\tau(G_{\text{right}}) = K(N) + 1 - \mathbf{1}_{\phi_1 \in \mathrm{SAT}}.
```

### 2.1 Rooted cubic CNF cell with a neutral bridge port

Pad $\phi_0$ and $\phi_1$ with tautological clauses $(v \lor \neg v \lor \neg v)$ so both have the same variable range $`\{1, \dots, \nu\}`$ (every variable occurring at least once) and the same number of width-$`3`$ clauses. Following `connected-cubic.md`, introduce a private variable $z_C$ for each width-$`3`$ clause $C = (a \lor b \lor c)$ to split $(\neg t \lor a \lor b \lor c)$ into $(\neg t \lor a \lor z_C)$ and $(\neg z_C \lor b \lor c)$, and prepend the unit clause $(t)$ on a fresh guard variable $t$.

Let $P_{\text{occ}}$ be the total number of literal occurrences, $m_{\text{cl}}$ the number of resulting clauses, and $r_{\text{core}}$ the number of edges in the subcubic variable-cycle / clause-clique occurrence graph. Its unit-clause vertex $u$ has degree $1$. Double-subdividing every core edge produces a connected simple triangle-free subcubic graph on $3P_{\text{occ}} + 2r_{\text{core}}$ vertices where $u$ still has degree $1$:
- Maximum independent sets **excluding** $u$ have size exactly $\alpha_{\text{core}} = P_{\text{occ}} + m_{\text{cl}} - 1 + r_{\text{core}}$ regardless of whether $\phi$ is satisfiable (attained by setting $t = 0$ and every split variable $z_C = 0$).
- Maximum independent sets **including** $u$ reach $\alpha_{\text{core}} + 1$ if and only if $\phi \in \mathrm{SAT}$ (and at most $\alpha_{\text{core}}$ when $\phi \notin \mathrm{SAT}$).

Recall the $7$-vertex $K_{3,3}$ neutralizer $N_1(v)$ from `connected-cubic.md`: take $K_{3,3}$ on $`\{a_0, a_1, a_2\} \times \{b_0, b_1, b_2\}`$, subdivide $(a_0, b_0)$ once at $z$, and add edge $(v, z)$ ($11$ edges). All $7$ internal vertices have degree $3$, $v$ gains $+1$ degree, and the maximum independent set among the $7$ internal vertices is **$`3`$ both when $v$ is chosen and when $v$ is omitted** (`{a_0, a_1, a_2}` avoids $z$; if $z$ is chosen, $`\{a_1, a_2\} \times \{b_1, b_2\}`$ contributes at most $2$, giving $1 + 2 = 3$).

For the **last** degree-deficient non-root vertex $v_{\text{last}}$, replace $N_1(v_{\text{last}})$ by a **two-port neutralizer** $N_2(v_{\text{last}})$: subdivide *two* disjoint edges of $K_{3,3}$, $(a_0, b_0)$ at $z_{\text{att}}$ (joined to $v_{\text{last}}$) and $(a_1, b_1)$ at $z_{\text{br}}$ ($8$ internal vertices, $12$ edges). Here $z_{\text{br}}$ retains degree $2$ as a **bridge port**, and under all four truth assignments to $`(z_{\text{att}}, z_{\text{br}}) \in \{0,1\}^2`$, the maximum independent set on the $8$ internal vertices is still at most $3$, attained at $(z_{\text{att}}, z_{\text{br}}) = (0, 0)$ via $`\{a_0, a_1, a_2\}`$:
- $(0,0) \mapsto 3$ via $`\{a_0, a_1, a_2\}`$;
- $(1,0) \mapsto 1 + \alpha(K_{2,2}) = 3$; $(0,1) \mapsto 1 + \alpha(K_{2,2}) = 3$;
- $`(1,1) \mapsto 2 + \alpha(\{(a_2, b_2)\}) = 3`$.

Let $H(\phi)$ denote this rooted cell: every vertex has degree $3$ except $\deg(u) = 1$ and $\deg(z_{\text{br}}) = 2$; excluding $u$ gives maximum independent set $\alpha_H$ (achieved with $z_{\text{br}}$ also excluded!), and including $u$ gives $\alpha_H + 1$ iff $\phi \in \mathrm{SAT}$.

### 2.2 Preserver cap $C_{\text{keep}}$, killer cap $C_{\text{kill}}$, and the 4-vertex cross-hub

Define two triangle-free 2-port caps that raise a degree-$`1`$ root $u$ to degree $3$:
- **Preserver cap $C_{\text{keep}}(u)$** ($14$ vertices, $22$ edges): attach two disjoint copies of $N_1(u)$. Its internal vertices contribute **$`+6`$** whether $u$ is in or out of the independent set, so $\alpha(H(\phi) \cup C_{\text{keep}}(u)) = \alpha_H + 6 + \mathbf{1}_{\phi \in \mathrm{SAT}}$.
- **Killer cap $C_{\text{kill}}(u)$** ($22$ vertices, $34$ edges): attach one copy of $N_1(u)$, plus a new vertex $w$ joined to $u$ with two copies of $N_1(w)$. If $u$ is in the independent set, $w$ is blocked, so $C_{\text{kill}}$ contributes $3 + (0 + 6) = \mathbf{9}$. If $u$ is omitted, choosing $w$ contributes $3 + (1 + 6) = \mathbf{10}$. Hence:

```math
\alpha\bigl(H(\phi) \cup C_{\text{kill}}(u)\bigr)
= \max\bigl(\alpha_H + 10,\ (\alpha_H + \mathbf{1}_{\phi \in \mathrm{SAT}}) + 9\bigr)
= \alpha_H + 10,
```

completely erasing $\phi$'s satisfiability bit!

Now assemble $G_{\text{left}}$ and $G_{\text{right}}$ using paired edge slots $p = 0, 1, \dots, P - 1$ (slot $p$'s even edge is $2p$ and odd edge is $2p+1$):
1. **Real cells ($p \in S_{\text{real}}$):** Build $H(\phi_0)$ on **even** edges (root $u_0$, bridge port $z_0$) and $H(\phi_1)$ on **odd** edges (root $u_1$, bridge port $z_1$). Because $\phi_0, \phi_1$ were padded to identical clause/occurrence counts, both cells allocate identical slot lists.
2. **Constant dummy cells ($p \in S_{\text{dummy}}$):** Build two copies of $H(x_1 \lor x_1 \lor x_1)$, $D_0$ on **even** edges (root $d_0$, port $z_{d_0}$) and $D_1$ on **odd** edges (root $d_1$, port $z_{d_1}$).
3. **Swapped cap attachments ($p \in S_{\text{kill}} \sqcup S_{\text{keep}}$):**
   - In **$`G_{\text{left}}`$**: attach even $C_{\text{kill}}$ to $u_1$ (odd), odd $C_{\text{kill}}$ to $d_0$ (even), odd $C_{\text{keep}}$ to $u_0$ (even), and even $C_{\text{keep}}$ to $d_1$ (odd).
   - In **$`G_{\text{right}}`$**: attach odd $C_{\text{kill}}$ to $u_0$ (even), even $C_{\text{kill}}$ to $d_1$ (odd), even $C_{\text{keep}}$ to $u_1$ (odd), and odd $C_{\text{keep}}$ to $d_0$ (even).
4. **Connected cubic cross-hub ($4$ slots $a, b, c, d$ on $4$ new vertices $m_0, m_1, n_0, n_1$):**
   Add identical edges in both $G_{\text{left}}$ and $G_{\text{right}}$:
   - $2a = (z_0, m_0)$, $2a+1 = (z_1, m_1)$;
   - $2b = (z_{d_0}, n_0)$, $2b+1 = (z_{d_1}, n_1)$;
   - $2c = (m_0, n_0)$, $2c+1 = (m_1, n_1)$;
   - $2d = (m_1, n_0)$, $2d+1 = (m_0, n_1)$.

**Verification of Lemma 1, 3-regularity, connectivity, and triangle-freeness:**
- Every vertex in $H(\phi_i), D_i$ had degree $3$ except $u_i, d_i$ ($\deg 1$, raised to $3$ by $C_{\text{keep}}/C_{\text{kill}}$) and $z_i, z_{d_i}$ ($\deg 2$, raised to $3$ by $2a, 2a+1, 2b, 2b+1$). Each of $m_0, m_1, n_0, n_1$ has degree $3$.
- On $`\{m_0, m_1, n_0, n_1\}`$, the induced subgraph is the $4$-cycle $m_0 - n_0 - m_1 - n_1 - m_0$ (triangle-free), and its edges link $H(\phi_0) - m_0 - n_0 - D_0$ with $n_0 - m_1 - H(\phi_1)$ and $m_1 - n_1 - D_1$, making the entire graph **connected**.
- Even-even, odd-odd, and $p = q$ incidences are identical in $G_{\text{left}}$ and $G_{\text{right}}$. Cross-parity incidences occur *only* at $`\{u_0, u_1, d_0, d_1\}`$ and $`\{m_0, m_1\}`$. At $`\{u_0, u_1, d_0, d_1\}`$, if $p_0, p_{\text{dum}}$ denote the root slots of $H$ and $D$, then for $p \in S_{\text{kill}}$ we have $A_{\text{left}}(2p, 2p_0+1) = 1 = A_{\text{right}}(2p+1, 2p_0)$ and $A_{\text{left}}(2p+1, 2p_{\text{dum}}) = 1 = A_{\text{right}}(2p, 2p_{\text{dum}}+1)$ (and symmetrically for $p \in S_{\text{keep}}$). At $`\{m_0, m_1\}`$, $2d+1$ meets $`\{2a, 2c\}`$ at $m_0$ while $2d$ meets $`\{2a+1, 2c+1\}`$ at $m_1$, so $A(2p, 2q+1) = A(2p+1, 2q)$ holds identically on the hub!
- Since a $4$-cycle has $\alpha \le 2$ and $`\{m_0, m_1\}`$ has size $2$ while all four bridge ports $z_0, z_1, z_{d_0}, z_{d_1}$ already achieve their cell optima when omitted, the hub adds **exactly $+2$** to $\alpha$. Thus on unpadded order $N_0$:

```math
\alpha(G_{\text{left}}) = (2\alpha_H + 2\alpha_D + 35) + \mathbf{1}_{\phi_0 \in \mathrm{SAT}}, \qquad
\alpha(G_{\text{right}}) = (2\alpha_H + 2\alpha_D + 35) + \mathbf{1}_{\phi_1 \in \mathrm{SAT}}.
```

### 2.3 Exact square-root budget alignment via punctured 3-cube splices

**Lemma 2 ($Q_3 - e$ zero-excess splice).** *In any simple triangle-free cubic graph $G$, deleting an edge $(x, y)$ and inserting the $8$-vertex punctured 3-cube $Q_3 - (000, 001)$ via edges $(x, 000)$ and $(001, y)$ yields a simple triangle-free cubic graph $G^{\oplus}$ with $|V(G^{\oplus})| = |V(G)| + 8$, $\alpha(G^{\oplus}) = \alpha(G) + 4$, and $\tau(G^{\oplus}) = \tau(G) + 4$.*

**Proof.** $Q_3$ is bipartite and $3$-regular, so $Q_3 - (000, 001)$ plus $(x, 000), (001, y)$ restores degree $3$ everywhere with no triangles (any cycle crossing $Q_3 - (000, 001)$ has length at least $4$). Partition $Q_3$ into its four even-weight vertices $E \ni 000$ and four odd-weight vertices $O \ni 001$, and note that $Q_3 - (000, 001)$ still contains the $4$-edge perfect matching $`\{(v, v \oplus 010) : v_1 = 0\}`$, bounding any independent set inside $Q_3$ by $4$.
- For $`(x, y) \in \{(0,0), (0,1)\}`$, $E$ is unblocked and has size $4$; for $(x, y) = (1, 0)$, $O$ is unblocked and has size $4$. Thus every independent set of $G$ (which never selects both endpoints of edge $(x, y)$) extends by $+4$ to $G^{\oplus}$, giving $\alpha(G^{\oplus}) \ge \alpha(G) + 4$.
- Conversely, take a maximum independent set $I^{\oplus}$ of $G^{\oplus}$. If $`|I^{\oplus} \cap \{x, y\}| \le 1`$, then $I^{\oplus} \setminus Q_3$ is independent in $G$ and $|I^{\oplus} \cap Q_3| \le 4$, so $|I^{\oplus}| \le \alpha(G) + 4$. If $x, y \in I^{\oplus}$, both $000$ and $001$ are blocked in $Q_3$; the remaining $6$ vertices of $Q_3$ are covered by the $3$ disjoint edges $(010, 110), (011, 111), (100, 101)$, so $|I^{\oplus} \cap Q_3| \le 3$. Dropping $y$ from $I^{\oplus}$ leaves an independent set in $G$ of size $|I^{\oplus} \setminus Q_3| - 1$, so $|I^{\oplus}| \le (\alpha(G) + 1) + 3 = \alpha(G) + 4$. $\square$

In our unpadded pair $(G_{\text{left}}, G_{\text{right}})$ on $N_0$ vertices, write $e_0 = \tau_{\text{SAT}} - N_0 / 2$. Because each $7$-vertex $K_{3,3}$ neutralizer contributes $+7$ vertices and $+4$ to $\tau$ ($+0.5$ excess over half-order), already on a $1$-clause input there are over $32$ neutralizers, so $e_0 \ge 16$ and $e_0^2 > N_0$ (if ever $e_0^2 \lt  N_0$, attaching matched $(N_1, N_1)$ pairs raises $e_0$ by $+1$ per $+14$ vertices until $e_0^2 \ge N_0$). Splicing $t = \lceil (e_0^2 - N_0)/16 \rceil$ matched copies of $Q_3 - (000, 001)$ simultaneously into the hub's even edge $2c = (m_0, n_0)$ and odd edge $2c+1 = (m_1, n_1)$ preserves all four conditions of Lemma 1, adds $\Delta N = 16t$ and $\Delta \tau = 8t$, keeps $\tau_{\text{SAT}} - N/2 = e_0$, and places $N = N_0 + 16t$ inside $[e_0^2,\ e_0^2 + 15] \subset [e_0^2,\ (e_0 + 1)^2)$ since $2e_0 \ge 32 > 16$. Thus $\lfloor \sqrt{N} \rfloor = e_0$ and $K(N) = N/2 + e_0 = \tau_{\text{SAT}}$!

### 2.4 Proof of Theorem 1 (Tournament SAT self-reduction, $\mathrm{P}/\mathrm{poly}$, and $\mathrm{BPP}$)

**Proof of Theorem 1.** If $\mathrm{P} = \mathrm{NP}$, compute $\tau(G)$ directly in polynomial time; output $2^{2r+2}$ when $\tau(G) \le K(N)$ and $0$ when $\tau(G) > K(N)$ (every nonempty graph has nonconstant $T_G$, requiring $\ge 1$ gate).

Conversely, suppose $s(G)$ satisfies $\tau(G) \le K(N) \iff C_{B_2}(T_G) \le s(G)$. Given any two 3-CNFs $(\phi_0, \phi_1)$, form $(G_{\text{left}}, G_{\text{right}})$ in polynomial time and compare $s(G_{\text{left}})$ against $s(G_{\text{right}})$. By Lemma 1, $C_{B_2}(T_{G_{\text{left}}}) = C_{B_2}(T_{G_{\text{right}}}) = C^*$.
- If $\phi_0 \in \mathrm{SAT}$ and $\phi_1 \notin \mathrm{SAT}$, then $\tau(G_{\text{left}}) = K(N)$ and $\tau(G_{\text{right}}) = K(N) + 1$, forcing $s(G_{\text{left}}) \ge C^* > s(G_{\text{right}})$.
- If $\phi_0 \notin \mathrm{SAT}$ and $\phi_1 \in \mathrm{SAT}$, then $s(G_{\text{left}}) \lt  C^* \le s(G_{\text{right}})$.

Thus $\mathrm{sel}(\phi_0, \phi_1) = \mathbf{1}[s(G_{\text{right}}) > s(G_{\text{left}})]$ is a polynomial-time **p-selective tournament selector** for 3-SAT: whenever at least one of $(\phi_0, \phi_1)$ is satisfiable, the selected formula is satisfiable. Given a 3-CNF $\Phi(x_1, \dots, x_n)$, maintain a partial assignment $u$; for $i = 1, \dots, n$, run $\mathrm{sel}(\Phi|_{u, x_i=0},\ \Phi|_{u, x_i=1})$ to extend $u$ by one variable in $O(1)$ calls. After $n$ steps check the complete assignment directly. If $\Phi \in \mathrm{SAT}$ a satisfying assignment is guaranteed to be found, so $\mathrm{P} = \mathrm{NP}$.

- **Non-uniform $\mathrm{FP}/\mathrm{poly}$ cutoffs:** On $n$-variable 3-CNFs of length $m$, pad all $n$ branch pairs $(\Phi|_{u, x_i=0}, \Phi|_{u, x_i=1})$ to one common graph order $N(m) = \mathrm{poly}(m)$. Hardwiring the polynomial-size circuit $s_{N(m)}$ into each of the $n$ tournament steps yields a $\mathrm{P}/\mathrm{poly}$ circuit deciding 3-SAT, whence $\mathrm{NP} \subseteq \mathrm{P}/\mathrm{poly}$ and $\mathrm{PH} = \Sigma_2^p$ by Karp–Lipton.
- **Randomized $\mathrm{BPP}$ cutoffs:** Given a randomized cutoff $s(G; \omega)$ satisfying $\Pr_\omega[\tau(G) \le K(N) \iff C_{B_2}(T_G) \le s(G; \omega)] \ge 2/3$, take the **sample median** $\hat{s}(G)$ of $O(\log n)$ independent draws of $s(G; \omega)$. Because $[C^*, \infty)$ and $(-\infty, C^* - 1]$ are half-lines, $\Pr[s(G; \omega) \ge C^*] \ge 2/3$ implies $\Pr[\hat{s}(G) \ge C^*] \ge 1 - \frac{1}{4n}$, and $\Pr[s(G; \omega) \le C^* - 1] \ge 2/3$ implies $\Pr[\hat{s}(G) \le C^* - 1] \ge 1 - \frac{1}{4n}$. By a union bound over all $2n$ calls in the $n$-step tournament, $\Phi \in \mathrm{SAT}$ is solved with probability $\ge 1/2$ and $\Phi \notin \mathrm{SAT}$ with probability $1$ (giving $\mathrm{NP} = \mathrm{RP} \subseteq \mathrm{BPP}$). $\square$

---

## 3. The Sublinear-Wrapper Cutoff Meta-Theorem (Theorem 2)

For writers $W(G)$ that *lack* cross-wire symmetry (so single-budget $\Delta = 0$ pairs may not exist), Part 9's oppositely-ordered interval pruning generalizes into a broad meta-theorem that simultaneously strengthens every quantifier of `connected-cubic.md`.

### 3.1 Statement and proof of Theorem 2

Suppose $W$ is a polynomial-time function mapping graphs (or combinatorial instances) $G$ and budgets $k$ to explicit truth tables $W(G, k)$ such that:
1. **Bounded budget-orbit count:** On $N$-vertex instances, $`\{W(G, k)\}_k`$ occupies at most $B^*(N)$ publicly identifiable equivalence classes within which $C_{B_2}(W(G, k))$ is constant (`B^* = 1` for any budget-independent writer $W(G)$).
2. **Sublinear batch-wrapper overhead:** For any $L = 2^\ell$ candidate 3-CNFs $(\phi_0, \dots, \phi_{L-1})$ of size $m$ and integer multiplier $M_g = g + 1 \ge 1$, there exist polynomial-time constructible instances $\mathcal{G}_+$ and $\mathcal{G}_-$ such that:
   - $\tau(\mathcal{G}_+) = B_+ - M_g \sum_{i=0}^{L-1} (i + 1) b_i$ and $\tau(\mathcal{G}_-) = B_- - M_g \sum_{i=0}^{L-1} (L - i) b_i$ where $b_i = \mathbf{1}_{\phi_i \in \mathrm{SAT}}$, and
   - Across all budget-class pairs $(c_+, c_-)$, $|C_{B_2}(W(\mathcal{G}_+, c_+)) - C_{B_2}(W(\mathcal{G}_-, c_-))| \le \Delta(L, m, g)$ with

```math
\bigl(B^*(|\mathcal{G}_+|)\bigr)\bigl(B^*(|\mathcal{G}_-|)\bigr)\bigl(\Delta(L, m, g) + 1\bigr) \lt  L
```

for some $L, M_g = \mathrm{poly}(m)$.

**Theorem 2.** *Under (1)–(2), suppose a cutoff $s(G, k)$ satisfies the **promise-slack-$`g`$ window condition** on $[B_\pm - M_g \binom{L+1}{2} - g - 1,\ B_\pm]$:*
- $\tau(G) \le k \implies C_{B_2}(W(G, k)) \le s(G, k)$, and
- $\tau(G) > k + g \implies C_{B_2}(W(G, k)) > s(G, k)$.

*Then:*
1. *If $s \in \mathrm{FP}$, then $\mathrm{P} = \mathrm{NP}$ (even for polynomial cover slack $g = |V|^{1-\varepsilon}$ and a budget window of width $M_g \binom{L+1}{2} + g + 2$, which at $g = 0$ and $\Delta = O(\log m)$ is $O(\log^2 |V|)$ budgets around $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$).*
2. *If $s \in \mathrm{FP}/\mathrm{poly}$, then $\mathrm{NP} \subseteq \mathrm{P}/\mathrm{poly}$ ($\implies \mathrm{PH} = \Sigma_2^p$).*
3. *If $s$ is randomized with two-sided error $\le 1/3$, taking the median of $O(\log(mL))$ samples at each queried $(G, k)$ yields $\mathrm{NP} = \mathrm{RP} \subseteq \mathrm{BPP}$.*

**Proof.** Within each budget class $c$ on $\mathcal{G}_\sigma$, restrict queries to the window $W_\sigma = [k_{\min,\sigma},\ B_\sigma]$ where $k_{\min,\sigma} = B_\sigma - M_g \binom{L+1}{2} - g - 1$. Since $\sum_i w_i^\sigma b_i \le \binom{L+1}{2}$ holds for *every* truth vector $`b \in \{0,1\}^L`$, we unconditionally have $\tau(\mathcal{G}_\sigma) \ge B_\sigma - M_g \binom{L+1}{2} > k_{\min,\sigma} + g$. Thus $k_{\min,\sigma}$ is unconditionally a valid NO budget in its class (providing an actual queried base value rather than $-1$).

For each candidate index $`i \in \{0, \dots, L-1\}`$, let $k_+(i) = B_+ - M_g(i+1)$ and $k_-(i) = B_- - M_g(L-i)$, and define the promise-slack interval within class $c$ by:

```math
I_\sigma(i) = \Bigl(\,\max_{\substack{k_{\min,\sigma} \le j \le k_\sigma(i) - g - 1 \\ \mathrm{class}(j) = c}} s(\mathcal{G}_\sigma, j),\quad \max_{\substack{k_{\min,\sigma} \le j \le k_\sigma(i) \\ \mathrm{class}(j) = c}} s(\mathcal{G}_\sigma, j)\,\Bigr].
```

- **Soundness on a unique SAT candidate $i^*$:** Then $\tau(\mathcal{G}_\sigma) = k_\sigma(i^*)$. Every $j \le k_\sigma(i^*) - g - 1$ satisfies $\tau(\mathcal{G}_\sigma) > j + g$, so $s(\mathcal{G}_\sigma, j) \lt  C^*_\sigma$; meanwhile $j = k_\sigma(i^*)$ satisfies $\tau(\mathcal{G}_\sigma) \le j$, so $s(\mathcal{G}_\sigma, k_\sigma(i^*)) \ge C^*_\sigma$. Hence $C^*_\sigma \in I_\sigma(i^*)$ and $|C^*_+ - C^*_-| \le \Delta$.
- **Strict opposite ordering within each class pair:** For $0 \le i_1 \lt  i_2 \lt  L$ in the same class pair $(c_+, c_-)$:
  - $k_+(i_2) = B_+ - M_g(i_2 + 1) \le B_+ - M_g(i_1 + 2) = k_+(i_1) - (g + 1)$, so $\mathrm{upper}(I_+(i_2)) \le \mathrm{lower}(I_+(i_1))$ (`I_+(i_2).Before I_+(i_1)`).
  - $k_-(i_1) = B_- - M_g(L - i_1) \le B_- - M_g(L - i_2 + 1) = k_-(i_2) - (g + 1)$, so $\mathrm{upper}(I_-(i_1)) \le \mathrm{lower}(I_-(i_2))$ (`I_-(i_1).Before I_-(i_2)`).

By `compatible_count_classes` in `IntervalPruning.lean`, at most $B_+^* B_-^* (\Delta + 1) \lt  L$ indices $i$ can pass `compatibleTest`, so at least one candidate in every batch of $L$ is certifiably eliminated while `sequential_deletion_invariant` preserves satisfiability. On the `connected-cubic.md` grid with cell multiplicity $M_g = g + 1$, $|V(\mathcal{G}_\pm)| = \Theta(L^2 (g+1) |V_{\text{cell}}|)$ while $\Delta = O(\log L + \log(g+1) + \log |V_{\text{cell}}|) = O(\log m)$ remains logarithmic; taking $g = m^C$ gives $g = |V(\mathcal{G}_\pm)|^{1 - O(1/C)}$, proving polynomial slack hardness. Padding $\mathcal{G}_\pm$ by $Q_3 - e$ splices centers $B_\pm$ right at $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$. The $\mathrm{FP}/\mathrm{poly}$ and median-amplified $\mathrm{BPP}$ claims follow identically to Theorem 1. $\square$

### 3.2 Eliminating the supplied edge-numbering hypothesis (lexicographic and local-neighborhood canonized inputs)

In `edge-numbered-writer.md`, `connected-cubic.md`, and Theorem 1 above, the writer accepts an explicit edge ordering from the caller (note that in a $3$-regular graph on $N$ vertices, average forward out-degree under $u \lt  v$ is $3/2 > 1$, so pure lexicographic sorting places $\ge 2$ monochromatic cell edges adjacently rather than alternating `(even, odd)` as in Lemma 1). Theorem 2 removes caller-supplied edge numbering via $O(\log |V|)$ wrapper overhead in two natural graph models:

1. **Vertex-labeled graphs with fixed lexicographic edge writer:** In `connected-cubic.md`, every active cell and every dummy ladder cell has the **exact same vertex count** $V_{\text{cell}}$ and **exact same edge count** $3K$ (with $K = 2^q$). Assign cell $c = iL + j$ ($0 \le c \lt  L^2$) the contiguous vertex block $[c V_{\text{cell}},\ (c+1) V_{\text{cell}})$, placing its outgoing bridge terminal $h_R(c)$ at the highest vertex index of cell $c$ so $(h_R(c), h_L(c+1))$ sorts last in cell $c$ (except wraparound $c = L^2 - 1$, which uses $O(\ell + q)$ constant-comparison gates). Lexicographic sorting of $(u, v)$ ($u \lt  v$) then assigns cell $c$'s $3K$ edges to the contiguous integer interval $[3Kc,\ 3K(c+1))$. Computing $(c, p) = (\lfloor e / 3K \rfloor,\ e \bmod 3K)$ from an $(\ell_2 + q + 2)$-bit integer $e$ takes **exact division and remainder by $3 \cdot 2^q$**: drop the low $q$ bits for $e \bmod 2^q$, and compute $\lfloor (e \gg q) / 3 \rfloor$ and $(e \gg q) \bmod 3$ by a $2$-state ripple divider of $O(\ell)$ binary gates. Thus the wrapper overhead stays $\Delta = O(\ell + q)$, and Theorem 2 applies with zero caller-supplied edge numbering.
2. **Unlabeled rigid cubic graphs under local-neighborhood (WL + BFS-from-beacon) canonization:** Suppose a writer discards vertex labels by canonizing connected cubic graphs via local-neighborhood invariants (such as Weisfeiler–Leman refinement followed by bounded-degree breadth-first canonization from a unique minimum-invariant root). Splicing one asymmetric rigid triangle-free cubic beacon $R_0$ into the bridge of cell $(0, 0)$ and giving internal cell gadgets locally asymmetric cycle profiles fixes $|\mathrm{Aut}(\mathcal{G}_\pm)| = 1$ with identical inter-cell BFS depth across all cells, so BFS-from-$`R_0`$ numbers cell $(i, j)$ in exact ring order $c = iL + j$ on both $\mathcal{G}_+$ and $\mathcal{G}_-$, keeping $\Delta = O(\ell + q)$. (By contrast, an *arbitrary* global canonical labeler such as general Babai–Luks coset canonization or Polynomial–Hadamard serialization whose global output permutation depends non-locally on cell contents is governed by the anti-decomposability law in `polynomial-hadamard-obstructions-and-frontier.md`.)

---

## 4. Reproducing the finite checks

From a checkout root, run:

```sh
python -B research/replays/single-budget-cubic/check_single_budget_cubic.py
```

The script verifies:
1. `G_6` and `G'_6` ($N = 6, M = 6$, $\tau = 2$ vs. $3$, rectangle covers $8$ vs. $9$, $0$ differences over all $256$ inputs under $e_0 \leftrightarrow f_0$).
2. All four boundary cases of the $Q_3 - (000, 001)$ splice lemma.
3. Paired connected simple triangle-free cubic SAT/UNSAT graphs $(G_{\text{left}}, G_{\text{right}})$ padded via $Q_3 - e$ chains to land **exactly** on $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$, checking 3-regularity, connectivity, triangle-freeness, exact $\tau$, and $0$ mismatches across the full power-of-two padded truth table.
4. End-to-end $3$-step tournament SAT self-reduction recovering the unique satisfying assignment of a $3$-variable 3-CNF from single-budget $K(N)$ cutoff comparisons alone.
