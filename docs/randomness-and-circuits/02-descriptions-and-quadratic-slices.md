# Part IV (Chapters 1–6): Descriptions, Quadratic Slices, SoS, and Error Filters

Previous: [`01-foundations-and-toolkit.md`](01-foundations-and-toolkit.md) · Index: [`README.md`](README.md) · Next: [`03-horn-marginals-and-gate-strength.md`](03-horn-marginals-and-gate-strength.md)

---

<a id="anchored-cutoffs"></a>

## Chapter 1. Anchored Grammar Cutoffs

Consider the graph-to-word straight-line grammar (`SLP`) writer with $`K = 3073`$ copies and common grammar cutoff $`G^*(N, \gamma) = 299KN + 3KN + 5 + K\gamma + 3072`$ on $`2`$-regular graphs of order $`N = 6t`$, mapped to an indexed-bit and substring-equality truth table $`T(w)`$.
- **NO Vertex-Cover Instance ($`2t`$ disjoint triangles, $`\tau = 4t = 2N/3`$):** Fails the grammar budget $`\gamma = N/2`$, yet under consecutive block labeling its word is periodic modulo tiny arithmetic offsets, so $`T(w)`$ admits an explicit circuit of size $`O(\log |w|) = O(\log N)`$.
- **YES Vertex-Cover Instance (single $`N`$-cycle $`C_N`$, $`\tau = 3t = N/2`$):** Meets the grammar budget $`\gamma = N/2`$ under *every* vertex labeling, yet the $`(N - 1)!/2`$ distinct undirected cycle labelings embed exponentially many distinct adjacency permutations. By counting circuits against cycle labelings, some valid cycle labeling forces $`C_{B_2}(T(w)) \ge \lfloor N/4 \rfloor`$.
- **Consequence (Cutoff Reversal):** Any single MCSP gate threshold depending only on word length $`|w|`$ and grammar budget $`G^*`$ fails on this writer because YES instances of the grammar problem can require strictly *more* gates than NO instances. (See also [`single-budget-cubic-cutoff.md`](../../research/proofs/single-budget-cubic-cutoff.md) and [`polynomial-hadamard-obstructions-and-frontier.md`](../../research/proofs/polynomial-hadamard-obstructions-and-frontier.md).)

---

<a id="cycle-words"></a>

## Chapter 2. Hard Functions in Anchored Cycle Words

1. **Embedding Arbitrary Truth Tables into Single Cycles:** Given any $`m`$-bit truth table $`f \colon \{0,1\}^m \to \{0,1\}`$ ($`M = 2^m`$), assign each address $`j \in [M]`$ a $`6`$-vertex block along a single global $`6M`$-cycle, visiting labels $`(1,2,3,4,5,6)`$ when $`f(j) = 0`$ and $`(1,3,2,4,5,6)`$ when $`f(j) = 1`$. Every resulting graph is a single Hamiltonian cycle with minimum vertex cover $`3M`$.
2. **Constant-Query Reverse Reduction (`1` Bit Query / `6` Substring Queries):** Because the $`24`$-symbol $`128`$-bit block code synchronizes uniquely at $`64`$-bit boundary markers (offset $`96`$), any single-bit query to $`w(f)`$ requires at most **$`1`$** call to $`f`$ plus $`\mathrm{poly}(m)`$ address arithmetic, and any arbitrary-length substring-equality query $`w[i..i+\ell) \stackrel{?}{=} w[i'..i'+\ell)`$ reduces to at most **$`6`$** nonadaptive queries to $`f`$!
3. **Algebraic Degree Barrier for Short Description Decoders (Theorem 3):** Any family of $`D \le 2^{O(m)}`$ description maps $`\{0,1\}^\ell \to \{0,1\}^{2^m}`$ ($`\ell \le C s m`$, $`s = \lfloor 2^{\varepsilon m}\rfloor`$) covering all circuits of size $`\le s`$ must have coordinate polynomials over $`\mathbb{F}_2`$ of degree $`t = \Omega(m)`$, since covering all weight-$`\le k`$ sparse tables forces $`\binom{2^m}{\le k} \le D \binom{\ell}{\le kt}`$.

---

<a id="circuit-equations"></a>

## Chapter 3. Hardness Assumptions and Exact Circuit Simulation

1. **Sufficient Uniform Hardness Hypotheses for $`\mathrm{P} = \mathrm{BPP}`$:** Impagliazzo–Wigderson ($`\mathrm{E}`$ requires $`2^{\varepsilon m}`$-size circuits) follows independently from certified hard bit tables (`H1`), hard bit-graph descriptions against $`\mathrm{NTIME}(2^{Dm})`$ (`H2`), or uniform one-bit stretch generators secure against nondeterministic $`2^{\alpha d}`$-size circuits (`H3`).
2. **Product-Parity Rank $`k`$ Simulator:** Expanding every $`B_2`$ gate over $`\mathbb{F}_2`$ as $`a + bu + cv + duv`$, let $`z_1, \dots, z_t`$ be the non-affine products and let $`k`$ be the $`\mathbb{F}_2`$-rank of the matrix $`M`$ of parity combinations of earlier products read by later product operands. Character orthogonality over $`u = Mz \in \mathbb{F}_2^k`$ yields
```math
\mathbb{E}_r\bigl[(-1)^{C(r)}\bigr] \;=\; \sum_{\lambda \in \mathbb{F}_2^k} \mathbb{E}_{r, u}\bigl[(-1)^{H(r,u) + \lambda \cdot (u + MP(r,u))}\bigr],
```
evaluating exact acceptance in $`2^k \mathrm{poly}(|C| + m)`$ deterministic time (`P` for $`k = O(\log n)`$), with explicit small-bias sum PRG seed length $`O(\log m + k + \log(1/\varepsilon))`$.
3. **Two Sharp Counterexamples:**
   - *Tape-wise agreement:* For $`T = \bigoplus_{j=1}^t x_j y_j z_j`$, $`\max_{\deg q \le 2} |\mathbb{E}(-1)^{T+q}| = (3/4)^t`$, so matching $`b \oplus s(v \oplus T)`$ on $`1 - \alpha`$ of individual tapes forces $`k \ge t\log_2(4/3) + \log_2(1 - 4\alpha)`$ even though $`b \oplus sv`$ has the exact same acceptance probability at $`k = 0`$.
   - *Universal short-seed LFSR detector:* Any sum of two finite-field small-bias sequences of degree $`h = O(\log m)`$ satisfies a binary linear recurrence of order $`2h \le \lfloor m/4 \rfloor`$, which Gaussian elimination detects in polynomial time while uniform tapes pass with probability $`\le 1/4`$.

---

<a id="quadratic-slices"></a>

## Chapter 4. Quadratic Slices and Random Tapes

Write the $`2t`$ product operands in gate order as $`w = c + Ar + Bz`$ over $`\mathbb{F}_2`$, where $`z_i = w_{2i-1} w_{2i}`$.
- **Quotient-Rank Theorem:** Define
```math
K \;=\; \mathrm{rank}[A\;B] - \mathrm{rank}\,A.
```
Exact acceptance counting reduces to **$`2^K`$ quadratic Gauss sums** in deterministic time $`2^K \mathrm{poly}(|C| + m)`$. On the masked chain $`z_i = (r_i \oplus z_{i-1}) s_i`$, $`\mathrm{rank}\,B = t - 1`$ grows linearly while $`K = 0`$ ($`1`$ Gauss sum vs. $`2^{t-1}`$).
- **Exact Probability Lower Bounds on $`K`$:** Any circuit with $`\Pr[\text{out} = b] \gt 0`$ satisfies $`\Pr[\text{out} = b] \ge 2^{-(K+2)}`$ (so $`m`$-way `AND` forces $`K \ge m - 2`$ regardless of auxiliary coins), and interior biases with $`h - 1`$ binary 1-runs force $`2^K \ge h - 1`$.
- **Stars, Triangles, and the Four-Vertex Path Cubic Reduction:** When quadratic trace components avoid $`P_4`$ (only stars and triangles) and have full support, slice signs have degree $`\le 2`$ and $`\le r`$ magnitudes are summed exactly in $`(1+h)^{O(r)}\mathrm{poly}`$ time. Adding a single four-vertex path $`P_4`$ yields
```math
\mathbb{E}_{x,y,u,v}\bigl[(-1)^{xy + b\,yu + uv + ax + cv}\bigr] \;=\; \frac{1}{4}(-1)^{abc},
```
encoding any cubic $`\mathbb{F}_2`$ trace polynomial (and hence every `BPP` computation at margin $`2^{-g}/3`$).

---

<a id="gap-certificates"></a>

## Chapter 5. Sum-of-Squares Certificates and Modular Word Tests

Attaching an unsatisfiable $`\mathbb{Z}/4\mathbb{Z}`$ Tseitin flow check (total vertex charge $`2 \pmod 4`$) on a connected degree-$`\Delta`$ graph of expansion $`h`$ and $`N`$ vertices leaves every true tape output unchanged, yet whenever $`6(d + 1)\Delta \lt hN`$, the degree-$`2d`$ real Sum-of-Squares (`SoS`) relaxation admits the **entire interval $`[0, 1]`$** for acceptance! Conversely, when the modular word structure is exposed explicitly, $`\mathbb{Z}/2\mathbb{Z}`$-layered Gaussian elimination decides feasibility and counts solutions directly in polynomial time.

---

<a id="gate-errors"></a>

## Chapter 6. Conditioning on Gate Errors

In the $`g`$-bit gate-error trace model $`e = (u, z) \in \{0,1\}^{g-1} \times \{0,1\}`$ where $`z`$ flips the output gate, throwing an independent fair vector $`a \in \{0,1\}^{g-1}`$ and conditioning on the density-$`1/2`$ parity check $`z = a \cdot u \pmod 2`$ cancels every $`u \ne 0`$ error pattern and retains exact conditional signed bias
```math
\mathbb{E}[s_{\text{out}} \mid z = a \cdot u] \;=\; 2^{1-g}\,\mu_{\text{clean}}.
```
While the clean sign survives on half the space, its magnitude shrinks as $`2^{1-g}`$; maintaining a constant promised bias on inverse-polynomial density requires polynomial filter tests of algebraic degree $`\Omega(\log g)`$.

Next: [Part IV (Chapters 7–11) — Horn Marginals, Gate Strength, Privacy, and Weak Bias](03-horn-marginals-and-gate-strength.md)
