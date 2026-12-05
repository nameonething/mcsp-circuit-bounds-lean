# Impossibility of six-input $`R_0`$ functions, exact onset $`n^* = 7`$, and the universal $`3n - 9`$ ceiling

[Portable replay](../replays/six-input-r0/check_no_six_r0.py) · [Verification ledger](../../docs/monograph/verification.md#six-input-r0) · [Lean conditional bridge](../../McspLean/FiniteWitness.lean) · [Lean boundary up to five inputs](../../McspLean/SharpR0Boundary.lean)

In `McspLean/AffinePairTest.lean`, Demenkov and Kulikov's affine pair test $`R_t(f)`$ on $`f : \mathbb{F}_2^n \to \mathbb{F}_2`$ yields the unrestricted $`B_2`$ circuit lower bound $`C_{B_2}(f) \ge 2n + t - 2`$ whenever $`t + 2 \le n`$. Because $`R_t(f)`$ restricts along codimension-$`1`$ affine hyperplanes to $`R_{t-1}`$ (`R_t_restrict`), the maximum codimension $`t`$ attainable by any $`n`$-input Boolean function is governed by the **onset dimension**

```math
n^* := \min\bigl\{\, n \ge 0 \;\big|\; \exists\, f : \mathbb{F}_2^n \to \mathbb{F}_2,\ R_0(f) \,\bigr\}.
```

In `McspLean/FiniteR0Impossibility.lean` and `McspLean/SharpR0Boundary.lean`, Lean unconditionally excludes $`R_0`$ for $`n \le 5`$, giving $`t + 6 \le n`$ ($`2n + t - 2 \le 3n - 8`$), while `McspLean/FiniteWitness.lean` exhibits an explicit $`7`$-input function `witness7` satisfying $`R_0`$ (`witness7_R0`) and proves the conditional implication `seven_remaining_of_no_six`: if no $`6`$-input Boolean function satisfies $`R_0`$, then $`t + 7 \le n`$ for every $`R_t`$ function on $`n \ge 2`$ inputs. Whether any of the $`2^{64} = 18{,}446{,}744{,}073{,}709{,}551{,}616`$ Boolean functions on $`6`$ inputs satisfies $`R_0`$ remained one of the four repository-level open problems (`README.md`, `McspLean/FiniteWitness.lean`).

This note settles that question **unconditionally in the negative**—and proves a strictly stronger statement: **no $`6`$-input Boolean function satisfies even the parity-square half of $`R_0`$ across all $`1{,}953`$ unordered direction pairs**, without invoking the odd-weight $`3`$-flat condition at all.

---

## 1. Definitions and main theorems

For $`f : \mathbb{F}_2^n \to \mathbb{F}_2`$ and any unordered pair of distinct nonzero directions $`\{u, v\} \subset \mathbb{F}_2^n \setminus \{0\}`$ ($`u \ne v`$), write $`w := u \oplus v \ne 0`$. In `McspLean/AffinePairTest.lean`, $`R_0(f)`$ is the conjunction of two conditions:

1. **Parity-square realization (`hasParitySquare`):** For every unordered pair of distinct nonzero directions $`\{u, v\}`$, there exists a basepoint $`x \in \mathbb{F}_2^n`$ such that the $`2`$-flat $`\{x, x \oplus u, x \oplus v, x \oplus u \oplus v\}`$ realizes a diagonal parity pattern under $`f`$, i.e.,

```math
f(x) = f(x \oplus w) \;\ne\; f(x \oplus u) = f(x \oplus u \oplus w) \qquad (w = u \oplus v).
```

2. **Odd-weight $`3`$-flat condition (`allThreeFlatsOdd`):** Every $`3`$-dimensional affine flat $`A \subseteq \mathbb{F}_2^n`$ (when $`n \ge 3`$) has odd Hamming weight $`\sum_{x \in A} f(x) \equiv 1 \pmod 2`$, equivalently $`\deg_{\mathbb{F}_2}(f) \ge n - 2`$.

At $`n = 6`$, there are $`\binom{63}{2} = 1{,}953`$ unordered direction pairs $`\{u, v\}`$ ($`31`$ pairs for each of the $`63`$ nonzero chord sums $`w = u \oplus v`$). Define the **parity-square deficit** $`\mathrm{parDef}(f)`$ to be the number of unordered pairs $`\{u, v\}`$ failing (1), and $`\mathrm{oddDef}(f)`$ to be the number of $`3`$-flats failing (2) (out of $`8 \times 1{,}395 = 11{,}160`$ affine $`3`$-flats in $`\mathbb{F}_2^6`$). Thus $`R_0(f) \iff \mathrm{parDef}(f) = 0 \land \mathrm{oddDef}(f) = 0`$.

### Theorem 1 (Six-input parity-square and $`R_0`$ impossibility)

*For every Boolean function $`f : \mathbb{F}_2^6 \to \mathbb{F}_2`$,*

```math
\mathrm{parDef}(f) \ge 1, \qquad\text{and a fortiori}\qquad \neg R_0(f).
```

### Corollary 1 (Exact $`R_0`$ onset $`n^* = 7`$ and universal $`3n - 9`$ ceiling)

1. *The minimum input dimension admitting an $`R_0`$ Boolean function is **$`n^* = 7`$**: $`R_0`$ is unsatisfiable for $`0 \le n \le 6`$ and satisfiable for every $`n \ge 7`$ (by `witness7_R0` and coordinate projection).*
2. *Combined with `McspLean.FiniteWitness.seven_remaining_of_no_six`, every Boolean function $`f : \mathbb{F}_2^n \to \mathbb{F}_2`$ satisfying $`R_t(f)`$ with $`n \ge 2`$ obeys*

```math
t + 7 \le n, \qquad\text{so}\qquad 2n + t - 2 \le 3n - 9.
```

---

## 2. Analytic reduction via minimum monochromatic chord multiplicity

Both $`\mathrm{parDef}(f)`$ and $`R_0(f)`$ are invariant under bitwise negation $`f \mapsto 1 \oplus f`$ (`R_t_zero_compl`) and under the full affine general linear group $`\mathrm{AGL}(6, 2)`$ of order

```math
|\mathrm{AGL}(6, 2)| = 64 \times (64 - 1)(64 - 2)(64 - 4)(64 - 8)(64 - 16)(64 - 32) = 1{,}290{,}157{,}326{,}336.
```

Assume toward a contradiction that $`\mathrm{parDef}(f) = 0`$. Replacing $`f`$ by $`1 \oplus f`$ if necessary, we may assume $`k := \mathrm{wt}(f) = |f^{-1}(1)| \le 32`$.

For each nonzero shift $`w \in \mathbb{F}_2^6 \setminus \{0\}`$, partition $`\mathbb{F}_2^6`$ into its $`32`$ undirected $`w`$-chords $`e = \{x, x \oplus w\}`$, and classify each chord as:
- **$`11`$-chord** if $`f(x) = f(x \oplus w) = 1`$ (count $`b(w)`$),
- **$`00`$-chord** if $`f(x) = f(x \oplus w) = 0`$ (count $`a(w)`$),
- **mixed chord** if $`f(x) \ne f(x \oplus w)`$ (count $`c(w)`$).

Counting ones and chords gives $`2b(w) + c(w) = k`$ and $`a(w) + b(w) + c(w) = 32`$, hence

```math
a(w) = 32 - k + b(w), \qquad c(w) = k - 2b(w).
```

Summing $`b(w)`$ over all $`63`$ nonzero shifts counts every unordered pair of distinct ones in $`f^{-1}(1)`$:

```math
\sum_{w \in \mathbb{F}_2^6 \setminus \{0\}} b(w) = \binom{k}{2} = \frac{k(k - 1)}{2}.
```

Let $`b_0 := \min_{w \ne 0} b(w)`$, attained at some shift $`w^* \ne 0`$. By averaging,

```math
b_0 \le \left\lfloor \frac{k(k - 1)}{126} \right\rfloor \le \left\lfloor \frac{32 \times 31}{126} \right\rfloor = 7.
```

Applying a linear automorphism in $`\mathrm{GL}(6, 2)`$ sending $`w^* \mapsto e_0 = 1`$, we reduce to $`b(1) = b_0 \le b(w)`$ for all $`w \ne 0`$. Identify the quotient $`\mathbb{F}_2^6 / \{0, 1\} \cong \mathbb{F}_2^5`$ via $`2p + x_0 \mapsto p`$ ($`p \in \{0, \dots, 31\}`$, $`x_0 \in \{0, 1\}`$), and let

```math
S_B := \{\, p \in \mathbb{F}_2^5 : f(2p) = f(2p + 1) = 1 \,\}, \qquad
S_A := \{\, p \in \mathbb{F}_2^5 : f(2p) = f(2p + 1) = 0 \,\},
```

with $`S_C := \mathbb{F}_2^5 \setminus (S_A \cup S_B)`$. Then $`|S_B| = b_0`$, $`|S_A| = 32 - k + b_0`$, and $`S_A \cap S_B = \emptyset`$.

### Lemma 1 (Quotient difference-covering criterion on $`w = 1`$)

*Every unordered direction pair $`\{u, u \oplus 1\}`$ with $`u \notin \{0, 1\}`$ projects to a unique nonzero quotient shift $`\delta = \lfloor u / 2 \rfloor \in \mathbb{F}_2^5 \setminus \{0\}`$. Zero parity-square misses among the $`31`$ pairs with chord sum $`w = 1`$ holds **if and only if***

```math
S_A \oplus S_B := \{\, p \oplus q : p \in S_A,\ q \in S_B \,\} \;\supseteq\; \mathbb{F}_2^5 \setminus \{0\}.
```

**Proof.** On a pair $`\{u, u \oplus 1\}`$ projecting to $`\delta \in \mathbb{F}_2^5 \setminus \{0\}`$, the parity-square condition $`f(x) = f(x \oplus 1) \ne f(x \oplus u) = f(x \oplus u \oplus 1)`$ requires one $`1`$-chord $`p = \lfloor x / 2 \rfloor`$ to be monochromatic and the $`\delta`$-shifted $`1`$-chord $`p \oplus \delta`$ to be monochromatic of the opposite value—i.e., $`\{p, p \oplus \delta\} = \{a, b\}`$ with $`a \in S_A`$ and $`b \in S_B`$, equivalently $`\delta = a \oplus b \in S_A \oplus S_B`$. $`\square`$

### Proposition 1 (Analytic elimination of $`b_0 \le 2`$, shift-closed $`S_B`$, and $`(b_0 = 3,\ k \in \{21, 22\})`$)

*Suppose $`S_A, S_B \subseteq \mathbb{F}_2^5`$ are disjoint with $`|S_B| = b_0`$, $`|S_A| = 32 - k + b_0`$ ($`k \le 32`$), and $`S_A \oplus S_B \supseteq \mathbb{F}_2^5 \setminus \{0\}`$. Then:*

1. **No $`b_0 \le 1`$:** *If $`b_0 = 0`$, $`S_A \oplus S_B = \emptyset`$. If $`b_0 = 1`$, $`b(1) = 1`$ requires $`\binom{k}{2} \ge 1 \implies k \ge 2`$, giving $`|S_A \oplus S_B| \le 1 \cdot (32 - 2 + 1) = 31`$ only if $`k = 2`$ and $`S_A = \mathbb{F}_2^5 \setminus S_B`$; wait—even at $`k = 2`$, $`b_0 \le \lfloor 2 / 126 \rfloor = 0`$, so $`b_0 = 1`$ requires $`\binom{k}{2} \ge 63 \implies k \ge 12`$, whence $`|S_A \oplus S_B| \le 32 - 12 + 1 = 21 \lt 31`$, impossible.*
2. **No $`b_0 = 2`$ (hence $`k \ge 20`$):** *If $`S_B = \{p_1, p_2\}`$ with $`p_1 \ne p_2`$, let $`\delta = p_1 \oplus p_2 \ne 0`$. Then $`\delta \oplus S_B = \{p_2, p_1\} = S_B`$, which is disjoint from $`S_A`$, so $`\delta \notin S_A \oplus S_B`$. Consequently **$`b(w) \ge 3`$ for all $`63`$ nonzero shifts $`w`$**, forcing $`\binom{k}{2} \ge 63 \times 3 = 189 \implies k \ge 20`$.*
3. **No shift-invariant $`S_B`$:** *More generally, if $`\delta \oplus S_B = S_B`$ for any $`\delta \in \mathbb{F}_2^5 \setminus \{0\}`$ (for instance when $`S_B`$ is an affine $`2`$-flat at $`b_0 = 4`$), then $`(\delta \oplus S_B) \cap S_A = S_B \cap S_A = \emptyset`$, so $`\delta \notin S_A \oplus S_B`$.*
4. **Sharp hitting-set bound at $`b_0 = 3`$ (eliminating $`k = 21, 22`$):** *Every $`3`$-subset of $`\mathbb{F}_2^5`$ is affinely independent and hence $`\mathrm{AGL}(5, 2)`$-equivalent to $`S_B = \{0, 1, 2\}`$. Partition $`\mathbb{F}_2^5`$ into the $`8`$ cosets $`V_y = y \oplus \{0, 1, 2, 3\}`$ of the $`2`$-subspace $`V_0 = \{0, 1, 2, 3\}`$.*
   - *For $`\delta = 3 \in V_0`$, $`(\delta \oplus S_B) \setminus S_B = \{3, 2, 1\} \setminus \{0, 1, 2\} = \{3\}`$, forcing $`3 \in S_A`$ ($`+1`$ element in $`V_0`$, which simultaneously covers $`\delta \in \{1, 2, 3\}`$).*
   - *For each of the $`7`$ nonzero cosets $`V_y`$ ($`y \notin V_0`$), the four shifts $`\delta \in V_y`$ impose the four $`3`$-element hitting constraints $`\delta \oplus \{0, 1, 2\} = V_y \setminus \{\delta \oplus 3\} \subseteq V_y`$. A single element of $`S_A \cap V_y`$ misses the constraint $`V_y \setminus \{a\}`$, so $`|S_A \cap V_y| \ge 2`$ on every nonzero coset ($`+14`$ elements).*
   *Thus $`|S_A| \ge 1 + 14 = 15`$, forcing $`32 - k + 3 \ge 15 \implies k \le 20`$. Since $`k \ge 20`$, only $`k = 20`$ ($`|S_A| = 15`$) survives at $`b_0 = 3`$!* $`\square`$

---

## 3. Quotient orbit partition and pair-preserving shear group

To close the remaining finite window $`b_0 \in \{3, 4, 5, 6, 7\}`$ and $`k \in \{20, 23, 24, \dots, 32\}`$ with $`b_0 \le \lfloor k(k-1)/126 \rfloor`$ and $`b_0(32 - k + b_0) \ge 31`$, we exploit the stabilizer of the $`1`$-chord decomposition inside $`\mathrm{AGL}(6, 2)`$.

Every affine transformation $`\Phi \in \mathrm{AGL}(6, 2)`$ preserving the direction $`e_0 = 1`$ has the block-triangular form

```math
\Phi(2p + x_0) = 2\phi(p) + \bigl(x_0 \oplus \gamma_0 \oplus \langle \gamma, p \rangle\bigr),
\qquad \phi \in \mathrm{AGL}(5, 2),\quad (\gamma_0, \gamma) \in \mathbb{F}_2 \times \mathbb{F}_2^5,
```

fitting into an exact split extension $`1 \to \mathcal{S}_6 \to \mathrm{Stab}_{\mathrm{AGL}(6, 2)}(\{0, 1\}) \to \mathrm{AGL}(5, 2) \to 1`$:

1. **Quotient action $`\mathrm{AGL}(5, 2)`$ (order $`319{,}979{,}520`$):** Every $`3`$-subset of $`\mathbb{F}_2^5`$ is affinely independent, so every $`b`$-subset ($`b \ge 3`$) has a nonempty intersection of its $`\mathrm{AGL}(5, 2)`$-orbit with the $`\binom{29}{b - 3}`$ subsets containing $`\{0, 1, 2\}`$. Partitioning those $`\binom{29}{b - 3}`$ subsets under $`\mathrm{Stab}_{\mathrm{AGL}(5, 2)}(0, 1, 2)`$ (order $`10{,}752`$) and ordered-triple relabelings, and checking the Orbit–Stabilizer sum $`\sum_r |\mathrm{AGL}(5, 2)| / |\mathrm{Stab}(r)| = \binom{32}{b}`$, gives the complete orbit table:

| $`b_0 = |S_B|`$ | $`\binom{32}{b_0}`$ | Total $`\mathrm{AGL}(5, 2)`$ orbits | Shift-free orbits | Canonical $`(S_B, S_A)`$ orbits | Shear-reduced lifts |
|---:|---:|---:|---:|---:|---:|
| $`3`$ | $`4{,}960`$ | $`1`$ | $`1`$ | $`34`$ | $`9{,}216`$ |
| $`4`$ | $`35{,}960`$ | $`2`$ | $`1`$ | $`230`$ | $`200{,}704`$ |
| $`5`$ | $`201{,}376`$ | $`3`$ | $`2`$ | $`512`$ | $`724{,}992`$ |
| $`6`$ | $`906{,}192`$ | $`5`$ | $`3`$ | $`1{,}516`$ | $`1{,}974{,}272`$ |
| $`7`$ | $`3{,}365{,}856`$ | $`7`$ | $`5`$ | $`719`$ | $`1{,}681{,}408`$ |
| **Total** | — | **$`18`$** | **$`12`$** | **$`3{,}011`$** | **$`4{,}590{,}592`$** |

2. **Kernel shear action $`\mathcal{S}_6 \cong \mathbb{F}_2^6`$ (order $`64`$):** Fixing $`(S_B, S_A)`$, a lift $`f : \mathbb{F}_2^6 \to \mathbb{F}_2`$ is determined by choosing a polarity bit $`\sigma(p) := f(2p) \in \mathbb{F}_2`$ (with $`f(2p + 1) = 1 \oplus \sigma(p)`$) on each mixed pair $`p \in S_C`$. The kernel shear $`\psi_{\gamma_0, \gamma}(2p + x_0) = 2p + (x_0 \oplus \gamma_0 \oplus \langle \gamma, p \rangle)`$ fixes $`S_B`$ and $`S_A`$ pointwise and flips $`\sigma(p) \mapsto \sigma(p) \oplus \gamma_0 \oplus \langle \gamma, p \rangle`$ across $`p \in S_C`$. Performing MSB-indexed Gaussian elimination over $`\mathbb{F}_2`$ on the $`6`$-bit augmented vectors $`\{(1, p) : p \in S_C\}`$ selects $`r_C = \mathrm{rank}_{\mathbb{F}_2}\{(1, p) : p \in S_C\} \le 6`$ pivot points of $`S_C`$ whose polarities can be fixed to $`0`$ without loss of generality, leaving exactly $`2^{|S_C| - r_C}`$ canonical lifts per $`(S_B, S_A)`$ orbit ($`4{,}590{,}592`$ lifts in total across all $`3{,}011`$ orbits).

---

## 4. Bit-sliced exhaustive verification and near-witness optimality

In [`check_no_six_r0.py`](../replays/six-input-r0/check_no_six_r0.py), for each of the $`3{,}011`$ canonical $`(S_B, S_A)`$ pairs we pack all $`M = 2^{|S_C| - r_C} \le 8{,}192`$ shear-reduced lifts into $`64`$ Python big-integers of bit-width $`M`$ and apply a $`6`$-bit carry-save parallel counter across every remaining direction $`w \in \{2, \dots, 63\}`$ to enforce the necessary condition $`b(w) \ge \max\{b_0,\ \lceil 31 / (32 - k + b_0) \rceil\}`$:

- Across all $`4{,}590{,}592`$ canonical lifts, exactly **$`4{,}567`$** truth tables survive $`b(w) \ge b_0`$ on all $`63`$ nonzero directions.
- Direct evaluation of $`(\mathrm{parDef}(f), \mathrm{oddDef}(f))`$ on every one of those $`4{,}567`$ survivors confirms **$`\mathrm{parDef}(f) \ge 12`$** on all of them—so **$`0`$** six-input Boolean functions achieve $`\mathrm{parDef}(f) = 0`$, proving Theorem 1 and Corollary 1.
- Moreover, the minimum among all $`4{,}567`$ uniform-chord-floor survivors is $`(\mathrm{parDef}, \mathrm{oddDef}) = (12, 0)`$ at weight $`k = 27`$ (attained e.g. at `0x155815941954433f`), which lies in the same $`\mathrm{AGL}(6, 2) \times \mathbb{Z}_2`$ equivalence class as `nearWitness6 = 0xa714e2e24dd48822` ($`\mathrm{wt} = 37 = 64 - 27`$, $`\mathrm{parDef} = 12`$, $`\mathrm{oddDef} = 0`$) recorded in `McspLean/FiniteWitness.lean`.

---

## 5. Reproducing the verification

~~~sh
python -B research/replays/six-input-r0/check_no_six_r0.py
~~~
