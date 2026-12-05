# Six-input $`R_0`$ impossibility replay

[Written proof](../../proofs/six-input-r0-impossibility.md) · [Verification ledger](../../../docs/monograph/verification.md#six-input-r0) · [Research index](../../README.md)

This zero-dependency Python 3.10+ suite verifies that **no six-input Boolean function $`f : \mathbb{F}_2^6 \to \mathbb{F}_2`$ satisfies the affine pair test $`R_0`$**—and more strongly, that every $`f : \mathbb{F}_2^6 \to \mathbb{F}_2`$ fails the parity-square condition alone on at least one of the $`\binom{63}{2} / 3 \cdot 3 = 1{,}953`$ unordered direction pairs ($`\mathrm{parDef}(f) \ge 1`$).

## What `check_no_six_r0.py` verifies

1. **Analytic elimination of $`b_0 \le 2`$ and $`(b_0 = 3,\ k \in \{21, 22\})`$.** Confirms $`b_0(32 - k + b_0) \lt 31`$ whenever $`b_0 = \lfloor k(k-1)/126 \rfloor \le 1`$, confirms $`S_B = \{0, 1\}`$ cannot cover shift $`\delta = 1`$ with $`S_A \cap S_B = \emptyset`$ (forcing $`b(w) \ge 3`$ on all $63$ nonzero shifts and hence $`k \ge 20`$), and confirms $`S_B = \{0, 1, 2\}`$ admits zero hitting sets of size $`14`$ in $`\mathbb{F}_2^5 \setminus S_B`$ (forcing $`|S_A| \ge 15`$ and eliminating $`k = 21, 22`$).
2. **Exact $`\mathrm{AGL}(5, 2)`$ orbit-stabilizer partition on $`\mathbb{F}_2^5`$ for $`b \in \{3, 4, 5, 6, 7\}`$.** Restricts to $`\{0, 1, 2\}`$-containing masks, closes under $`\mathrm{Stab}_{\mathrm{AGL}(5, 2)}(0, 1, 2)`$ and triple relabelings, computes exact stabilizers $`\mathrm{Stab}_{\mathrm{AGL}(5, 2)}(S_B)`$, and verifies $`\sum_r |\mathrm{AGL}(5, 2)| / |\mathrm{Stab}(r)| = \binom{32}{b}`$ (`4,960`, `35,960`, `201,376`, `906,192`, `3,365,856`), isolating the $12$ shift-free orbits (`1, 1, 2, 3, 5`).
3. **Canonical hitting-set enumeration (`3,011` orbits) and pair-preserving shear quotient (`4,590,592` lifts).** Enumerates all $`\mathrm{Stab}_{\mathrm{AGL}(5, 2)}(S_B)`$-canonical hitting sets $`S_A \subseteq \mathbb{F}_2^5 \setminus S_B`$ satisfying $`S_A \oplus S_B \supseteq \mathbb{F}_2^5 \setminus \{0\}`$, reduces the $`|S_C|`$ mixed-pair sign bits modulo the $64$-element pair-preserving shear group $`\psi_\gamma(2p + x_0) = 2p + (x_0 \oplus \gamma_0 \oplus \langle \gamma_{1..5}, p \rangle)`$, evaluates all $4{,}590{,}592$ reduced truth tables bit-parallel across all $62$ remaining directions, and checks exact $`(\mathrm{parDef}, \mathrm{oddDef})`$ on all $4{,}567$ survivors—confirming **$`0`$** six-input functions achieve $`\mathrm{parDef} = 0`$ and recovering the minimum $`(\mathrm{parDef}, \mathrm{oddDef}) = (12, 0)`$ matching `McspLean.FiniteWitness.nearWitness6`.

## Running

~~~sh
python -B research/replays/six-input-r0/check_no_six_r0.py
~~~
