# Randomness and Circuits Companion Monograph Replay (`Ch. 1–18`)

Zero-dependency Python 3.10+ verification suite backing the concrete finite checks, exact rational identities, outward-rounded interval enclosures, and counterexamples across all eighteen chapters of [`docs/randomness-and-circuits/README.md`](../../../docs/randomness-and-circuits/README.md) and [`research/proofs/unified-mcsp-bpp-monograph-and-roadmap.md`](../../proofs/unified-mcsp-bpp-monograph-and-roadmap.md).

## Run

```bash
python -B research/replays/randomness-and-circuits/check_randomness_monograph.py
```

## What It Verifies

1. **Part II §G & Chapters 1–2 (`check_step1_synchronization_and_combinatorial_tables`):**
   - Exhaustive check across all $`24 \times 24 \times 128 = 73{,}728`$ circular codeword-pair bit windows of the $`24`$-symbol $`128`$-bit hexadecimal table: unique marker match at offset $`96`$ ($`576`$ matches, $`0`$ false positives across all $`73{,}152`$ unaligned windows);
   - $`C_6`$ vs. $`2 K_3`$ vertex-cover separation ($`3`$ vs. $`4`$), $`32`$-edge matching rectangle-cover vs. circuit-size separation ($`64`$ rectangles vs. $`11`$ gates), and exact $`3^8 = 6{,}561`$ three-address multiplexer specialization counts.
2. **Chapters 3–6 (`check_step2_quotient_rank_and_gate_error_filters`):**
   - Quotient-rank $`K = \mathrm{rank}[A\;B] - \mathrm{rank}\,A = 0`$ vs. $`\mathrm{rank}\,B = t - 1`$ on the masked chain $`z_i = (r_i \oplus z_{i-1}) s_i`$, bilinear character magnitudes, and exact $`2^{1-g}`$ signed-bias retention under the density-$`1/2`$ gate-error inner-product filter $`z = a \cdot u \pmod 2`$.
3. **Chapters 7–9 (`check_step3_ising_contraction_and_gate_strength`):**
   - Exhaustive bipartite parity-balance verification ($`[1/3, 2/3]`$) on $`K_{2,2}`$, degree-$`6`$ log-odds contraction ($`5(3 - 2\sqrt{2}) \lt 7/8 \lt 1`$) vs. degree-$`7`$ tree bistability, strength-$`1`$ five-rule decomposition, $`160`$-step outward-rounded interval iteration ($`f^{160}(0.36) \lt 0.291502`$, $`f^{160}(0.62) \gt 0.876811`$) + two-level variance contraction $`166005140/191850201 \lt 9/10`$, and virtual-point $`(5, 9/4, 18/25)`$ exact `#P` NAND interpolation.
4. **Chapters 10–11 (`check_step4_global_correlations_and_iterated_majority`):**
   - Exact $`7`$-gate strength-$`3`$ shared-wire separator with identical cut marginals and output probabilities $`1943015243537096/2877874456177233`$ vs. $`749636847236096/2877874456177233`$, two-chain covariance tightness $`1481/2052 - (343/2052)(7/9)^{2r}`$, and $`9`$-gate iterated ternary majority $`P(P(1/3)) = 13117/19683`$ vs. order-$`3`$ truncation $`95/144`$ (with squared tail bound $`8331094/387420489`$).
5. **Chapter 12 (`check_step5_planar_counting_and_filter_optimality`):**
   - Planar $`4`$-NAND XOR spin transfer $`\rho(t) = (t + t^3)/2`$, exact $`256`$-pair slope histogram $`(2, 12, 228, 12, 2)`$, $`52/256`$ surviving Walsh pair-mask spectrum ($`\le 13/64`$ single-query profile), optimal $`\frac{3}{2\cdot 64^k}`$ three-coset common filter achieving means $`\pm 1/3`$, and tight $`1/3`$ single-face boundary gate ($`6`$ maximum extensions per input row).
6. **Chapters 13–14 (`check_step6_weak_formulas_and_k33_matching_hardness`):**
   - Backward three-way weak-gate decomposition, $`H = 0`$ universal private-selector list evasion ($`721/4096 \lt 1/4`$), and exact `#W[1]` recovery of $`m_3(K_{3,3}) = 6`$ perfect matchings from both one $`H = k - 1`$ acceptance probability and one $`H = 0`$ marked Walsh coefficient modulo $`B = 8192`$.
7. **Chapters 15–18 (`check_step7_activity_entropy_and_two_gate_routing`):**
   - $`8`$-site circle `11110000` counterexample ($`9/16`$ true conditional expected density vs. $`5/8`$ density-only formula), $`M_* = 3/2`$ rational Hölder barrier $`R(7/5) = 5/7 \gt 2/3`$, reverse-entropy quadratic minorant & fair-default chain-rule excess identity, and exact two-gate routing optimum ($`Z = 17/20, \beta^* = 12/17, a_* = 5/17`$, acceptance $`29/40`$ and $`1021/1280`$).
