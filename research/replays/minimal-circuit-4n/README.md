# Minimum-Circuit, $\mathrm{AGL}(n, 2)$-Orbit & Product-Mask $4n$ Barrier Replay

Companion verification suite for [`research/proofs/minimal-circuit-4n-analysis.md`](../../proofs/minimal-circuit-4n-analysis.md).

## Run

~~~sh
python -B research/replays/minimal-circuit-4n/probe_4n_minimal_cycles.py
~~~

## Checks performed

1. **Local block collapse & 3-variable cone classification:** Verifies $4 \to 3$ collapse of Part 7 §7.1's unmasked 2-output block and exact 3-gate OR-cone / 4-gate 3-output minimality.
2. **Exhaustive $n = 4$ $C_{B_2}$ & $\mathrm{AGL}(4, 2)$-orbit census:** Reproduces Knuth TAOCP Vol. 4A §7.1.2 Table 1 and verifies $\max_f \min_{M \in \mathrm{AGL}(4,2)} C_{B_2}(f \circ M) = 4$ (`0x1897`: $7 \to 3$).
3. **Fixed-basis $n = 4$ dichotomy:** Audits all $1{,}344$ tight `Case 4` optimal witnesses (`768` `drop = 4`, `0` surviving `Case 2` or bottom-gate selection).
4. **Connected-Cone Leaf-Slot Bound:** Verifies $`\#\mathrm{ext}(d_1, \dots, d_k) \le k + 1 - r_H`$ across all $H$-rooted DAG topologies.
5. **Fixed-basis $n = 5, 6$ witnesses & $\mathrm{GL}(n, 2)$ collapses:** Verifies `0x43dae6fe` ($9 \to 7$), `f_B = 0x66666666800f3c3c` ($10 \to 9$), and the universal Escape-A2 $5 \to 3$ `GL(4, 2)` identity.
6. **Constructive 4-Way Pincer, Bridge Restrictions, Canalizing-$`H`$ & Degree Inheritance:** Verifies single-step bridge cascades ($\sigma = +2, +16, +26$), Canalizing-$`H`$ ($\sigma = +5$), and 2-step Degree Inheritance ($\sigma_1 = 0 \to \sigma_2 = +3$).
7. **Product-Masked Disperser Barrier & $\mathbb{F}_2$-Bilinear Collapse:** Verifies $s_0 = 4n - 1$, $\sigma_t = 0$ + exact `D_SEM` across all $k$ steps, 2-variable `(x0=0, y1=0)` collapse of the 4-product masked `AND` gadget vs. survival of quadratic product-masking, and exact bilinear factoring collapse.
8. **Complete `206 / 206` $\mathrm{AGL}(5, 2) \times \mathbb{Z}_2$ Orbit Census ($2^{32}$ 5-bit functions):** Verifies explicit $\le 9$-gate circuits across all `206` orbits (`197` at $\le 7$, `7` at $8$, `2` at $\le 9$) and confirms $\sigma \ge +4$ on all `192` orbits with $g \ge 3$ under full `Case 2 -> 1a` + 4-Way Pincer.
9. **Multi-Step Domino/Cycle Elimination & Self-Masked Balanced Spine ($`r = n/4`$):** Verifies the 2-step Reparameterization–D4 Domino Cascade ($`\Sigma_2 \ge +5`$), 2-step Pure-`AND` Cycle Collapse ($`\sigma_1 = 0,\ \sigma_2 = +6`$), and seed-free Self-Masked Balanced Spine ($`s_0 = 57 \gt 4n = 48`$ at $`n = 12`$, zero `D_SEM` duplicates, $`\sigma_1 = \sigma_2 = 0`$, and $`r = 3`$ spine-kill unmasking $`\Sigma_3 \ge +6`$).
