# Single-Budget Cubic Cutoff & Sublinear-Wrapper Replay

Companion verification suite for [`research/proofs/single-budget-cubic-cutoff.md`](../../proofs/single-budget-cubic-cutoff.md).

## Run

~~~sh
python -B research/replays/single-budget-cubic/check_single_budget_cubic.py
~~~

## Checks performed

1. **6-vertex connected bipartite subcubic witness (`G_6`, `G'_6`):** Verifies $\tau(G_6) = 2 \ne 3 = \tau(G'_6)$ (`rect` $8$ vs. $9$) and $T_{G'_6} = T_{G_6} \circ \sigma$ across all $256$ inputs under cross-wire swap $e_0 \leftrightarrow f_0$.
2. **Punctured 3-cube splice (`Q_3 - e`):** Verifies $\Delta N = +8$, $\Delta \alpha = +4$, $\Delta \tau = +4$ across all four boundary assignments.
3. **Single-budget $K(N) = N/2 + \lfloor \sqrt{N} \rfloor$ paired connected cubic SAT selector:** Verifies 3-regularity, connectivity, triangle-freeness, exact cover thresholds, and `0` truth-table mismatches across all $4 \cdot P_2^2$ entries (`274.8B` entries via exact bit-sliced masks).
4. **End-to-end tournament SAT self-reduction:** Recovers the unique satisfying assignment of a 3-CNF using single-budget $K(N)$ cutoff comparisons alone.
