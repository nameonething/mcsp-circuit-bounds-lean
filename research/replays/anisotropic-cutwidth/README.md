# Anisotropic cubic-kernel cutwidth replay ($`s_n \gt 4.6177n`$)

[Written proof](../../proofs/anisotropic-cutwidth-46177.md) · [Verification ledger](../../../docs/monograph/verification.md#anisotropic-cutwidth) · [Research index](../../README.md)

Zero-dependency Python 3.10+ rational interval and covering-fiber verification suite for [`anisotropic-cutwidth-46177.md`](../../proofs/anisotropic-cutwidth-46177.md).

## Checks performed

1. **Local matched-pair split cost and submodularity:** Exhaustively checks all $`16`$ truth-table rows of $`F(a, b, c, d) = \min_{m \in \{0, 1\}}(D(a, b, m) + D(c, d, m))`$, its degree-$`4`$ Fourier expansion $`8F = 9 - 3(wx + yz) - (wy + wz + xy + xz) + wxyz`$, and all $`256`$ lattice submodularity and monotone-tie-breaking inequalities.
2. **Covering-fiber Cauchy–Schwarz inequalities:** Verifies $`108`$ exact rational fiber inequalities across two finite cubic graphs (including the Petersen graph) at the anisotropic tree-edge weights $`(p, q) = (41/59,\ 30/41)`$ obeying $`p^2(1 + 2q^2) = 1`$.
3. **Outward-rounded rational integral certificate:** Verifies exact limiting tree correlations $`(\mu, \nu) = (3319/3481,\ 3000/3481)`$ and encloses Plackett's Gaussian quadrant integral across $`16{,}384`$ monotone subintervals using integer square-root bounds and Machin's rational $`\pi`$ enclosure:
   - $`M \in [0.2764100204,\ 0.2764118240]`$,
   - $`1 + 1/M \in [4.6177902436,\ 4.6178138491] \gt 46177/10000 = 4.6177`$.
4. **Isotropic comparison and critical-curve peak audit:** Compares $`(41/59,\ 30/41)`$ ($`\approx 4.617802`$) against McGuire–Schlesinger–Williams's isotropic choice $`p = q = 1/\sqrt{2}`$ ($`\approx 4.615543`$) along the critical locus $`p^2(1 + 2q^2) = 1`$, confirming $`(41/59,\ 30/41)`$ comes within $`6 \times 10^{-6}`$ of the continuous curve maximum ($`\approx 4.617808`$).

## Running

~~~sh
python -B research/replays/anisotropic-cutwidth/check_cutwidth_bound.py
~~~
