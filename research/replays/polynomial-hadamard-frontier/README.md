# Polynomial–Hadamard Obstructions & Frontier Replay

Companion verification suite for [`research/proofs/polynomial-hadamard-obstructions-and-frontier.md`](../../proofs/polynomial-hadamard-obstructions-and-frontier.md).

## Run

~~~sh
python -B research/replays/polynomial-hadamard-frontier/check_ph_obstructions.py
~~~

## Checks performed

1. **Band-2 self-closure & row-512 sorting collapse:** Verifies $`100\%`$ linear self-closure of exponents `1536..1799` at $N = 600$ and the exact bit characterization ($c_{\mathrm{msb}(a \oplus b)} = 0$, $c_{\mathrm{msb}(b)} = 1$) of cubic sorting survival ($`2{,}790 / 39{,}711 \approx 7.03\%`$ on `1..63`).
2. **Within-band permutation entropy deficit:** Verifies $7{,}625.00$ bits vs. $13{,}500\text{--}18{,}000$ bit constraints at $N = 600$, and the two-term Stirling expansion $\log_2 |\mathcal{P}_N| = \frac{9}{8} N \log_2 N - 1.9249 N + O(\log N)$ ($0.75\times$ pair entropy vs. polynomial bit budget).
3. **Aligned switch degree-$`(D - 2)`$ barrier:** Verifies $\binom{12m+6}{2} \equiv 1 \pmod{2}$, confirming failure of $(X^2 + X)$-invariance at degree $D - 2$ under every nonzero translation.
4. **MSB bit-slice Lucas & modulo-4 top-row invariant ($`N = 2^k`$) and exhaustive $`N = 16`$ $`c = 1`$ exclusion:** Verifies the exact $`\lceil \frac{k+2}{2} \rceil \lfloor \frac{k+2}{2} \rfloor - 1`$ power-of-two survivor law for $`k = 4\dots 8`$ and exhaustively proves $`0`$ admissible pairs obey $`P_{H'}(X) = P_H(X + 1)`$ across all $`16!`$ labelings at $`N = 16`$ ($`18{,}980`$ search nodes).
5. **Tight-adversary single-budget drift barrier:** Verifies that $`s^*(H) = C_{B_2}(T_H) - \mathbf{1}_{[\tau(H) \gt K(|V(H)|)]}`$ is a valid cutoff on every graph yet returns an identically constant vector across any calibration ladder under $`+1`$ gate of upward circuit-size drift.
