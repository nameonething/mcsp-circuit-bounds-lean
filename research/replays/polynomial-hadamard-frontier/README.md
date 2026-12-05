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
