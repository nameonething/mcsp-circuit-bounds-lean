"""Finite audit of recovery from adaptive first-discovery times."""

from collections import Counter
from itertools import product


def simulate(strategy, query):
    """Consecutive input computations share a clock but restart local state."""
    observations = []
    tick = 0
    for x in range(4):
        state = (x + strategy) % 8
        previous = (0, 0, 0)
        for step in range(14):
            if step and step % 4 == 1:
                key = previous
            else:
                row = (x + step // 2 + state // 3) % 4
                bit = (strategy + state + step) % 2
                secret = (2 * step + state + 3 * x + strategy) % 8
                key = row, bit, secret
            answer = query(tick, key)
            observations.append((tick, key, answer))
            previous = key
            state = (state + 3 * answer + step + x) % 8
            tick += 1
    return observations


def audit():
    cases = positive_repeats = maximum_discoveries = 0
    for strategy in range(8):
        by_prefix = [Counter() for _ in range(5)]
        for secrets in product(range(8), repeat=4):
            # The truth value in a row can depend on all previous secrets.
            entries = {
                (row, (sum(secrets[:row]) + row) % 2, secret)
                for row, secret in enumerate(secrets)
            }
            actual = simulate(strategy, lambda t, key: key in entries)
            found = set()
            times = []
            for tick, key, answer in actual:
                if answer:
                    if key in found:
                        positive_repeats += 1
                    else:
                        times.append(tick)
                        found.add(key)
            max_s = len(times)
            maximum_discoveries = max(maximum_discoveries, max_s)
            for s in range(1, max_s + 1):
                by_prefix[s][tuple(times[:s])] += 1
            supplied = set(times)
            recovered = set()

            def replay(tick, key):
                if tick in supplied:
                    recovered.add(key)
                return key in recovered

            assert simulate(strategy, replay) == actual
            cases += 1

        for s in range(1, 5):
            # Fixed s discovery times prescribe s independent 3-bit secrets.
            assert all(count <= 8 ** (4 - s) for count in by_prefix[s].values())
    assert maximum_discoveries >= 3 and positive_repeats > 0
    print(f"{cases} full adaptive traces reproduced; "
          f"{positive_repeats} positive repeats; "
          f"up to {maximum_discoveries} distinct discoveries.")
    for D in (1, 5, 32):
        for m in (64, 128, 256):
            R = 1 << m
            s = (2 * R + m ** 3 - 1) // m ** 3
            assert R + 1 + s * (D + 1) * m - m ** 3 * s <= -R // 2
    print("All per-prefix bounds and nine sample tail exponents verified.")


if __name__ == "__main__":
    audit()
