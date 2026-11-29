"""Integral error tables for sparse deterministic leave-one-out training families."""

from collections import Counter, deque
from itertools import combinations
from math import factorial, floor, log


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


class Dinic:
    def __init__(self, size):
        self.graph = [[] for _ in range(size)]

    def edge(self, u, v, capacity):
        forward = [v, capacity, len(self.graph[v])]
        reverse = [u, 0, len(self.graph[u])]
        self.graph[u].append(forward)
        self.graph[v].append(reverse)
        return forward

    def flow(self, source, sink):
        value = 0
        while True:
            level = [-1] * len(self.graph)
            level[source] = 0
            queue = deque([source])
            while queue:
                u = queue.popleft()
                for v, capacity, _ in self.graph[u]:
                    if capacity and level[v] < 0:
                        level[v] = level[u] + 1
                        queue.append(v)
            if level[sink] < 0:
                return value
            pointer = [0] * len(level)

            def augment(u, amount):
                if u == sink:
                    return amount
                while pointer[u] < len(self.graph[u]):
                    e = self.graph[u][pointer[u]]
                    v, capacity, rev = e
                    if capacity and level[v] == level[u] + 1:
                        pushed = augment(v, min(amount, capacity))
                        if pushed:
                            e[1] -= pushed
                            self.graph[v][rev][1] += pushed
                            return pushed
                    pointer[u] += 1
                return 0

            while (pushed := augment(source, 10**20)) > 0:
                value += pushed


def error_table(n, family, capacity, demand):
    full = (1 << n) - 1
    upper = sorted({s | b for s in family for b in bits(full ^ s)})
    first_right = 1 + len(family)
    right = {b: i + first_right for i, b in enumerate(upper)}
    sink = first_right + len(upper)
    network = Dinic(sink + 1)
    marks = []
    for i, s in enumerate(family, 1):
        network.edge(0, i, demand)
        for b in bits(full ^ s):
            record = network.edge(i, right[s | b], 1)
            marks.append((s, s | b, record))
    for b in upper:
        network.edge(right[b], sink, capacity)
    if network.flow(0, sink) != len(family) * demand:
        return False
    by_set, by_extension = Counter(), Counter()
    for s, b, record in marks:
        if record[1] == 0:
            by_set[s] += 1
            by_extension[b] += 1
    assert all(by_set[s] == demand for s in family)
    assert all(v <= capacity for v in by_extension.values())
    return True


def integer_bound(n, m, k, d):
    eta = (log(k) + log(factorial(m))) / (d * log(n - m + 1))
    return max(0, floor((n - m) * (1 - eta) + 1e-11))


def tiny_exhaustion():
    n, m, d = 5, 2, 1
    full = (1 << n) - 1
    universe = [sum(1 << i for i in t) for t in combinations(range(n), m)]
    hall = [n - m] * (1 << len(universe))
    for labels in range(1, len(hall)):
        family = [universe[b.bit_length() - 1] for b in bits(labels)]
        degrees = Counter(s | b for s in family for b in bits(full ^ s))
        inner_swaps = sum(k * (k - 1) for k in degrees.values())
        bound = len(family) * (n - m) * (log(len(family)) + log(factorial(m))) / log(n - m + 1)
        assert inner_swaps <= bound + 1e-10
        hall[labels] = sum(min(d, k) for k in degrees.values()) // len(family)
        for b in bits(labels):
            hall[labels] = min(hall[labels], hall[labels ^ b])
        assert error_table(n, family, d, hall[labels])
        assert not error_table(n, family, d, hall[labels] + 1)
        assert hall[labels] >= integer_bound(n, m, len(family), d)
    print(f"All {len(hall)-1} nonempty families of pairs of five vertices: exact Hall minima,"
          " upper/lower max flows, entropy swap inequality")


def main():
    tiny_exhaustion()
    # A common center and all of its one-replacement neighbors tests simultaneous assignment.
    n, m, d = 90, 5, 4
    center = (1 << m) - 1
    family = {center} | {(center ^ old) | (1 << v) for old in bits(center) for v in range(m, n)}
    demand = integer_bound(n, m, len(family), d)
    assert demand > 0 and error_table(n, sorted(family), d, demand)
    # This example even permits the following stronger simultaneous target.
    stronger = n - m - 4
    assert error_table(n, sorted(family), d, stronger)
    print(f"One-swap ball: N={n}, m={m}, d={d}, K={len(family)}; theorem {demand}/{n-m};"
          f" explicit simultaneous error assignment {stronger}/{n-m}")


if __name__ == "__main__":
    main()
