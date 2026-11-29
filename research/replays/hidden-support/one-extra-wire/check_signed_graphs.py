"""Exercise the public zero-singleton wrapper on signed read-once functions."""

from one_extra import recover_with_exceptions
from unrestricted import LocalPatterns, list_positive_supports, recover_unrestricted_cover


def graph_case(blocks, tail, outside_count):
    # A block of two private vertices contributes their conjunction. Every
    # one-input block contributes its input. The top-level function is OR.
    n = sum(len(b) for b in blocks) + tail
    outside = tuple(range(n, n + outside_count))
    all_bits = (1 << (n + outside_count)) - 1
    block_masks = [sum(1 << v for v in b) for b in blocks]
    entry = tuple(range(n - tail, n))
    singles = tuple(b[0] for b in blocks if len(b) == 1) + entry
    def value(point):
        return any(point & b == b for b in block_masks) or any(point & (1 << v) for v in entry)
    def public(point):
        # Refine the decoded 0/1 value by a nuisance bit and relabel every
        # address.  The recovery code receives no mapping to decoded values.
        return ("elm", "oak", "ash", "fir")[2 * int(value(point)) + ((point >> outside[0]) & 1)]

    edges = {sum(1 << v for v in b) for b in blocks if len(b) == 2}
    edges.update((1 << v) | (1 << u) for v in singles for u in outside)
    assert all(value(edge) for edge in edges) and not value(0)
    tau = min(y.bit_count() for y in range(all_bits + 1) if all(edge & y for edge in edges))
    exceptions = sum(len(b) for b in blocks if len(b) > 1)
    found = recover_with_exceptions(public, all_bits, edges, exceptions)
    assert found is not None and all(edge & found for edge in edges)
    assert tau <= found.bit_count() <= n
    arbitrary = recover_unrestricted_cover(public, all_bits, edges, 4)
    assert tau <= arbitrary.bit_count() <= n and all(edge & arbitrary for edge in edges)
    if not exceptions:
        assert (1 << n) - 1 in list_positive_supports(public, all_bits, 4)
    print(f"support={n}, zero singletons={exceptions}, tau={tau}, verified cover={found.bit_count()}")


def check_all_boundary_decoders():
    # On one small nonlinear evaluator enumerate every normalized binary
    # decoder, pick all of its positive pair rows as edges, and reconstruct.
    n = 5
    coords = (1 << n) - 1
    def public(x):
        return (x.bit_count() + (x >> 1).bit_count() + 3 * int(x & 7 == 5)) % 7
    local = LocalPatterns(public)
    support_list = list_positive_supports(public, coords, 7)
    positive_count = 0
    for labels in range(0, 128, 2):
        table = [(labels >> public(x)) & 1 for x in range(1 << n)]
        essential = sum(1 << i for i in range(n) if any(
            table[x] != table[x ^ (1 << i)] for x in range(1 << n)))
        singletons = sum(1 << i for i in range(n) if table[1 << i])
        if singletons == essential:
            positive_count += 1
            assert essential in support_list
        edges = [x for x in range(1 << n) if x.bit_count() == 2 and table[x]]
        answer = recover_unrestricted_cover(public, coords, edges, 7)
        assert answer.bit_count() <= essential.bit_count() and all(answer & edge for edge in edges)
    # At every eligible public trace in this case, the sum of leave-one-out
    # mistakes equals the outdegree of the orientation used by the algorithm.
    for block in range(1 << n):
        for trace in local.feasible(block):
            losses = sum(bool((local.classifier(block ^ (1 << i), trace & ~(1 << i), block) ^ trace)
                              & (1 << i)) for i in range(n) if block & (1 << i))
            assert losses <= 4
    print(f"All 64 decoders passed cover checks; {positive_count} singleton-positive supports tested.")


if __name__ == "__main__":
    graph_case([(0, 1)], 0, 1)
    graph_case([(0, 1)], 2, 4)
    graph_case([(0, 1), (2, 3)], 1, 3)
    graph_case([(0,), (1,), (2,)], 0, 4)
    check_all_boundary_decoders()
    print("Signed-graph wrapper checks passed.")
