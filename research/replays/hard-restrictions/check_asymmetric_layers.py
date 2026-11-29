"""Exhaust the first globally asymmetric layer above the symmetric query budget."""

from symmetric_recovery import recover_cover


def main():
    n = 13
    active = (0, 2, 3, 6, 9, 11)
    S = sum(1 << v for v in active)
    ignored = [v for v in range(n) if v not in active]
    edges = [(1 << u) | (1 << v) for u in active for v in ignored]
    small_covers = [x for x in range(1 << n) if x.bit_count() <= 6 and all(x & e for e in edges)]
    assert small_covers == [S]

    # At weight five of the six actual essential inputs, remember which
    # particular input was omitted. Physical ignored bits may also be set.
    selectors = []
    for x in range(1 << n):
        y = x & S
        if y.bit_count() <= 4:
            selectors.append((False, (0, 1, 1, 0, 1)[y.bit_count()]))
        elif y == S:
            selectors.append((True, 6))
        else:
            missing = next(i for i, v in enumerate(active) if not (y >> v & 1))
            selectors.append((True, missing))

    def make_truth(high):
        return [((high >> t) & 1) if high_layer else t for high_layer, t in selectors]

    def address(x, bit):
        return 97 if bit else (541, 11)[(13 * x.bit_count() + x) % 3 == 0]

    representative = make_truth(1)
    transcript = {}

    def evaluator(x):
        value = address(x, representative[x])
        transcript[x] = value
        return value

    answer = recover_cover(n, edges, 3, evaluator)
    assert answer == S
    assert max(x.bit_count() for x in transcript) <= 4
    families = 0
    trace_tests = 0
    checked_assignments = 0
    for high in range(128):
        weight_five = high & 63
        if weight_five in (0, 63):
            continue
        truth = make_truth(high)
        values_at_five = {truth[S ^ (1 << v)] for v in active}
        assert values_at_five == {0, 1}
        real_support = sum(1 << v for v in range(n)
                           if any(truth[x] != truth[x ^ (1 << v)] for x in range(1 << n)))
        assert real_support == S and all(truth[e] == 1 for e in edges) and not truth[0]
        for x, expected in transcript.items():
            assert address(x, truth[x]) == expected
        families += 1
        trace_tests += len(transcript)
        checked_assignments += len(truth)
    assert families == 124
    print(f"All {families} asymmetric choices on weight five and unrestricted values at "
          f"weight six: {checked_assignments} complete physical assignments, "
          f"{trace_tests} replayed forward answers, {len(transcript)} distinct queries per "
          f"family, all of weight at most four. Each has the same verified unique minimum "
          f"cover of six vertices and exactly that essential support.")


if __name__ == "__main__":
    main()
