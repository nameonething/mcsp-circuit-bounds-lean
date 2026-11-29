"""Audit the threshold partition in layered unambiguous read-once programs."""

from random import Random


def generate(n, version):
    rng = Random(503231 + version)
    # A guessed future checksum splits paths even for the same output value.
    width = 2 + version % 3
    tables = [[[rng.randrange(width) for _ in range(2)] for _ in range(width)]
              for _ in range(n)]
    order = list(range(n))
    rng.shuffle(order)
    labels = [rng.randrange(2) for _ in range(width)]
    return width, tables, order, labels


def all_paths(program, bit):
    width, tables, order, labels = program
    n = len(order)
    paths = {}
    for x in range(1 << n):
        # A second path makes the wrong guess and dies at the final test.
        for guessed in range(2):
            state = checksum = 0
            vertices = ["start", (0, guessed, state, checksum)]
            for i, q in enumerate(order):
                answer = (x >> q) & 1
                state = tables[i][state][answer]
                checksum ^= answer
                vertices.append((i + 1, guessed, state, checksum))
            if guessed == checksum and labels[state] == bit:
                assert x not in paths
                paths[x] = vertices + ["accept"]
    assert width == len(labels)
    return paths, [0, 0, *(sum(1 << q for q in order[:i]) for i in range(1, n + 1)),
                   (1 << n) - 1]


def check_partition(program, output, threshold, minimum):
    paths, past = all_paths(program, output)
    if len(paths) < threshold:
        return False
    n = len(program[2])
    universe = (1 << n) - 1
    prefixes, suffixes = {}, {}
    edges = set()
    for word, path in paths.items():
        for i, v in enumerate(path):
            prefixes.setdefault(v, set()).add(word & past[i])
            suffixes.setdefault(v, set()).add(word & (universe ^ past[i]))
            if i:
                edges.add((path[i - 1], v, word & (past[i] ^ past[i - 1])))
    for i in range(len(past)):
        layer = {path[i] for path in paths.values()}
        rectangles = [{p | q for p in prefixes[v] for q in suffixes[v]} for v in layer]
        assert sum(map(len, rectangles)) == len(set.union(*rectangles)) == len(paths)
    cells = {}
    for word, path in paths.items():
        i = next(i for i, v in enumerate(path) if len(prefixes[v]) >= threshold)
        v = path[i]
        cells.setdefault(v, [i, set(), set()])[1].add(word & past[i])
        cells[v][2].add(word)
    small_suffix = small_prefix = 0
    for v, (_, first, cell) in cells.items():
        right = suffixes[v]
        assert cell == {p | q for p in first for q in right}
        if len(right) < minimum:
            small_suffix += len(cell)
        elif len(first) < minimum:
            small_prefix += len(cell)
    assert small_suffix <= len(edges) * threshold * minimum
    assert small_prefix * threshold <= len(past) * minimum * (1 << n)
    return True


def check_terminal_labels(program, threshold, minimum):
    paths = {}
    for value in range(2):
        color_paths, past = all_paths(program, value)
        for word, path in color_paths.items():
            _, guessed, state, _ = path[-2]
            label = (guessed, state)
            paths[word] = (label, path[:-1] + [("terminal", label)])
    n = len(program[2])
    assert len(paths) == 1 << n
    universe = (1 << n) - 1
    prefixes, suffixes, labels, edges = {}, {}, {}, set()
    for word, (label, path) in paths.items():
        labels[label] = labels.get(label, 0) + 1
        for i, v in enumerate(path):
            prefixes.setdefault(v, set()).add(word & past[i])
            suffixes.setdefault((v, label), set()).add(word & (universe ^ past[i]))
            if i:
                edges.add((path[i - 1], v, word & (past[i] ^ past[i - 1])))
    cells = {}
    first_by_vertex = {}
    for word, (label, path) in paths.items():
        if labels[label] < threshold:
            continue
        i = next(i for i, v in enumerate(path) if len(prefixes[v]) >= threshold)
        v = path[i]
        first_by_vertex.setdefault(v, set()).add(word & past[i])
        cells.setdefault((v, label), set()).add(word)
    bad_prefix = bad_suffix = 0
    for (v, label), cell in cells.items():
        first, right = first_by_vertex[v], suffixes[v, label]
        assert cell == {p | q for p in first for q in right}
        if len(right) < minimum:
            bad_suffix += len(cell)
        elif len(first) < minimum:
            bad_prefix += len(cell)
    assert bad_suffix <= len(edges) * len(labels) * threshold * minimum
    assert bad_prefix * threshold <= len(past) * minimum * (1 << n)


if __name__ == "__main__":
    checked = sum(check_partition(generate(7, v), bit, b, k)
                  for v in range(36) for bit in range(2)
                  for b in (2, 4, 8, 16) for k in (1, 2, 3) if k <= b)
    print(f"{checked} unambiguous first-crossing partitions checked on seven inputs.")
    checks = 0
    for v in range(36):
        for b in (2, 4, 8, 16):
            for k in range(1, min(3, b) + 1):
                check_terminal_labels(generate(7, v), b, k)
                checks += 1
    print(f"{checks} simultaneous terminal-label partitions checked.")
