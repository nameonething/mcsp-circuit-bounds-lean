"""Finite physical-graph, set-pairs and matching checks for selector-product.md."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, log2, prod


def set_pairs(neighbors, alphabet, degree):
    """The arguments are distinct ignored-status profiles per physical port."""
    universe = (1 << alphabet) - 1
    profiles = set().union(*neighbors)
    counts = []
    denominators = []
    for symbol, adjacent in enumerate(neighbors):
        assert all(0 <= p < universe and not (p >> symbol & 1) for p in adjacent)
        assert len(adjacent) <= degree
        ignored = {p for p in profiles if p >> symbol & 1}
        assert not ignored & adjacent
        assert all(ignored & other for index, other in enumerate(neighbors)
                   if symbol != index)
        counts.append(len(ignored))
        denominators.append(comb(len(ignored) + len(adjacent), len(adjacent)))
    inequality = sum((Fraction(1, d) for d in denominators), Fraction(0))
    assert inequality <= 1
    assert prod(1 + d for d in counts) ** degree >= alphabet ** alphabet
    return counts, inequality == 1


def exhaustive_profiles():
    """Omit empty profiles and repeated copies; neither is needed for domination."""
    systems = 0
    equalities = 0
    unequal_counts = 0
    for alphabet in (2, 3, 4):
        universe = (1 << alphabet) - 1
        for degree in (1, 2):
            choices = []
            for symbol in range(alphabet):
                target = universe ^ (1 << symbol)
                profiles = [p for p in range(1, universe) if p & ~target == 0]
                options = []
                for size in range(1, degree + 1):
                    for collection in combinations(profiles, size):
                        covered = 0
                        for p in collection:
                            covered |= p
                        if covered == target:
                            options.append(frozenset(collection))
                choices.append(options)
            for neighborhoods in product(*choices):
                counts, equality = set_pairs(neighborhoods, alphabet, degree)
                systems += 1
                equalities += equality
                unequal_counts += len(set(counts)) > 1
    assert equalities and unequal_counts
    print(f"One-block profile systems: {systems}; exact equalities: {equalities}; "
          f"nonconstant baseline counts: {unequal_counts}.")


class SelectorGraph:
    """Every pair of four features indexes a port with two private neighbors."""

    def __init__(self, coupled):
        self.blocks = 3
        self.choices = list(combinations(range(4), 2))
        self.alphabet = len(self.choices)
        self.ports = []
        self.neighbors = []
        self.edges = []
        self.dependencies = {}
        self.vertex_count = 0
        for block in range(self.blocks):
            ports = []
            neighborhoods = []
            for t, pair in enumerate(self.choices):
                port = self.new_vertex()
                ports.append(port)
                adjacent = []
                for _ in pair:
                    w = self.new_vertex()
                    leaf = self.new_vertex()
                    self.edges.extend(((port, w), (w, leaf)))
                    adjacent.append((w, leaf))
                    other = (block + 1 + (t % 2)) % self.blocks
                    self.dependencies[w] = {other} if coupled else set()
                neighborhoods.append(adjacent)
            self.ports.append(ports)
            self.neighbors.append(neighborhoods)
        self.all = (1 << self.vertex_count) - 1
        self.parameters = list(product(range(self.alphabet), repeat=self.blocks))
        self.ignored = {a: self.ignored_set(a) for a in self.parameters}

    def new_vertex(self):
        v = self.vertex_count
        self.vertex_count += 1
        return v

    def ignored_set(self, a):
        mask = 0
        for i, choice in enumerate(a):
            mask |= 1 << self.ports[i][choice]
            chosen_features = self.choices[choice]
            for t, pair in enumerate(self.choices):
                for slot, (w, leaf) in enumerate(self.neighbors[i][t]):
                    swap = sum(a[j] for j in self.dependencies[w]) % 2
                    feature = pair[slot ^ swap]
                    ignored = w if feature not in chosen_features else leaf
                    mask |= 1 << ignored
        return mask

    def check_graph(self):
        adjacent = [0] * self.vertex_count
        for u, v in self.edges:
            adjacent[u] |= 1 << v
            adjacent[v] |= 1 << u
        assert max(n.bit_count() for n in adjacent) == 2
        for a, ignored in self.ignored.items():
            for v, neighbors in enumerate(adjacent):
                if ignored >> v & 1:
                    assert not (neighbors & ignored)
                else:
                    assert neighbors & ignored
            for i, ports in enumerate(self.ports):
                assert [t for t, v in enumerate(ports) if ignored >> v & 1] == [a[i]]
        dependencies_checked = 0
        nonlocal_witness = False
        for i, ports in enumerate(self.neighbors):
            for adjacent_vertices in ports:
                for w, _ in adjacent_vertices:
                    coordinates = sorted({i} | self.dependencies[w])
                    observations = {}
                    own_only = {}
                    for a, ignored in self.ignored.items():
                        bit = ignored >> w & 1
                        key = tuple(a[j] for j in coordinates)
                        assert observations.setdefault(key, bit) == bit
                        if own_only.setdefault(a[i], bit) != bit:
                            nonlocal_witness = True
                        dependencies_checked += 1
        assert nonlocal_witness == any(self.dependencies.values())
        return dependencies_checked

    def line(self, a, i):
        return [a[:i] + (t,) + a[i + 1:] for t in range(self.alphabet)]

    def line_profiles(self, a, i):
        line = self.line(a, i)
        profiles = {}
        adjacent_profiles = []
        for neighbors in self.neighbors[i]:
            adjacent = set()
            for w, _ in neighbors:
                profile = sum(((self.ignored[point] >> w) & 1) << t
                              for t, point in enumerate(line))
                adjacent.add(profile)
                profiles.setdefault(profile, w)
            adjacent_profiles.append(adjacent)
        counts, equality = set_pairs(adjacent_profiles, self.alphabet, 2)
        assert equality and counts == [2] * self.alphabet
        return profiles


def check_physical_products(coupled):
    graph = SelectorGraph(coupled)
    dependencies_checked = graph.check_graph()
    cache = {}
    for a in graph.parameters:
        for i in range(graph.blocks):
            key = (i, a[:i] + a[i + 1:])
            if key not in cache:
                cache[key] = graph.line_profiles(a, i)
    thinnings = 0
    probe_tuples = 0
    label_checks = 0
    best_product = 0
    for a in graph.parameters:
        representatives = []
        for i in range(graph.blocks):
            line_profiles = cache[i, a[:i] + a[i + 1:]]
            representatives.append([w for p, w in line_profiles.items() if p >> a[i] & 1])
        full_product = prod(1 + len(ws) for ws in representatives)
        thinned_products = []
        for mask in range(1 << graph.blocks):
            retained = {i for i in range(graph.blocks) if mask >> i & 1}
            probes = []
            for i in sorted(retained):
                probes.append([0] + [1 << w for w in representatives[i]
                                     if not graph.dependencies[w] & (retained - {i})])
            points = sorted({a, *(p for i in retained for p in graph.line(a, i))})
            signatures = set()
            count = 0
            for selection in product(*probes):
                test = sum(selection)
                assert test.bit_count() == sum(bool(x) for x in selection)
                signature = 0
                for index, point in enumerate(points):
                    essential_count = (test & ~graph.ignored[point]).bit_count()
                    # These values are forced for every normalized decoder.
                    assert essential_count <= 1
                    signature |= essential_count << index
                    label_checks += 1
                assert signature not in signatures
                signatures.add(signature)
                count += 1
            assert count == prod(map(len, probes))
            thinnings += 1
            probe_tuples += count
            thinned_products.append(count)
            best_product = max(best_product, count)
        if coupled:
            # Uniform R means theta=1/2, k=1. Clear denominators after log.
            assert prod(thinned_products) ** 4 >= full_product ** (1 << graph.blocks)
        else:
            assert thinned_products[-1] == full_product
        assert full_product ** 2 >= graph.alphabet ** graph.blocks
    print(f"Physical graphs k={int(coupled)}: {graph.vertex_count} vertices, "
          f"{len(graph.edges)} edges, {len(graph.parameters)} maximal ignored sets, "
          f"{dependencies_checked} status checks, {len(cache)} equality lines, "
          f"{thinnings} thinnings, {probe_tuples} probe tuples, {label_checks} forced labels, "
          f"largest tested product {best_product}.")


def matching(q=5):
    even = sum(1 << (2 * i) for i in range(q))
    reached = set()
    checks = 0
    for x in range(1 << (2 * q)):
        offset = (x & even).bit_count() % 2
        differences = sum((((x >> (2 * i)) ^ (x >> (2 * i + 1))) & 1) << i
                          for i in range(q))
        reached.add((offset, differences))
        for a in range(1 << q):
            essential = sum(1 << (2 * i + ((a >> i) & 1)) for i in range(q))
            value = offset ^ ((a & differences).bit_count() % 2)
            assert value == (essential & x).bit_count() % 2
            checks += 1
    assert len(reached) == 1 << (q + 1)
    print(f"Matching: {q} edges, {1 << q} minimum supports, {len(reached)} reachable "
          f"addresses, {checks} complete input/decoder comparisons.")


def overlapping_graph():
    """Shared neighbors with an OR guard depending globally on two more blocks."""
    blocks = 4
    alphabet = 3
    nports = blocks * alphabet
    parameters = list(product(range(alphabet), repeat=blocks))

    def port(i, t):
        return (i % blocks) * alphabet + t

    def private(i, t):
        return nports + 2 * port(i, t)

    def shared(i, t):
        return 3 * nports + 2 * port(i, t)

    def line(a, i):
        return [a[:i] + (t,) + a[i + 1:] for t in range(alphabet)]

    def neighbors(i, t):
        return [shared(i, t), shared(i - 1, t), private(i, t)]

    edges = set()
    for i in range(blocks):
        for t in range(alphabet):
            edges.update((port(i, t), w) for w in neighbors(i, t))
            edges.update((w, w + 1) for w in (private(i, t), shared(i, t)))
    n = 5 * nports
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    assert max(map(len, adjacency)) == 3
    ignored = {}
    for a in parameters:
        J = {port(i, t) for i, t in enumerate(a)}
        for i in range(blocks):
            for t in range(alphabet):
                w = private(i, t)
                J.add(w if a[i] != t else w + 1)
                w = shared(i, t)
                guard = a[(i + 2) % blocks] == t or a[(i + 3) % blocks] == t
                take = a[i] != t and a[(i + 1) % blocks] != t and guard
                J.add(w if take else w + 1)
        assert all((v in J) == (not bool(J & adjacency[v])) for v in range(n))
        ignored[a] = J
    also_selected = 0
    thinning_count = 0
    labels_tested = 0
    probe_tuples = 0
    total_entropy = 0.0
    total_weighted_sensitivity = 0.0
    total_log_product = 0.0
    largest_product = 0
    saw_strict_locality_gain = False
    for a in parameters:
        reps = []
        sensitivity = {}
        for i in range(blocks):
            local = {}
            neighborhoods = []
            for t in range(alphabet):
                adjacent = set()
                for w in neighbors(i, t):
                    status = sum((w in ignored[b]) << index for index, b in enumerate(line(a, i)))
                    adjacent.add(status)
                    if w in ignored[a]:
                        old = local.get(status)
                        if old is None or (w >= 3 * nports and old < 3 * nports):
                            local[status] = w
                neighborhoods.append(adjacent)
            counts, _ = set_pairs(neighborhoods, alphabet, 3)
            assert counts[a[i]] == len(local)
            rs = list(local.values())
            reps.append(rs)
            for w in rs:
                changing = {j for j in range(blocks) if any(w not in ignored[b] for b in line(a, j))}
                assert i in changing
                sensitivity[i, w] = changing - {i}
                if w >= 3 * nports and len(changing) < blocks:
                    saw_strict_locality_gain = True
            total_entropy += log2(1 + len(rs))
            total_weighted_sensitivity += (log2(1 + len(rs)) / len(rs)
                                           * sum(len(sensitivity[i, w]) for w in rs))
        distinct = set().union(*map(set, reps))
        also_selected += sum(map(len, reps)) - len(distinct)
        for mask in range(1 << blocks):
            R = {i for i in range(blocks) if mask >> i & 1}
            groups = [[w for w in reps[i] if not sensitivity[i, w] & R] for i in sorted(R)]
            assert sum(map(len, groups)) == len(set().union(*map(set, groups)))
            points = sorted({a, *(b for i in R for b in line(a, i))})
            outputs = set()
            for choices in product(*[[None, *ws] for ws in groups]):
                test = {w for w in choices if w is not None}
                forced = tuple(len(test - ignored[b]) for b in points)
                assert all(value <= 1 for value in forced) and forced not in outputs
                outputs.add(forced)
                labels_tested += len(points)
            count = prod(1 + len(ws) for ws in groups)
            assert len(outputs) == count
            thinning_count += 1
            probe_tuples += count
            largest_product = max(largest_product, count)
            total_log_product += log2(count)
    assert also_selected and saw_strict_locality_gain
    W = total_entropy / len(parameters)
    mean_sensitivity = total_weighted_sensitivity / total_entropy
    assert W >= blocks * log2(alphabet) / 3
    assert total_log_product / thinning_count + 1e-12 >= 0.5 ** (mean_sensitivity + 1) * W
    print(f"Overlapping neighborhoods: {n} vertices, {len(edges)} edges, {len(parameters)} "
          f"maximal ignored sets, {also_selected} cross-block duplicated baseline witnesses, "
          f"{thinning_count} thinnings, {probe_tuples} tuples, {labels_tested} forced labels, "
          f"max tested product {largest_product}, weighted sensitivity {mean_sensitivity:.6f}.")


if __name__ == "__main__":
    exhaustive_profiles()
    check_physical_products(False)
    check_physical_products(True)
    overlapping_graph()
    matching()
