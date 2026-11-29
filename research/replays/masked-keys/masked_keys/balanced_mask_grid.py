"""Finite balanced extensions for the masked-key forward-oracle construction."""
from collections import Counter, deque
from dataclasses import dataclass


@dataclass
class Edge:
    target: int
    reverse: int
    capacity: int


class Flow:
    def __init__(self, size):
        self.adj = [[] for _ in range(size)]

    def add(self, s, t, cap):
        forward = Edge(t, len(self.adj[t]), cap)
        backward = Edge(s, len(self.adj[s]), 0)
        self.adj[s].append(forward)
        self.adj[t].append(backward)
        return forward

    def maximum(self, source, sink):
        total = 0
        while True:
            level = [-1] * len(self.adj)
            level[source] = 0
            queue = deque([source])
            while queue:
                node = queue.popleft()
                for edge in self.adj[node]:
                    if edge.capacity and level[edge.target] < 0:
                        level[edge.target] = level[node] + 1
                        queue.append(edge.target)
            if level[sink] < 0:
                return total
            current = [0] * len(self.adj)

            def push(node, available):
                if node == sink:
                    return available
                while current[node] < len(self.adj[node]):
                    edge = self.adj[node][current[node]]
                    if edge.capacity and level[edge.target] == level[node] + 1:
                        sent = push(edge.target, min(available, edge.capacity))
                        if sent:
                            edge.capacity -= sent
                            self.adj[edge.target][edge.reverse].capacity += sent
                            return sent
                    current[node] += 1
                return 0

            while (sent := push(source, sum(e.capacity for e in self.adj[source]))):
                total += sent


def balanced_grid(m, targets, orientations, required):
    """Give each label N/2 cells. Force one target per label in 'required'.

    A grid entry (a,b) holds the endpoint bits of m copies of an edge. Label
    boxes are fixed by targets and orientations, for all choices of required.
    Targets may coincide in different contexts. The simultaneously required
    target cells must be distinct. The theorem supplies sufficient spacing
    and grid size for the construction to succeed.
    """
    n = 1 << m
    full = n - 1
    count = len(targets)
    required = set(required)
    assert len(orientations) == count and len({targets[i] for i in required}) == len(required)
    assert all(0 <= x < n and 0 <= y < n for x, y in targets)
    assert all(0 <= shape < n for shape in orientations)
    used_rows = {x for x, _ in targets}
    removed = [row for row in range(n) if row not in used_rows][:count]
    assert len(removed) == count
    removed_set = set(removed)

    def inside(i, a, b):
        x, y = targets[i]
        shape = orientations[i]
        return ((x ^ a) & shape) == 0 and ((y ^ b) & (full ^ shape)) == 0

    grid = [[None] * n for _ in range(n)]
    for i in range(count):
        private = [(a, b) for a in range(n) if a not in removed_set for b in range(n)
                   if inside(i, a, b) and all(j == i or not inside(j, a, b) for j in range(count))]
        cells = [targets[i]] if i in required else []
        cells.extend(cell for cell in private if cell != targets[i] or i not in required)
        assert len(cells) >= n // 2
        for a, b in cells[:n // 2]:
            assert grid[a][b] is None
            grid[a][b] = removed[i]

    source, sink = 2 * n, 2 * n + 1
    flow = Flow(2 * n + 2)
    links = {}
    for a in range(n):
        if a in removed_set:
            grid[a] = [n + b for b in range(n)]
        else:
            flow.add(source, a, n // 2)
            for b in range(n):
                if grid[a][b] is None:
                    links[a, b] = flow.add(a, n + b, 1)
    for b in range(n):
        occupied = sum(grid[a][b] is not None for a in range(n) if a not in removed_set)
        assert occupied <= n // 2
        flow.add(n + b, sink, n // 2 - occupied)
    assert flow.maximum(source, sink) == (n - count) * n // 2
    for (a, b), edge in links.items():
        grid[a][b] = a if edge.capacity == 0 else n + b

    sizes = Counter(label for row in grid for label in row)
    assert sizes == {label: n // 2 for label in range(2*n)}
    special = {label: i for i, label in enumerate(removed)}
    for a in range(n):
        for b, label in enumerate(grid[a]):
            if label in special:
                assert inside(special[label], a, b)
            else:
                assert label == a or label == n + b
    assert all(grid[targets[i][0]][targets[i][1]] == removed[i] for i in required)
    return grid, removed
