"""Translate a parity completion to a signed two-input Boolean gate list."""
from functools import reduce
from math import ceil, log2


class Circuit:
    """Wire zero is false and bitwise complement of a wire denotes its free negation."""
    def __init__(self, n):
        self.n = n
        self.gates = []
        self.cache = {}

    def gate(self, op, x, y):
        if op == "or":
            return ~self.gate("and", ~x, ~y)
        if op == "and":
            if x == 0 or y == 0 or x == ~y:
                return 0
            if x == -1 or x == y:
                return y
            if y == -1:
                return x
        else:
            if x == y:
                return 0
            if x == ~y:
                return -1
            if x in (0, -1):
                return y if x == 0 else ~y
            if y in (0, -1):
                return x if y == 0 else ~x
        key = (op, min(x, y), max(x, y))
        if key not in self.cache:
            self.gates.append(key)
            self.cache[key] = self.n + len(self.gates)
        return self.cache[key]

    def xor_many(self, signals):
        return reduce(lambda a, b: self.gate("xor", a, b), signals, 0)

    def or_many(self, signals):
        return reduce(lambda a, b: self.gate("or", a, b), signals, 0)

    def evaluate_table(self, root):
        N = 1 << self.n
        mask = (1 << N)-1
        wires = [0] + [sum(1 << x for x in range(N) if (x >> i) & 1) for i in range(self.n)]
        def signal(i):
            return wires[i] if i >= 0 else mask ^ wires[~i]
        for op, x, y in self.gates:
            a, b = signal(x), signal(y)
            wires.append(a ^ b if op == "xor" else a & b)
        return signal(root)

    def linear(self, wires, columns, width):
        return [self.xor_many(w for w, col in zip(wires, columns) if (col >> j) & 1) for j in range(width)]

    def features(self, bits, weights, field):
        result = [-1]+[0]*(field.bits-1)
        for selector, weight in zip(bits, weights):
            # Multiply by 1 + selector*(weight+1); the old-field multiplier is fixed.
            diff = self.linear(result, [field.mul(1 << i, weight ^ 1) for i in range(field.bits)], field.bits)
            result = [self.gate("xor", a, self.gate("and", selector, b)) for a, b in zip(result, diff)]
        return result

    def multiply(self, a, b, field, output_width=None):
        width = field.bits if output_width is None else output_width
        terms = [[] for _ in range(width)]
        mask = (1 << width)-1
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                if x == 0 or y == 0:
                    continue
                v = field.mul(1 << i, 1 << j) & mask
                if v:
                    wire = self.gate("and", x, y)
                    while v:
                        bit = v & -v
                        terms[bit.bit_length()-1].append(wire)
                        v ^= bit
        return [self.xor_many(t) for t in terms]

    def bucket_index(self, bits, ends):
        width = (len(ends)-1).bit_length()
        count = [0]*width
        for end in ends[:-1]:
            less = 0
            for i, x in enumerate(bits):
                less = self.gate("or" if (end >> i) & 1 else "and", ~x, less)
            carry = ~less
            new = []
            for digit in count:
                new.append(self.gate("xor", digit, carry))
                carry = self.gate("and", digit, carry)
            count = new
        return count

    def minterms(self, bits):
        terms = [-1]
        for x in bits:
            terms = [self.gate("and", a, ~x) for a in terms] + [self.gate("and", a, x) for a in terms]
        return terms

    def lookup(self, address, words, width):
        if not address:
            return [-1 if (words[0] >> j) & 1 else 0 for j in range(width)]
        log_m = log2(max(2, len(words)*width))
        low = min(len(address), max(1, ceil(2*log2(max(2, log_m)))))
        block = max(1, int(log_m - 5*log2(max(2, log_m))))
        lower, higher = self.minterms(address[:low]), self.minterms(address[low:])
        catalogs = []
        for start in range(0, len(lower), block):
            catalog = [0]
            for item in lower[start:start+block]:
                catalog += [self.gate("or", prev, item) for prev in catalog]
            catalogs.append(catalog)
        outputs = [[] for _ in range(width)]
        for prefix, high in enumerate(higher):
            start = prefix << low
            if start >= len(words):
                break
            for bit in range(width):
                pieces = []
                for i, catalog in enumerate(catalogs):
                    lo = i*block
                    subset = sum(((words[start+j] >> bit) & 1) << (j-lo)
                                 for j in range(lo, min(lo+block, len(lower), len(words)-start)))
                    pieces.append(catalog[subset])
                outputs[bit].append(self.gate("and", high, self.or_many(pieces)))
        return [self.or_many(signals) for signals in outputs]


def gate_list(completion):
    c = completion
    circuit = Circuit(len(c.hash_columns))
    xs = list(range(1, circuit.n+1))
    ys = circuit.linear(xs, c.hash_columns, c.hash_width)
    u = circuit.features(xs, c.first_weights, c.first_field)
    v = circuit.features(ys, c.last_weights, c.last_field)
    word = circuit.lookup(circuit.bucket_index(ys, c.ends), c.words, c.last_field.bits)
    # The old field is the constant coordinate in the tower, so u needs no conversion.
    w = circuit.multiply(u, v, c.last_field)
    return circuit, circuit.multiply(w, word, c.last_field, 1)[0]
