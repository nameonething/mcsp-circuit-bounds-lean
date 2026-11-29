"""Construct an ordinary Boolean circuit satisfying explicit GF(2) table constraints.

Rows are Python integers. Bit x is the coefficient of the function value at
address x. This reference implementation favors small-instance verification.
The accompanying proof gives the uniform asymptotic running time and gate bound.
"""
from dataclasses import dataclass
from itertools import product
from math import ceil, log2
from random import Random


def poly_mod(x, p):
    while x.bit_length() >= p.bit_length():
        x ^= p << (x.bit_length() - p.bit_length())
    return x


def poly_gcd(a, b):
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_square(x, p):
    return poly_mod(sum(((x >> i) & 1) << (2*i) for i in range(x.bit_length())), p)


class BinaryField:
    """Polynomial basis of the field of order 2**bits."""
    def __init__(self, bits):
        self.bits = bits
        self.order = 1 << bits
        for p in range(self.order + 1, 2*self.order, 2):
            root = poly_mod(2, p)
            y = root
            for _ in range(bits // 2):
                y = poly_square(y, p)
                if poly_gcd(y ^ root, p) != 1:
                    break
            else:
                self.p = p
                return
        raise ArithmeticError("No irreducible polynomial found")

    def mul(self, x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            y >>= 1
            x <<= 1
            if x & self.order:
                x ^= self.p
        return value


class QuadraticField:
    """Z**2+Z+c is irreducible when the old field's absolute trace of c is 1."""
    def __init__(self, base):
        self.base = base
        self.bits = 2*base.bits
        self.order = 1 << self.bits
        self.c = next(1 << i for i in range(base.bits) if absolute_trace(base, 1 << i) == 1)

    def mul(self, x, y):
        base = self.base
        a, u = x & (base.order-1), x >> base.bits
        b, v = y & (base.order-1), y >> base.bits
        low = base.mul(a, b)
        high = base.mul(a ^ u, b ^ v) ^ low
        return (high << base.bits) ^ low ^ base.mul(self.c, base.mul(u, v))


def power(field, x, n):
    result = 1
    while n:
        if n & 1:
            result = field.mul(result, x)
        x = field.mul(x, x)
        n >>= 1
    return result


def absolute_trace(field, x):
    total = 0
    for _ in range(field.bits):
        total ^= x
        x = field.mul(x, x)
    return total


def extend(field, bits):
    while field.bits < bits:
        field = QuadraticField(field)
    return field


def add_binary(basis, value):
    while value:
        p = value.bit_length()-1
        if p not in basis:
            basis[p] = value
            return True
        value ^= basis[p]
    return False


def field_rank(matrix, field):
    basis = {}
    for row in matrix:
        v = row[:]
        for pos in range(len(v)):
            factor = v[pos]
            if not factor:
                continue
            if pos not in basis:
                inv = power(field, factor, field.order-2)
                basis[pos] = [field.mul(c, inv) for c in v]
                break
            v = [a ^ field.mul(factor, b) for a, b in zip(v, basis[pos])]
    return len(basis)


def binary_solve(rows, rhs):
    """Return a word meeting an independent system, taking free variables zero."""
    basis = {}
    for a, b in zip(rows, rhs):
        while a:
            i = a.bit_length()-1
            if i not in basis:
                basis[i] = (a, b)
                break
            a ^= basis[i][0]
            b ^= basis[i][1]
        else:
            if b:
                raise ValueError("Inconsistent system")
    word = 0
    for i in sorted(basis):
        a, b = basis[i]
        if ((word & a).bit_count() & 1) ^ b:
            word |= 1 << i
    return word


def feature_values(weights, field):
    values = [1]
    for t in weights:
        values += [field.mul(t, v) for v in values]
    return values


def table_columns(rows, count):
    return [sum(((row >> x) & 1) << i for i, row in enumerate(rows)) for x in range(count)]


def pivot_hash(n, pivots):
    d = len(pivots)
    field = BinaryField(n)
    for r in range(max(1, (d-1).bit_length()), min(n, (d*d).bit_length())+1):
        mask = (1 << r)-1
        for seed in range(1, field.order):
            if len({field.mul(seed, x) & mask for x in pivots}) == d:
                return r, [field.mul(seed, 1 << i) & mask for i in range(n)]
    raise AssertionError("A pivot-separating linear hash must exist")


def xor_values(weights):
    values = [0]
    for t in weights:
        values += [v ^ t for v in values]
    return values


def folded(rows, count, hashed, weights, field):
    monomials = feature_values(weights, field)
    result = []
    for row in rows:
        values = [0]*count
        while row:
            bit = row & -row
            row ^= bit
            x = bit.bit_length()-1
            values[hashed[x]] ^= monomials[x]
        result.append(values)
    return result


def deterministic_weights(n, small, rows, count, hashed):
    """Test the remaining univariate polynomial exactly after each specialization."""
    degree = len(rows)*((1 << n)-1)
    large = extend(small, (degree+1).bit_length())
    fixed = []
    for i in range(n):
        for choice in range(small.order):
            for point in range(degree+1):
                z = power(large, point, 1 << (i+1))
                trial = fixed + [choice]
                for _ in range(i+1, n):
                    trial.append(z)
                    z = large.mul(z, z)
                if field_rank(folded(rows, count, hashed, trial, large), large) == len(rows):
                    break
            else:
                continue
            fixed.append(choice)
            break
        else:
            raise AssertionError("Lost the nonzero minor during specialization")
    return fixed


def bucket_boundaries(matrix, base, k):
    basis = {}
    count = len(matrix[0])
    ends = []
    previous = 0
    for y in range(count):
        for bit in range(base.bits):
            column = sum(((row[y] >> bit) & 1) << j for j, row in enumerate(matrix))
            add_binary(basis, column)
        if len(basis) - previous >= k and len(basis) < len(matrix):
            ends.append(y+1)
            previous = len(basis)
    assert len(basis) == len(matrix)
    return ends + [count]


def packed_equations(matrix, ends, weights, field):
    monomials = feature_values(weights, field)
    output = []
    for row in matrix:
        start = 0
        packed = 0
        for j, end in enumerate(ends):
            value = 0
            for y in range(start, end):
                value ^= field.mul(row[y], monomials[y])
            # The coefficient-of-one functional is nonzero on the field. Its
            # product pairing is nondegenerate, as multiplication by u != 0 is invertible.
            for bit in range(field.bits):
                if field.mul(value, 1 << bit) & 1:
                    packed |= 1 << (j*field.bits + bit)
            start = end
        output.append(packed)
    return output


@dataclass
class Completion:
    first_field: object
    last_field: object
    hash_columns: list
    hash_width: int
    first_weights: list
    last_weights: list
    ends: list
    words: list

    def table(self):
        small, large = self.first_field, self.last_field
        hashed = xor_values(self.hash_columns)
        s = feature_values(self.first_weights, small)
        z = feature_values(self.last_weights, large)
        lookup = [j for j, (start, end) in enumerate(zip([0]+self.ends[:-1], self.ends))
                  for _ in range(start, end)]
        mask = 0
        for x, y in enumerate(hashed):
            v = large.mul(large.mul(s[x], z[y]), self.words[lookup[y]])
            mask |= (v & 1) << x
        return mask

    def with_syndrome(self, rows, rhs):
        """Retarget the same linear family to another right-hand side for these rows."""
        from dataclasses import replace
        matrix = folded(rows, 1 << self.hash_width, xor_values(self.hash_columns), self.first_weights,
                        self.first_field)
        equations = packed_equations(matrix, self.ends, self.last_weights, self.last_field)
        memory = binary_solve(equations, rhs)
        L = self.last_field
        return replace(self, words=[(memory >> (i*L.bits)) & (L.order-1) for i in range(len(self.ends))])


def complete(n, rows, rhs, *, block_rank=None, seed=113, force_specialization=False):
    """Synthesize a solution for independent equations, one bit in rhs per row.

    Small block_rank values exercise multiple buckets on small examples. Omitting
    it uses the near-optimal packing parameters of the asymptotic construction.
    The seeded trials only accelerate verified choices; both stages have exact fallbacks.
    """
    d = len(rows)
    if n < 1 or not d or len(rhs) != d or any(b not in (0, 1) for b in rhs):
        raise ValueError("Expected a positive arity, independent nonempty rows and one RHS bit per row")
    if any(r < 0 or r.bit_length() > (1 << n) for r in rows):
        raise ValueError("A mask has a coefficient outside the table")
    basis, pivots = {}, []
    for x, col in enumerate(table_columns(rows, 1 << n)):
        if add_binary(basis, col):
            pivots.append(x)
    if len(pivots) != d:
        raise ValueError("The reference compiler expects independent rows")
    r, hash_columns = pivot_hash(n, pivots)
    hashed = xor_values(hash_columns)
    small = BinaryField((2*n*d).bit_length())
    rng = Random(seed)
    first = None
    if not force_specialization:
        for j in range(30):
            trial = [1]*n if j == 0 else [rng.randrange(small.order) for _ in range(n)]
            matrix = folded(rows, 1 << r, hashed, trial, small)
            if field_rank(matrix, small) == d:
                first = trial
                break
    if first is None:
        first = deterministic_weights(n, small, rows, 1 << r, hashed)
        matrix = folded(rows, 1 << r, hashed, first, small)
    slack = small.bits + (d*(r+1)).bit_length() + 2
    if block_rank is None:
        target = min(d, max(1, ceil(log2(d+2))**4))
        large = extend(small, min(d, target) + slack)
        k = min(d, large.bits-slack)
    else:
        if block_rank < 1:
            raise ValueError("block_rank must be positive")
        k = block_rank
        large = extend(small, k+slack)
    ends = bucket_boundaries(matrix, small, k)
    def candidates():
        yield [1]*r
        for _ in range(40):
            yield [rng.randrange(large.order) for _ in range(r)]
        yield from product(range(large.order), repeat=r)
    for last in candidates():
        equations = packed_equations(matrix, ends, last, large)
        check = {}
        if all(add_binary(check, row) for row in equations):
            memory = binary_solve(equations, rhs)
            words = [(memory >> (j*large.bits)) & (large.order-1) for j in range(len(ends))]
            return Completion(small, large, hash_columns, r, first, list(last), ends, words)
    raise AssertionError("No full binary packing found")
