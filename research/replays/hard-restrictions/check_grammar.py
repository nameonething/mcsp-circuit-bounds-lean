"""Check nonwrapping field factors, equality queries and the grammar boundary witness."""

from itertools import product


def times_x(x, modulus, degree):
    x <<= 1
    return x ^ modulus if x >> degree else x


def primitive_cycle(degree):
    size = (1 << degree) - 1
    for modulus in range((1 << degree)+1, (2 << degree), 2):
        seen, powers = set(), []
        state = 1
        while state and state not in seen:
            seen.add(state)
            powers.append(state)
            state = times_x(state, modulus, degree)
        if len(powers) == size and state == 1:
            return modulus, powers
    raise AssertionError('Missing primitive cycle')


def test_word(m):
    modulus, states = primitive_cycle(m)
    word = ''.join(str(s & 1) for s in states)
    n = len(word)
    windows = [(word+word)[i:i+m] for i in range(n)]
    assert len(set(windows)) == n
    assert len({word[i:i+m] for i in range(n-m+1)}) == n-m+1
    exact = 0
    for i, j in product(range(n+1), repeat=2):
        if m <= 6:
            lengths = range(n+1)
        else:
            lengths = {0, 1, m-1, m, m+1, max(0,n-max(i,j)-1), n-max(i,j), min(n,n-max(i,j)+1), n}
        for length in lengths:
            valid = i < n and j < n and i+length <= n and j+length <= n
            expected = valid and word[i:i+length] == word[j:j+length]
            computed = valid and (i == j if length >= m else windows[i][:length] == windows[j][:length])
            assert computed == expected
            exact += 1
    return modulus, len(set(windows)), exact


def test_boundary(rules):
    expanded = {'0':'0', '1':'1'}
    for name, rhs in rules:
        expanded[name] = ''.join(expanded[child] for child in rhs)
    word = expanded[rules[-1][0]]
    size = sum(len(rhs) for _, rhs in rules)
    certificates = 0
    for m in range(2, min(15, len(word))+1):
        factors = {word[i:i+m] for i in range(len(word)-m+1)}
        seen = set()
        for name, rhs in rules:
            boundary = 0
            for child in rhs[:-1]:
                boundary += len(expanded[child])
                for offset in range(1,m):
                    start = boundary-offset
                    if start >= 0 and start+m <= len(expanded[name]):
                        seen.add(expanded[name][start:start+m])
        assert factors <= seen and len(factors) <= size*(m-1)
        certificates += len(factors)
    return certificates


if __name__ == '__main__':
    total = 0
    for m in range(2, 9):
        modulus, windows, cases = test_word(m)
        total += cases
        print(f'm={m}, primitive modulus {modulus}, {windows} different cyclic windows, {cases} interval answers verified.')
    grammars = [[('A','01'),('B','1A0'),('C','ABBAA'),('S','CCABC')],
                [('A','10'),('B','AA'),('C','BB'),('S','CCCA')],
                [('A','0'),('B','1'),('C','ABBA'),('D','CB'),('S','DCABB')]]
    witnesses = sum(test_boundary(g) for g in grammars)
    print(f'{total} total finite substring tests and {witnesses} factor/length witnesses reconstructed from grammar boundaries.')
