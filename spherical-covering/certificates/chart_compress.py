"""Generate relabelling witnesses for ChartCompressOrbit's exhaustive checker."""
from collections import Counter
from itertools import permutations
from pathlib import Path


# Pairs of single-digit vertices, in ChartEnvelope.Row.edges order. Neither
# this description nor the search is trusted by the Lean checker.
ROWS = {
    3: ('010101', '010102', '010203', '010212', '010223'),
    4: ('01010101', '01010112', '01010202', '01010212', '01010223',
        '01010213', '01010203', '02120313', '01021203', '01120334',
        '01020304', '01020334', '01012323', '01012324', '01023435'),
}


def words(n):
    if not n:
        yield ()
        return
    for tail in words(n - 1):
        first = max(tail, default=-1) + 1
        for x in (first, *range(first)):
            yield (x, *tail)


def edges(seq):
    return list(zip(seq[::2], seq[1::2]))


def pack(xs):
    return sum(x * 8**i for i, x in enumerate(xs))


def witness(k, w):
    s = Counter(w)
    for j, (a, b) in enumerate(edges(w)):
        if a == b or s[a] == s[b] == 1:
            return 16*j + 15
    for tag, row in enumerate(ROWS[k]):
        t = Counter(map(int, row))
        if sorted(t.values()) != sorted(s.values()):
            continue
        for v in permutations(range(len(t))):
            if any(s[i] != t[j] for i, j in enumerate(v)):
                continue
            left = edges(tuple(map(int, row)))
            sigma = []
            for a, b in edges(w):
                e = tuple(sorted((v[a], v[b])))
                if e not in left:
                    break
                i = left.index(e)
                sigma.append(i)
                left[i] = None
            else:
                return (pack(v) * 4096 + pack(sigma)) * 16 + tag
    raise ValueError(w)


def emit(k):
    ws = [witness(k, w) for w in words(2*k)]
    body = ',\n  '.join(', '.join(map(str, ws[i:i+18])) for i in range(0, len(ws), 18))
    return f'''private def ids{k} : List ℕ := [
  {body}]

theorem census{k} : ∃ zs, census t{k} zs = true :=
  ⟨ids{k}, by decide +kernel⟩
'''


if __name__ == '__main__':
    output = Path(__file__).resolve().parents[1] / 'ChartCompressWitness.lean'
    output.write_text('''module

public import ChartCompressOrbit

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost.Compress

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

''' + emit(3) + '\n' + emit(4) + '''
end SphericalCovering.ChartMiddle.Cost.Compress
''', encoding='utf-8')
