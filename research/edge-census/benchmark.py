"""Exact fan-in-two synthesis on the six-cycle with two adjacent leaves."""
from functools import lru_cache
from itertools import combinations

EDGES = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (1, 7)]
ROWS = range(256)
ALL = (1 << 256) - 1
INPUTS = tuple(sum(1 << r for r in ROWS if r & (1 << i)) for i in range(8))
TARGET = sum(1 << r for r in ROWS if any(r & (1 << a) and r & (1 << b) for a, b in EDGES))
WITNESS = [
    ('or',5,1), ('or',8,6), ('and',0,9), ('or',2,7), ('and',1,11),
    ('or',2,4), ('and',3,13), ('and',5,4), ('or',10,12), ('or',14,15), ('or',16,17)
]

@lru_cache(maxsize=30000)
def mixed_classes(bank):
    """Return collisions on the remaining wires that the new wire must split."""
    blocks = [ALL]
    for w in bank:
        following = []
        for block in blocks:
            if block & w:
                following.append(block & w)
            if block & ~w:
                following.append(block & ~w)
        blocks = following
    return [(block & TARGET, block & ~TARGET) for block in blocks if block & TARGET and block & ~TARGET]

@lru_cache(None)
def feasible(bank, budget):
    if TARGET in bank:
        return True
    if budget == 0 or len(bank) > budget + 1:
        return False
    for i, j in combinations(range(len(bank)), 2):
        a, b = bank[i], bank[j]
        others = tuple(w for k,w in enumerate(bank) if k not in (i,j))
        for keep in [(), (a,), (b,), (a,b)]:
            remaining = tuple(sorted(others + keep))
            if len(remaining) + 1 > budget:
                continue
            classes = mixed_classes(remaining)
            for w in (a & b, a | b, a & ~b, b & ~a):
                if not w or w in bank:
                    continue
                if any((yes & w and no & w) or (yes & ~w and no & ~w) for yes,no in classes):
                    continue
                if feasible(tuple(sorted(remaining + (w,))), budget - 1):
                    return True
    return False

def main():
    bank = list(INPUTS)
    for op,a,b in WITNESS:
        bank.append(bank[a] & bank[b] if op == 'and' else bank[a] | bank[b])
    assert bank[-1] == TARGET
    covers = [s for s in ROWS if all(s & ((1 << a) | (1 << b)) for a,b in EDGES)]
    assert min(s.bit_count() for s in covers) == 4
    assert all(any(((TARGET >> r) ^ (TARGET >> (r ^ (1 << i)))) & 1 for r in ROWS) for i in range(8))
    print('11-gate circuit verified on 256 assignments; minimum vertex cover = 4.', flush=True)
    ans = feasible(tuple(sorted(INPUTS)), 10)
    print('Feasible with 10 gates and free complements:', ans, 'states:', feasible.cache_info().misses, flush=True)
    if ans:
        raise SystemExit('Unexpected smaller circuit')
if __name__ == '__main__':
    main()
