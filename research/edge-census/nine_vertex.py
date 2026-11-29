"""Generate and independently verify the nine-vertex counterexample shortlist."""
import csv
from collections import Counter, defaultdict, deque
from itertools import combinations, product
import json
from pathlib import Path

from census import canonical, extend, girth, graphs
from verify_census import adjacency, connected, isomorphic, short_cycle

N = 9
ROOT = Path(__file__).resolve().parent


def edge_list(graph):
    return [(u, v) for u, v in combinations(range(len(graph)), 2) if graph[u] >> v & 1]


def cover_number(edges):
    masks = [(1 << u) | (1 << v) for u, v in edges]
    return min(s.bit_count() for s in range(1 << N) if all(s & mask for mask in masks))


def long_threads(graph, shortest):
    if shortest < 7:
        return False
    hubs = {v for v in range(N) if graph[v].bit_count() >= 3}
    for v in hubs:
        seen = {v}
        queue = deque([(v, 0)])
        while queue:
            u, dist = queue.popleft()
            if u != v and u in hubs:
                return False
            if dist < 6:
                for w in range(N):
                    if graph[u] >> w & 1 and w not in seen:
                        seen.add(w)
                        queue.append((w, dist + 1))
    return True


def remove_vertex(graph, vertex):
    remaining = [u for u in range(len(graph)) if u != vertex]
    return tuple(sum(1 << j for j,v in enumerate(remaining) if graph[u] >> v & 1)
                 for u in remaining)


def classify(graph, case_ids):
    edges = edge_list(graph)
    shortest = girth(graph, edges)
    cover = cover_number(edges)
    reason, leaf, child = 'search', '', ''
    if long_threads(graph, shortest):
        reason = 'long threads'
    else:
        for v, neighbors in enumerate(graph):
            if neighbors.bit_count() == 1 and cover_number([e for e in edges if v not in e]) == cover:
                reason, leaf = 'delete leaf', v
                reduced = canonical(remove_vertex(graph, v))
                if shortest in (5, 6):
                    child = 'case ' + str(case_ids[reduced])
                else:
                    assert shortest >= 7 and sum(w.bit_count() >= 3 for w in reduced) <= 1
                    child = 'eight-vertex long threads'
                break
    return dict(girth=shortest, edges=len(edges), cover=cover, cover_circuit=len(edges)+cover-1,
                witness_budget=len(edges)+cover-2, status=reason, leaf=leaf, after_deletion=child,
                edge_list=' '.join(f'{u}-{v}' for u, v in edges))


def verify(reps):
    # Start at a shortest cycle, then try every edge among the remaining vertices
    # and every permitted attachment to the cycle. Each survivor must match
    # exactly one representative, and each representative must be seen.
    by_signature = defaultdict(list)
    for idx, graph in enumerate(reps):
        adj = adjacency(N, edge_list(graph))
        by_signature[tuple(sorted(map(len, adj)))].append((idx, adj))
    seen = set()
    count = 0
    for g in range(5, N+1):
        cycle = [(v, (v+1) % g) for v in range(g)]
        outside = range(g, N)
        pairs = list(combinations(outside, 2))
        for pins in product(range(-1, g), repeat=N-g):
            fixed = cycle + [(u, v) for u, v in zip(outside, pins) if v >= 0]
            for mask in range(1 << len(pairs)):
                edges = fixed + [e for j, e in enumerate(pairs) if mask >> j & 1]
                adj = adjacency(N, edges)
                if not connected(adj) or short_cycle(adj, g):
                    continue
                signature = tuple(sorted(map(len, adj)))
                hits = [i for i, candidate in by_signature[signature] if isomorphic(adj, candidate)]
                assert len(hits) == 1, (g, edges, hits)
                seen.add(hits[0])
                count += 1
    assert seen == set(range(len(reps)))
    return count


def main():
    parents = (graph for graph in graphs() if len(graph) == N-1)
    reps = sorted({child for graph in parents for child in extend(graph) if sum(v.bit_count() for v in child) >= 2*N})
    case_ids = {}
    for i, case in enumerate(json.loads((ROOT / 'cases.json').read_text())):
        if case['n'] == N-1:
            adj = adjacency(N-1, case['edges'])
            case_ids[canonical(tuple(sum(1 << v for v in nbr) for nbr in adj))] = i
    rows = [classify(graph, case_ids) for graph in reps]
    for name, use in [('nine-vertex.csv', rows), ('nine-vertex-targets.csv', [r for r in rows if r['status'] == 'search'])]:
        with (ROOT / name).open('w', newline='') as f:
            out = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
            out.writeheader()
            out.writerows(sorted(use, key=lambda r: (r['witness_budget'], r['girth'], r['edge_list'])))
    count = verify(reps)
    print(f'{len(reps)} connected cyclic classes matched {count} labelled shortest-cycle extensions.')
    print(dict(Counter(r['status'] for r in rows)))
    print('Shortlist by gate budget:', sorted(Counter(r['witness_budget'] for r in rows if r['status']=='search').items()))


if __name__ == '__main__':
    main()
