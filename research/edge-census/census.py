"""Enumerate connected graphs of girth at least five up to eight vertices."""
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter, deque
import json
from pathlib import Path

@lru_cache(None)
def canonical(adj):
    colors=[v.bit_count() for v in adj]
    while True:
        sig=[(colors[i],tuple(sorted(colors[j] for j in range(len(adj)) if m>>j&1))) for i,m in enumerate(adj)]
        ranks={s:i for i,s in enumerate(sorted(set(sig)))}
        nxt=[ranks[s] for s in sig]
        if len(set(colors))==len(set(nxt)):
            colors=nxt
            break
        colors=nxt
    groups=[[i for i,c in enumerate(colors) if c==k] for k in sorted(set(colors))]
    best=None
    for choice in product(*(permutations(g) for g in groups)):
        order=sum(choice,())
        code=tuple(sum(((adj[u]>>v)&1)<<j for j,v in enumerate(order)) for u in order)
        if best is None or code<best:best=code
    return best

def extend(adj):
    n=len(adj)
    far=[((1<<n)-1) ^ (1<<i|nbr|union(adj[j] for j in range(n) if nbr>>j&1)) for i,nbr in enumerate(adj)]
    for bits in range(1,1<<n):
        pins=[i for i in range(n) if bits>>i&1]
        if all((bits & ~(far[i]|(1<<i)))==0 for i in pins):
            yield canonical(tuple((a | ((bits>>i&1)<<n)) for i,a in enumerate(adj))+(bits,))

def union(xs):
    a=0
    for x in xs:a|=x
    return a

def girth(adj,edges):
    bound=len(adj)+1
    for a,b in edges:
        q=deque([(a,0)])
        visits={a}
        while q:
            u,d=q.popleft()
            if u==b:
                bound=min(bound,d+1)
                break
            for v in range(len(adj)):
                if adj[u]>>v&1 and not (u==a and v==b) and v not in visits:
                    visits.add(v);q.append((v,d+1))
    return bound

def graphs():
    layer={(0,)}
    for n in range(1,9):
        for adj in sorted(layer):
            yield adj
        if n<8:
            layer={y for x in layer for y in extend(x)}

def cases():
    for adj in graphs():
        n=len(adj)
        es=[(i,j) for i,j in combinations(range(n),2) if adj[i]>>j&1]
        if len(es)<n:continue
        g=girth(adj,es)
        if g not in (5,6):continue
        covers=[s for s in range(1<<n) if all(s&((1<<i)|(1<<j)) for i,j in es)]
        tau=min(s.bit_count() for s in covers)
        yield dict(n=n,edges=es,girth=g,cover=tau,prediction=len(es)+tau-1)

if __name__=='__main__':
    rows=list(cases())
    print('Connected isomorphism classes by (vertices, girth):',sorted(Counter((r['n'],r['girth']) for r in rows).items()))
    out=Path(__file__).parent/'cases.json'
    out.write_text(json.dumps(rows,indent=1)+'\n')
