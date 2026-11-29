"""Verify the list independently by extending a labelled shortest cycle."""
import json
from itertools import combinations,product
from pathlib import Path

def adjacency(n,edges):
    adj=[set() for _ in range(n)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj

def connected(adj):
    seen={0}
    stack=[0]
    while stack:
        for other in adj[stack.pop()]-seen:
            seen.add(other);stack.append(other)
    return len(seen)==len(adj)

def short_cycle(adj,girth):
    for root in range(len(adj)):
        def visit(path):
            if len(path)>2 and root in adj[path[-1]]:
                return True
            if len(path)==girth-1:return False
            return any(visit(path+[v]) for v in adj[path[-1]] if v>root and v not in path)
        if visit([root]):return True
    return False

def isomorphic(a,b):
    if sorted(map(len,a))!=sorted(map(len,b)):return False
    order=sorted(range(len(a)),key=lambda u:-len(a[u]))
    def place(i,image):
        if i==len(order):return True
        u=order[i]
        for v in range(len(b)):
            if v in image or len(a[u])!=len(b[v]):continue
            if all((order[j] in a[u])==(w in b[v]) for j,w in enumerate(image)):
                if place(i+1,image+[v]):return True
        return False
    return place(0,[])

def run():
    cases=json.loads((Path(__file__).parent/'cases.json').read_text())
    known=[adjacency(c['n'],c['edges']) for c in cases]
    for c in cases:
        sizes=[s.bit_count() for s in range(1<<c['n'])
               if all(s&((1<<a)|(1<<b)) for a,b in c['edges'])]
        assert min(sizes)==c['cover']
        assert c['prediction']==len(c['edges'])+c['cover']-1
    observed=set();labeled=0
    for g in (5,6):
        for n in range(g,9):
            cycle=[(i,(i+1)%g) for i in range(g)]
            outside=list(range(g,n))
            pairs=list(combinations(outside,2))
            for neighbors in product(range(-1,g),repeat=n-g):
                attached=cycle+[(i,v) for i,v in zip(outside,neighbors) if v!=-1]
                for extra in range(1<<len(pairs)):
                    edges=attached+[edge for j,edge in enumerate(pairs) if extra>>j&1]
                    a=adjacency(n,edges)
                    if not connected(a) or short_cycle(a,g):continue
                    hits=[j for j,c in enumerate(cases) if c['girth']==g and c['n']==n and isomorphic(a,known[j])]
                    assert len(hits)==1,(n,g,edges,hits)
                    observed.update(hits);labeled+=1
    assert observed==set(range(len(cases)))
    print('Validated',len(observed),'isomorphism classes against',labeled,'labelled extensions of a fixed shortest cycle.')
if __name__=='__main__':run()
