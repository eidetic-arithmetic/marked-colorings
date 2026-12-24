# DSATUR certificate, deterministic order; tree has an edge conflict at each leaf.
masks=[85,149,165,169,170,277,293,297,298,325,329,330,337,338,340,554,586,594,596,650,658,660,674,676,680]
adj=[{j for j,w in enumerate(masks) if not v&w} for v in masks]
nodes=leaves=0
def tree(p):
    global nodes, leaves
    nodes+=1
    for i,ci in p:
        for j,cj in p:
            if j in adj[i] and ci==cj:
                leaves+=1
                return f'.dead {i} {j} {ci}'
    un=[x for x in range(25) if x not in dict(p)]
    if not un: raise ValueError('coloring exists')
    v=max(un,key=lambda v:(len({c for i,c in p if i in adj[v]}),len(adj[v]),-v))
    return f'.branch {v} ('+ ') ('.join(tree([(v,c)]+p) for c in range(3))+')'
t=tree([(0,0),(4,1)])
import sys
print(f'{nodes} nodes, {leaves} leaves', file=sys.stderr)
print('def certificate : Tree := '+t)
