import itertools
from pathlib import Path
p=Path('CNFMoreOrbitPairHole.lean')
existing=p.read_text().split('set_option maxHeartbeats 0')[0]
out=existing.splitlines()
cases={}
for a,b in [(0,0),(0,1),(1,0),(1,1)]:
    pair=[0,1]; hole=([0] if a else [])+([1] if b else [])+list(range(2,6-a-b))
    cases[f'inside_{a}{b}']=[pair,hole]
for a,b in [(0,0),(0,1),(1,0),(1,1),(1,2)]:
    pair=[1,2];hole=([0] if a else [])+list(range(1,1+b))+list(range(3,7-a-b))
    cases[f'outside_{a}{b}']=[pair,hole]
def n(k):return 'n11_e1_pair_hole_'+k
out+=['set_option maxHeartbeats 0','set_option maxRecDepth 10000','','/-- Arbitrary marked point, two-element loss support and four-element hole. -/','theorem no_arbitrary_pair_hole (a b c d m i j : Fin 11) (hnd : ([a,b,c,d] : List (Fin 11)).Nodup) (hij : i ≠ j)']
for k in cases:out += [f'    (p_{k} : List Step) (h_{k} : checkProof {n(k)}.cnf p_{k} = true)']
out+=['    (pin pout : List Step)',
'    (hin : checkProof n11_e1_pair_core_inside.cnf pin = true)',
'    (hout : checkProof n11_e1_pair_core_outside.cnf pout = true)',
'    (fs : List (Family 11)) (hlen : fs.length = 5)','    (hc : ∀ f ∈ fs, Intersecting f)','    (hd : ∀ s : FourSet 11, clippedDemand [(m,1)] [[i,j],[a,b,c,d]] s ≤ incidence fs s) : False := by']
def emit(i,s):out.append(' '*i+s)
def leaf(k,r,v):
    hole=list('abcd');m,i,j=[v[x] for x in 'mij']
    if i==j:emit(k,'contradiction');return
    if m not in hole and i in hole and j in hole:
        emit(k,f'apply no_arbitrary_pair_core {m} {i} {j} hij pin pout hin hout fs hlen hc')
        emit(k,'intro s')
        emit(k,f'have hh := pair_hole_redundant {m} {i} {j} [a,b,c,d] hnd (by rfl) (by simp_all <;> grind) (by simp) (by simp) s')
        emit(k,'rw [← hh]')
        emit(k,'exact hd s')
        return
    for case,(cp,ch) in cases.items():
        count=1+max(cp+ch)
        if count!=len(r):continue
        others=[x for x in r if x!=m]
        for q in itertools.permutations(others):
            vals=[m]+list(q)
            if {vals[x] for x in cp}!={i,j} or {vals[x] for x in ch}!=set(hole):continue
            emit(k,f"obtain ⟨p,hp⟩ := extend_points ({list(range(count))} : List (Fin 11)) [{','.join(vals)}] (by rfl) (by decide) (by simp_all <;> grind)")
            hh=','.join('hh'+str(x) for x in range(count))
            emit(k,f"obtain ⟨{hh}⟩ : "+' ∧ '.join(f'p.f {x} = {val}' for x,val in enumerate(vals))+" := by simpa using hp")
            emit(k,f"apply no_relabelled_cover {n(case)} p p_{case} h_{case} fs hlen hc")
            emit(k,'intro s')
            emit(k,f"simpa [{n(case)},mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,{hh},Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s")
            return
    raise RuntimeError((r,v))
def add(k,r,v,todo):
    if not todo:return leaf(k,r,v)
    x,*rest=todo
    def branch(k,t):
        if t==len(r):add(k,r+[x],dict(v,**{x:x}),rest);return
        y=r[t];emit(k,f'by_cases h_{x}_{y} : {x} = {y}');emit(k,f'· subst {x}')
        add(k+2,r,dict(v,**{x:y}),rest)
        prev=len(out);branch(k+2,t+1);out[prev]=' '*k+'· '+out[prev].lstrip()
    branch(k,0)
add(2,list('abcd'),dict(zip('abcd','abcd')),list('mij'))
out+=['','#print axioms pair_hole_redundant','#print axioms no_arbitrary_pair_hole','end StahlCNFMore']
p.write_text('\n'.join(out)+'\n')
