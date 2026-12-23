import itertools
p='CNFMoreOrbitExtra.lean'
cases={
"disjoint_inside": [[0,1],[2,3]], "disjoint_outside": [[1,2],[3,4]],
"equal_inside":[[0,1],[0,1]], "equal_outside":[[1,2],[1,2]],
"overlap_center":[[0,1],[0,2]], "overlap_leaf":[[0,1],[1,2]],
"overlap_outside":[[1,2],[1,3]]}
out=["import CNFMoreOrbit","namespace StahlCNFMore","open StahlFour StahlCNF StahlRUP","set_option maxHeartbeats 0","set_option maxRecDepth 10000",""]
def l(s):return '['+', '.join(map(str,s))+']'
def n(s):return "n11_e1_two_pair_loss_"+s
out += ["/-- All two-pair patterns, including multiplicity, relative to one marked point. -/","theorem no_arbitrary_two_pair_core (m a b c d : Fin 11) (hab : a ≠ b) (hcd : c ≠ d)"]
for k in cases:out.append(f"    (p_{k} : List Step) (h_{k} : checkProof {n(k)}.cnf p_{k} = true)")
out+=["    (fs : List (Family 11)) (hlen : fs.length = 5)","    (hc : ∀ f ∈ fs, Intersecting f)","    (hd : ∀ s : FourSet 11, clippedDemand [(m,1)] [[a,b],[c,d]] s ≤ incidence fs s) : False := by"]
def emit(indent,s):out.append(' '*indent+s)
def equiv(x):return sorted(tuple(sorted(y)) for y in x)
def leaf(i,rep,assign):
    pattern=[[assign[x] for x in ('a','b')],[assign[x] for x in ('c','d')]]
    if any(a==b for a,b in pattern):
        emit(i,'contradiction');return
    for k, arr in cases.items():
        count=1+max(sum(arr,[]))
        if count!=len(rep):continue
        for rest in itertools.permutations(rep[1:]):
            vals=[rep[0]]+list(rest)
            if equiv([[vals[x] for x in pair] for pair in arr]) != equiv(pattern):continue
            emit(i,f"obtain ⟨p,hp⟩ := extend_points ({l(range(count))} : List (Fin 11)) {l(vals)} (by rfl) (by decide) (by simp_all <;> grind)")
            emit(i,f"obtain ⟨{','.join('hh'+str(x) for x in range(count))}⟩ : "+' ∧ '.join(f'p.f {j} = {v}' for j,v in enumerate(vals))+" := by simpa using hp")
            emit(i,f"apply no_relabelled_cover {n(k)} p p_{k} h_{k} fs hlen hc")
            emit(i,"intro s")
            emit(i,f"simpa [{n(k)},mapMarks,mapLosses,clippedDemand,List.countP_cons,List.all_cons,"+','.join('hh'+str(x) for x in range(count))+",Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hd s")
            return
    raise ValueError(pattern)
def add(i,rep,assign,todo):
    if not todo:return leaf(i,rep,assign)
    v,*rest=todo
    def branch(j,k):
        if k==len(rep):
            add(j,rep+[v],dict(assign,**{v:v}),rest);return
        r=rep[k]
        emit(j,f"by_cases h_{v}_{r} : {v} = {r}")
        emit(j,f"· subst {v}")
        add(j+2,rep,dict(assign,**{v:r}),rest)
        branch(j,k+1) if False else None
        # Prefix the first line of the continuation as the other bullet.
        prev=len(out);branch(j+2,k+1)
        out[prev]=' '*j+'· '+out[prev].lstrip()
    branch(i,0)
add(2,['m'],{'m':'m'},list('abcd'))
out+=["","#print axioms no_arbitrary_two_pair_core","end StahlCNFMore"]
open(p,'w').write('\n'.join(out)+'\n')
