import CNFMore

namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP StahlOneMark

/-- Each entry in losses is a support whose containment deletes one
    incidence. Repeated supports count with multiplicity; Nat subtraction
    clips at zero. A hole is the corresponding four-element support. -/
def clippedDemand (marks : List (Fin 11 × Nat))
    (losses : List (List (Fin 11))) (s : FourSet 11) : Nat :=
  1 + (marks.map (fun (p,w) => if s.val p then w else 0)).sum -
    losses.countP (fun support => support.all s.val)

structure CanonicalCase where
  b : Nat
  positive_b : 0 < b
  marks : List (Fin 11 × Nat)
  losses : List (List (Fin 11))
  exception : Option Nat
  i : Nat
  j : Nat
  u : Nat
  v : Nat
  s : FourSet 11
  t : FourSet 11
  hi : vertices[i]? = some s
  hj : vertices[j]? = some t
  hs : clippedDemand marks losses s = u
  ht : clippedDemand marks losses t = v
  dis : Disjoint s t

def CanonicalCase.dem (c : CanonicalCase) : FourSet 11 → Nat :=
  clippedDemand c.marks c.losses

def CanonicalCase.cnf (c : CanonicalCase) : Formula :=
  formula c.b vertices c.dem c.i c.j c.u c.v c.exception

theorem no_canonical_cover (c : CanonicalCase) (proof : List Step)
    (hr : checkProof c.cnf proof = true) (fs : List (Family 11))
    (hlen : fs.length = c.b) (hc : ∀ f ∈ fs, Intersecting f)
    (hd : ∀ s : FourSet 11, c.dem s ≤ incidence fs s) : False := by
  apply no_cover_of_formula proof fs vertices c.dem c.i c.j c.u c.v c.exception
    c.s c.t c.hi c.hj c.hs c.ht c.dis
  · rw [hlen]
    exact c.positive_b
  · exact hc
  · intro s _
    exact hd s
  · rw [hlen]
    exact hr

#print axioms no_canonical_cover
end StahlCNFMore
