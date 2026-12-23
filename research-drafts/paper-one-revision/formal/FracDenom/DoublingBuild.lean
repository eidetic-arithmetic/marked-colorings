/-
Disjoint pairs use different groups. A mixed pair carries the given coloring.
-/
import FracDenom.DoublingAssign

open Finset SimpleGraph
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t d : ℕ} {Ω V : Type} {G : SimpleGraph V} {x y : V}
variable {Z e f : Finset (Letters c)} {a b i : Letters c} {o : Ω}
variable {l : Ω → Label c}
variable {hc : 3 ≤ c} {z : Tri c} {A : Letters c → Finset Ω}
variable {B : V → Option (Tri c) → Letters c → Finset Ω}

theorem disjoint_union_of (A D : Letters c → Finset Ω)
    (w : ∀ i ∈ e, ∀ j ∈ f, Disjoint (A i) (D j)) :
    Disjoint (e.biUnion A) (f.biUnion D) := by
  apply Finset.disjoint_left.mpr
  intro o a b
  obtain ⟨i,u,v⟩ := mem_biUnion.mp a
  obtain ⟨j,l,r⟩ := mem_biUnion.mp b
  exact Finset.disjoint_left.mp (w i u j l) v r

theorem Groups.ne (p : Groups univ k A) (n : i ≠ a) : Disjoint (A i) (A a) :=
  p.apart (mem_univ _) (mem_univ _) n

theorem Groups.pairs (p : Groups univ k A) (d : Disjoint e f) :
    Disjoint (e.biUnion A) (f.biUnion A) :=
  disjoint_union_of A A fun _ u _ v =>
    p.ne (fun h => Finset.disjoint_left.mp d u (h.symm ▸ v))

variable {u v : Place c}

theorem Plan.inside (p : Plan hc G k A B) (d : Inside u v) (x : V) :
    Disjoint (u.2.val.biUnion (B x u.1)) (v.2.val.biUnion (B x v.1)) := by
  rcases d with ⟨w,h|⟨z,h,r,s⟩|⟨z,h,r,s⟩⟩
  · rw [h]; exact (p.groups x _).pairs w
  · rw [h,s,p.same,biUnion_congr rfl (show ∀ i ∈ u.2.val, B x (some z) i = A i
      from fun i hi => p.agree x z i (r hi))]
    exact p.base.pairs w
  rw [h,s,p.same,biUnion_congr rfl (show ∀ i ∈ v.2.val, B x (some z) i = A i
    from fun i hi => p.agree x z i (r hi))]
  exact p.base.pairs w

theorem Plan.across (p : Plan hc G k A B) (w : G.Adj x y) (d : Across hc u v) :
    Disjoint (u.2.val.biUnion (B x u.1)) (v.2.val.biUnion (B y v.1)) := by
  rcases d with ⟨u,v,d⟩|⟨z,h,j,a,l,b,r,n,e,f⟩
  · rw [u,v,p.same,p.same]; exact p.base.pairs d
  rw [h,j,e,f]
  apply disjoint_union_of
  intro i hi t ht
  simp only [mem_insert,mem_singleton] at hi ht
  rcases hi with rfl|rfl <;> rcases ht with rfl|rfl
  · rw [p.agree _ _ _ l,p.agree _ _ _ r]; exact p.base.ne n
  · rw [p.agree _ _ _ l,← p.agree y z _ l]
    exact (p.groups y _).ne (fun d => extra_out hc z (d ▸ l))
  · rw [p.agree _ _ _ r,← p.agree x z _ r]
    exact (p.groups x _).ne (fun d => extra_out hc z (d.symm ▸ r))
  exact p.send w z

noncomputable def Plan.fold (p : Plan hc G k A B) : Fold (graph hc G) Ω (2*k) where
  colors x := x.2.2.val.biUnion (B x.1 x.2.1)
  size x := by rw [((p.groups x.1 x.2.1).piece _).total,x.2.2.property]
  separate := by
    rintro x y (⟨a,b⟩|⟨a,b⟩)
    · rw [a]; exact p.inside b _
    exact p.across a b

theorem lift (hc : 3 ≤ c) (h : HasFold G k ((2*c-3)*k+d)) :
    HasFold (graph hc G) (2*k) (c*(2*k)+d) := by
  obtain ⟨A,B,p⟩ := plan hc (Fintype.card_fin (2*c*k+d)) h
  exact ⟨_,inferInstance,by rw [Fintype.card_fin]; ring,⟨p.fold⟩⟩

end FracDenom.Doubling
