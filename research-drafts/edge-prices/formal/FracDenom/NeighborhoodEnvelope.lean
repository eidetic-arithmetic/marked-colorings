/-
Universal bounds for a fixed coloring of the common neighborhood.
-/
import FracDenom.NeighborhoodMap

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable {G : SimpleGraph V} {x y u v : V} {F : V → Option I}


variable [Fintype I]
variable {A B : Finset Ω}

theorem extend [DecidableEq Ω] [Fintype Ω] (h : Ends G x y F)
    (ha : #A = s) (hb : #B = s)
    (r : Budget (core G x y) (inherited h) s #(A \ B) (Fintype.card Ω)) :
    PairSets G x y s A B := by
  obtain ⟨g,p,q,_⟩ := hom h
  obtain ⟨f,i,j⟩ := sufficient h.proper_inherited ha hb r
  exact ⟨f.pull g (fun _ _ e => g.map_adj e),by change f.colors (g x) = A; rwa [p],
    by change f.colors (g y) = B; rwa [q]⟩

theorem edge_bound [Fintype V] [Nonempty I] (h : Ends G x y F)
    (r : Budget (core G x y) (inherited h) s s n) :
    HasFold (G ⊔ edge x y) s n := by
  classical
  have l : 2*s ≤ n := (Nat.mul_le_mul_right s
    (show 2 ≤ Fintype.card I+1 from Nat.succ_le_succ Fintype.card_pos)).trans r.floor
  obtain ⟨A,B,e,w,v⟩ := disjoint_marks l
  obtain ⟨f,p,q⟩ := extend h e w (by
    rwa [sdiff_eq_self_of_disjoint v,e,Fintype.card_fin])
  refine ⟨_,inferInstance,Fintype.card_fin _,⟨f.join (f.joint_zero.mpr ?_)⟩⟩
  rwa [p,q]

lemma level [Fintype W] (i : ℕ) (h : 2*Fintype.card I*i ≤ d)
    (l : (Fintype.card I+1)*s + d + foldPrice K i ≤ n + Fintype.card I*i) :
    Budget K ρ s d n := by
  refine ⟨fun _ => i,foldPrice K i,?_,constant.mpr (foldPrice.has K i),?_⟩
  · simpa [mul_assoc] using h
  simpa using l

end FracDenom.Neighborhood
