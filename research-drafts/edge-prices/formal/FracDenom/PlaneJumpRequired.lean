/-
Every projection above eleven thirds contains all essential edges and one center edge.
-/
import FracDenom.PlaneJumpInterpolation
import FracDenom.PlaneJumpEdgeLists
import FracDenom.PlaneJumpHoles

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


theorem four (h : Ends G a b F) (k : Independent G a b) : Block G a b 4 := by
  obtain ⟨f,p⟩ := project h k
  exact use_test p (fun _ t _ => t) all_lists

lemma two (p : Projection G a b f) (h : ∀ v, ¬ (G.Adj a v ∧ G.Adj b v)) :
    Block G a b 2 :=
  use_outside p (one_out 7 (by simp)) (fun v t => h v
    (p.common v (Or.inl (by simpa using t))))

theorem required (p : Projection G a b f) (u : ¬ Block G a b 3) :
    (∀ e ∈ essential, Present (G ⊔ edge a b) f e) ∧
      (Present (G ⊔ edge a b) f (2,7) ∨ Present (G ⊔ edge a b) f (2,8)) := by
  have i : f a = 0 := (p.first a).mpr rfl
  have j : f b = 1 := (p.second b).mpr rfl
  have ne : a ≠ b := by intro h; rw [h,j] at i; contradiction
  constructor
  · intro e t
    rcases List.mem_cons.mp t with rfl|v
    · exact ⟨a,b,i,j,Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)⟩
    by_contra l
    apply u
    exact use_without p (one_deleted e v) (by simpa using l)
  by_contra! h
  apply u
  exact use_without p both_deleted (by simpa using h)

theorem project_onto (p : Projection G a b f) (u : ¬ Block G a b 3) :
    Function.Surjective f := by
  have e : ∀ i, ∃ v ∈ essential, v.1 = i ∨ v.2 = i := by decide +kernel
  intro i
  obtain ⟨v,h,t⟩ := e i
  obtain ⟨x,y,c,d,_⟩ := (required p u).1 v h
  rcases t with t|t
  · exact ⟨x,c.trans t⟩
  exact ⟨y,d.trans t⟩

theorem nine_needed [Fintype V] (h : Ends G a b F) (k : Independent G a b)
    (u : ¬ Block G a b 3) : 9 ≤ Fintype.card V := by
  obtain ⟨_,p⟩ := project h k
  simpa using Fintype.card_le_of_surjective _ (project_onto p u)

end FracDenom.PlaneJump
