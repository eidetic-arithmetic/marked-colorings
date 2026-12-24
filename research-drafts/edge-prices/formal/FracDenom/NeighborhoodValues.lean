/-
The unjoined value and the complete sequence after imposing the edge.
-/
import FracDenom.NeighborhoodTest
import FracDenom.HalfValue

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable [Fintype I]

theorem unjoined (k : Proper K ρ) :
    HasFold (graph K ρ) s n ↔ (Fintype.card I+1)*s ≤ n := by
  classical
  constructor
  · rintro ⟨Ω,i,rfl,⟨f⟩⟩
    exact (necessary f).floor
  intro h
  have l : s ≤ #(univ : Finset (Fin n)) := by
    rw [Nat.succ_mul] at h
    simpa using (show s ≤ n by omega)
  obtain ⟨A,_,e⟩ := exists_subset_card_eq l
  obtain ⟨f,_,_⟩ := sufficient k e e (Budget.trivial (by simpa using h))
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨f⟩⟩

theorem value [Fintype W] [DecidableEq W] [DecidableEq I] (k : Proper K ρ) :
    fracChromaticNumber (graph K ρ) = Fintype.card I+1 := by
  simpa using Halves.fractional (G := graph K ρ) (q := 1) (p := Fintype.card I+1)
    (by decide) (fun _ _ => by rw [one_mul,unjoined k])

lemma disjoint_marks (u : 2*s ≤ n) :
    ∃ A B : Finset (Fin n), #A = s ∧ #B = s ∧ Disjoint A B := by
  have v : s ≤ #(univ : Finset (Fin n)) := by simpa using (show s ≤ n by omega)
  obtain ⟨A,_,e⟩ := exists_subset_card_eq v
  have w : s ≤ #(univ \ A) := by
    rw [card_sdiff_of_subset (subset_univ _),e,card_univ,Fintype.card_fin]
    omega
  obtain ⟨B,r,k⟩ := exists_subset_card_eq w
  exact ⟨A,B,e,k,(sdiff_disjoint.mono r Subset.rfl).symm⟩

theorem joined [Nonempty I] [Fintype W] (k : Proper K ρ) :
    HasFold (graph K ρ ⊔ edge a b) s n ↔ Budget K ρ s s n := by
  classical
  constructor
  · rintro ⟨Ω,i,rfl,⟨f⟩⟩
    let g : Fold (graph K ρ) Ω s := f.pull id (fun _ _ h => Or.inl h)
    have l : Disjoint (g.colors a) (g.colors b) :=
      f.separate (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩))
    have p := necessary g
    rwa [sdiff_eq_self_of_disjoint l,g.size] at p
  intro h
  have u : 2*s ≤ n := (Nat.mul_le_mul_right s
    (show 2 ≤ Fintype.card I+1 from Nat.succ_le_succ Fintype.card_pos)).trans h.floor
  obtain ⟨A,B,e,w,l⟩ := disjoint_marks u
  obtain ⟨f,r,t⟩ := sufficient k e w (by
    rwa [sdiff_eq_self_of_disjoint l,e,Fintype.card_fin])
  refine ⟨_,inferInstance,Fintype.card_fin _,⟨f.join (f.joint_zero.mpr ?_)⟩⟩
  rwa [r,t]

end FracDenom.Neighborhood
