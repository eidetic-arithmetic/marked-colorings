/-
Removing excess demands and identifying every attainable pair of named lists.
-/
import FracDenom.NeighborhoodReserve

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable [DecidableEq Ω] {A B C R : Finset Ω} {X Y : I → Finset Ω}
variable (f : Fold (graph K ρ) Ω s)
variable [Fintype I] [Fintype Ω]

theorem necessary :
    Budget K ρ s #(f.colors a \ f.colors b) (Fintype.card Ω) := by
  have e := expense f
  have h := room f
  have l : #(f.colors a \ f.colors b) + s ≤ #(topSet f) := by
    have e := card_sdiff_add_card (f.colors a) (f.colors b)
    rw [f.size] at e
    rw [e]
    exact card_le_card subset_union_left
  obtain ⟨t,p,q⟩ := choose_sizes (t := need f)
    (min_le_left _ (#(f.colors a \ f.colors b)/2))
  refine ⟨t,#(pool f),by omega,(demand f).decrease (fun w => p (ρ w)),?_⟩
  rw [Nat.succ_mul]
  omega

theorem exact_test (k : Proper K ρ) (ha : #A = s) (hb : #B = s) :
    PairSets (graph K ρ) a b s A B ↔ Budget K ρ s #(A \ B) (Fintype.card Ω) := by
  refine ⟨?_,sufficient k ha hb⟩
  rintro ⟨g,rfl,rfl⟩
  exact necessary g

lemma Budget.floor (h : Budget K ρ s d n) : (Fintype.card I+1)*s ≤ n := by
  obtain ⟨_,_,p,_,q⟩ := h
  omega

lemma Budget.trivial (h : (Fintype.card I+1)*s + d ≤ n) :
    Budget K ρ s d n := by
  refine ⟨fun _ => 0,0,by simp,⟨Empty,inferInstance,fun _ => ∅,by simp,by simp,by simp⟩,?_⟩
  simpa using h

end FracDenom.Neighborhood
