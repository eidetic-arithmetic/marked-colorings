/-
A three-letter test with two fixed bins at each position.
-/
import FracDenom.PentagonCoupling

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}

def Proper (B : Site → ListAt a) :=
  ∀ i, Disjoint (B i).val (B (i+2)).val

def bins (a : ℕ) (i : Site) : Finset (Site × Fin a) :=
  {i,i-1} ×ˢ univ

def patch (e : Slot a ≃ Name a) (i : Site) (c : Color) : ListAt a :=
  ⟨(insert (.inl c) ((bins a i).map ⟨.inr, Sum.inr_injective⟩)).map e.toEmbedding,by
    rw [card_map,card_insert_of_notMem,card_map,bins,card_product,card_pair,card_univ,
      Fintype.card_fin]
    · rfl
    · exact (show ∀ i : Site, i ≠ i-1 by decide +kernel) i
    · simp⟩

theorem active (e : Slot a ≃ Name a) (i : Site) (c d : Color) :
    e (.inl d) ∈ (patch e i c).val ↔ d = c := by
  simp [patch]

theorem bin (e : Slot a ≃ Name a) (i : Site) (c : Color) (u : Site × Fin a) :
    e (.inr u) ∈ (patch e i c).val ↔ sees (u.1,true) i := by
  have hv : i = u.1+1 ↔ u.1 = i-1 := by rw [eq_sub_iff_add_eq]; exact eq_comm
  simp [patch,bins,sees,hv,eq_comm]

theorem misses : ∀ t : State, ∀ i, sees t i → ¬sees t (i+2) := by decide +kernel

theorem patch_disjoint (e : Slot a ≃ Name a) (i : Site) (h : c ≠ d) :
    Disjoint (patch e i c).val (patch e (i+2) d).val := by
  rw [Finset.disjoint_left]
  intro x
  obtain ⟨b|u,rfl⟩ := e.surjective x
  · rw [active,active]
    exact fun h₁ h₂ => h (h₁.symm.trans h₂)
  rw [bin,bin]; exact misses _ _

end FracDenom.Pentagon
