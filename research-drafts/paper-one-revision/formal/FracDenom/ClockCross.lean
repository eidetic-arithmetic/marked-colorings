/-
Two nonconstant cross-independent rows together occupy at most 2m values. Equality determines either row from the other.
-/
import FracDenom.ClockRotate

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
variable {u b : Site m}
variable {S T : Finset (Site m)}

theorem propagate {α : Type} (F : Site m → α) (e : ∀ i, F i = F (i+1))
    (i j : Site m) : F i = F j := by
  have ht (k : ℕ) : F i = F (i+k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,← add_assoc,← e,← ih]
  simpa using ht (j-i).val

theorem twice_add (i : Site m) : i+(m:Site m)+m+1 = i := by
  linear_combination twice m

def Ban (S T : Finset (Site m)) := ∀ x ∈ S, ∀ y ∈ T, ¬ Near x y
def Split (S : Finset (Site m)) := S.Nonempty ∧ ∃ y, y ∉ S

theorem Ban.symm (a : Ban S T) : Ban T S := fun _ hx _ hy e => a _ hy _ hx e.symm

theorem Ban.bound (a : Ban S T) (v : Split S) : S.card + T.card ≤ 2*m := by
  have he : Fintype.card (Site m) = 2*m+1 := ZMod.card _
  have hh (p : Equiv.Perm (Site m)) (hp : ∀ x, Near x (p x)) :
      S.map p.toEmbedding ⊆ Tᶜ := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_compl.mpr fun hu => a _ hx _ hu (hp x)
  let p := Equiv.addRight (m:Site m)
  let q := Equiv.subRight (m:Site m)
  by_contra! hn
  have hl := (show (S.map p.toEmbedding).card ≥ (Tᶜ).card from by
    rw [card_map,card_compl,he]; omega)
  have ht := eq_of_subset_of_card_le (hh p (fun _ => Or.inl rfl)) hl
  have hu := eq_of_subset_of_card_le (hh q (fun x => Or.inr (sub_add_cancel x (m:Site m)).symm))
    (by rw [card_map,card_compl,he]; omega)
  have hm (x : Site m) : x ∈ S ↔ x+1 ∈ S := by
    have hf (j : Site m) : j ∈ S ↔ j-1 ∈ S := by
      have hv : p j = q (j-1) := by
        change j+m = j-1-m
        linear_combination twice m
      rw [← mem_map' p.toEmbedding,ht,Equiv.coe_toEmbedding,hv,← hu]
      exact mem_map' q.toEmbedding
    simpa using (hf (x+1)).symm
  obtain ⟨⟨x,hx⟩,y,hy⟩ := v
  exact hy ((propagate (fun i => i ∈ S) (fun i => propext (hm i)) x y).mp hx)

theorem Ban.unique {U : Finset (Site m)} (a : Ban S T) (b : Ban S U)
    (v : Split S) (ht : S.card + T.card = 2*m) (hu : S.card + U.card = 2*m) :
    T = U := by
  have hc : Ban S (T ∪ U) := by
    intro x hx y hy
    exact (mem_union.mp hy).elim (a _ hx _) (b _ hx _)
  have := hc.bound v
  exact (eq_of_subset_of_card_le (subset_union_left (s₁ := T) (s₂ := U)) (by omega)).trans
    (eq_of_subset_of_card_le subset_union_right (by omega)).symm

end FracDenom.OddPal
