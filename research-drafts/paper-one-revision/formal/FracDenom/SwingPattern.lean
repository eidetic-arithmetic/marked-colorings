/-
An arbitrary first period and an arbitrary repeating period,
subject to two omitted residues. Enlarging the period will
remove the apparent extra restriction.
-/
import FracDenom.SwingBase

open Finset
namespace FracDenom.Swing

variable {p r s : ℕ} {E A B : Set ℕ}

structure Pattern (p : ℕ) (E : Set ℕ) : Prop where
  pos : 0 < p
  away : ∀ s ∈ E, Away p (s%p)
  repeats : ∀ s, p ≤ s → (s ∈ E ↔ p+s%p ∈ E)

theorem Pattern.skip (h : Pattern p E) (hs : p ∣ s) : s ∉ E :=
  fun e => (h.away s e).pos.ne' (Nat.mod_eq_zero_of_dvd hs)

theorem Cost.union (ha : Cost (bill p A)) (hb : Cost (bill p B)) :
    Cost (bill p (A ∪ B)) := by
  convert ha.paste hb using 1
  funext s z
  simp only [bill,Set.mem_union,max_def]
  split_ifs <;> grind

theorem Cost.family {I : Type} (hp : 0 < p) (T : Finset I) (R : I → Set ℕ)
    (h : ∀ i ∈ T, Cost (bill p (R i))) : Cost (bill p (⋃ i ∈ T, R i)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    convert backdrop hp using 1
    funext s z
    simp [bill]
  | @insert i T hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (mem_insert_self ..)).union (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Pattern.cost (h : Pattern p E) : Cost (bill p E) := by
  classical
  let T := (range p).filter (· ∈ E)
  let U := (range p).filter (fun i => p+i ∈ E)
  have ht (i) (hi : i ∈ T) : Away p i := by
    obtain ⟨hl,he⟩ := mem_filter.mp hi
    simpa only [Nat.mod_eq_of_lt (mem_range.mp hl)] using h.away i he
  have hu (i) (hi : i ∈ U) : Away p i := by
    obtain ⟨hl,he⟩ := mem_filter.mp hi
    simpa only [Nat.add_mod_left,Nat.mod_eq_of_lt (mem_range.mp hl)] using h.away _ he
  have he : E = (⋃ i ∈ T, earlySet p i) ∪ (⋃ i ∈ U, late p i) := by
    ext s
    simp only [T,U,Set.mem_union,Set.mem_iUnion,mem_filter,mem_range,earlySet,late,
      Set.mem_ofPred_eq]
    by_cases hs : s < p
    · simp only [Nat.mod_eq_of_lt hs]
      grind
    · have hr := h.repeats s (by omega)
      have := Nat.mod_lt s h.pos
      grind
  rw [he]
  exact (Cost.family h.pos T _ (fun i hi => Cost.once (ht i hi))).union
    (Cost.family h.pos U _ (fun i hi => Cost.tail (hu i hi)))

end FracDenom.Swing
