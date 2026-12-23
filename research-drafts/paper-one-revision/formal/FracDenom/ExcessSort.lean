/-
Two comparable columns at the marks may be made comparable
everywhere. A column which is full on the marks can be made
full on all nonempty lists, simultaneously preserving inclusion.
-/
import FracDenom.ExcessPair
import FracDenom.ExcessOpt

open Finset SimpleGraph
namespace FracDenom.Excess

variable {Ω : Type} [DecidableEq Ω] {x y z : Ω} {S T : Finset Ω}

def liftOne (x y : Ω) (S : Finset Ω) :=
  if x ∉ S ∧ y ∈ S then insert x (S.erase y) else S

theorem one_size (x y : Ω) (S : Finset Ω) : (liftOne x y S).card = S.card := by
  unfold liftOne
  split
  · rename_i h
    rw [card_insert_of_notMem (by simp [h.1]),card_erase_of_mem h.2]
    have := card_pos.mpr (show S.Nonempty from ⟨_,h.2⟩)
    omega
  rfl

theorem one_fixed (hx : x ∈ S) (y : Ω) : liftOne x y S = S := by simp [liftOne,hx]

theorem one_mem (x y z : Ω) (S : Finset Ω) :
    z ∈ liftOne x y S ↔ if z = x then x ∈ S ∨ y ∈ S
      else z ∈ S ∧ (z = y → x ∈ S) := by
  simp only [liftOne]
  split_ifs <;> grind

theorem one_mono (x y : Ω) : Monotone (liftOne x y) := by
  intro S T h z hz
  rw [one_mem] at hz ⊢
  split at hz <;> simp_all only [ite_true,ite_false] <;> grind

theorem push (x : Ω) (T : Finset Ω) :
    ∃ f : Finset Ω → Finset Ω, Monotone f ∧ (∀ S, (f S).card = S.card) ∧
      (∀ S, x ∈ S → f S = S) ∧ (∀ S z, z ≠ x → z ∈ f S → z ∈ S) ∧
      ∀ S y, y ∈ S → y ∈ T → x ∈ f S := by
  induction T using Finset.induction_on with
  | empty => exact ⟨id,monotone_id,fun _ => rfl,fun _ _ => rfl,fun _ _ _ h => h,by simp⟩
  | @insert y T _ ih =>
    obtain ⟨f,hf,hs,hx,hh,ht⟩ := ih
    refine ⟨f ∘ liftOne x y,hf.comp (one_mono ..),fun S => (hs _).trans (one_size ..),
      fun S h => by simp [one_fixed h,hx _ h],?_,?_⟩
    · intro S z he h
      have h' := hh (liftOne x y S) z he h
      rw [one_mem,ite_eq_right he] at h'
      exact h'.1
    intro S z hz hz'
    by_cases h : x ∈ S ∨ y ∈ S
    · have h₁ : x ∈ liftOne x y S := (one_mem ..).mpr (by simp [h])
      simpa only [Function.comp_apply,hx _ h₁] using h₁
    have hy : y ∉ S := fun h' => h (.inr h')
    have he : liftOne x y S = S := by simp [liftOne,hy]
    rw [Function.comp_apply,he]
    exact ht S z hz ((mem_insert.mp hz').resolve_left fun e => hy (e ▸ hz))

variable [Fintype Ω]

/-- One prescribed full and one prescribed empty column on any
family of nonempty proper subsets. -/
theorem extremes (hne : x ≠ y) :
    ∃ f : Finset Ω → Finset Ω, Monotone f ∧ (∀ S, (f S).card = S.card) ∧
      (∀ S, x ∈ S → y ∉ S → f S = S) ∧
      ∀ S, 0 < S.card → S.card < Fintype.card Ω → x ∈ f S ∧ y ∉ f S := by
  obtain ⟨f,hf,hs,hx,_,ht⟩ := push x univ
  obtain ⟨g,hg,hl,hy,hn,hu⟩ := push y univ
  refine ⟨fun S => (g (f S)ᶜ)ᶜ,?_,?_,?_,?_⟩
  · intro A B h
    exact compl_le_compl (hg (compl_le_compl (hf h)))
  · intro S
    rw [card_compl,hl,card_compl,hs]
    have := card_le_univ S
    omega
  · intro S h h'
    dsimp only
    rw [hx _ h,hy _ (mem_compl.mpr h'),compl_compl]
  intro S hp hlt
  obtain ⟨a,ha⟩ := card_pos.mp hp
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (f S)ᶜ.card by rw [card_compl,hs]; omega)
  exact ⟨mem_compl.mpr (fun h => mem_compl.mp (hn _ _ hne h) (ht S a ha (mem_univ _))),
    fun h => mem_compl.mp h (hu _ b hb (mem_univ _))⟩

end FracDenom.Excess
