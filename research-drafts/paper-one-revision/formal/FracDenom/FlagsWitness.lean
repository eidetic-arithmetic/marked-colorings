/-
A nonzero flag sum witnesses a set of distinct signed labels containing no opposite pair.
-/
import FracDenom.FlagsReverse

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}

theorem Face.insert (h : Face n X) (hx : x.1 < n) (ha : flip x ∉ X) :
    Face n (insert x X) := by
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl|he
    · exact hx
    exact h.range y he
  intro y hy hu
  rcases mem_insert.mp hy with rfl|he
  · obtain ht|ht := mem_insert.mp hu
    · have hh := congrArg Prod.snd ht
      simp [flip] at hh
    exact ha ht
  rcases mem_insert.mp hu with rfl|ht
  · exact ha (by rwa [flip_flip])
  exact h.safe y he ht

theorem Odd.flag (h : Odd n m L) (k : ℕ) (hx : Face n X) (he : sub L k f X ≠ 0) :
    ∃ T : Finset Letter, Face m T ∧ T.card = k ∧ f T ≠ 0 ∧
      ∀ x ∈ T, ∃ Z : Finset Letter, Z.Nonempty ∧ Z ⊆ X ∧ L Z = x := by
  induction k generalizing X f with
  | zero =>
    exact ⟨∅,⟨by simp,by simp⟩,rfl,he,by simp⟩
  | succ k ih =>
    rw [sub] at he
    obtain ⟨a,ha,ht⟩ := exists_ne_zero_of_sum_ne_zero he
    obtain ⟨T,hu,hc,hf,hs⟩ := ih (hx.subset (erase_subset _ _)) ht
    have hn : L X ∉ T := by
      intro h₀
      exact hf (ite_eq_left h₀)
    have hv : flip (L X) ∉ T := by
      intro h₁
      obtain ⟨Z,hz,hh,hl⟩ := hs _ h₁
      exact h.avoid X Z hx hz (hh.trans (erase_subset ..)) hl
    refine ⟨insert (L X) T,hu.insert (h.small X hx ⟨a,ha⟩) hv,
      by rw [card_insert_of_notMem hn,hc],by rwa [cone,ite_eq_right hn] at hf,?_⟩
    intro x h₀
    rcases mem_insert.mp h₀ with rfl|h₁
    · exact ⟨X,⟨a,ha⟩,Subset.refl _,rfl⟩
    obtain ⟨Z,hz,hh,hl⟩ := hs x h₁
    exact ⟨Z,hz,hh.trans (erase_subset ..),hl⟩

theorem Odd.agree (h : Odd n m L) (k : ℕ) (hx : Face n X)
    (hs : ∀ T, Face m T → f T = g T) : sub L k f X = sub L k g X := by
  suffices he : sub L k (f+g) X = 0 by
    rw [sub_add,Pi.add_apply] at he
    exact (switch _ _).symm.trans (by rw [he,zero_add])
  by_contra hn
  obtain ⟨T,ht,-,hf,-⟩ := h.flag k hx hn
  apply hf
  rw [Pi.add_apply,hs _ ht,cancel]

end FracDenom.Flags
