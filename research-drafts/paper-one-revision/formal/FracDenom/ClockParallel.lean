/-
Winding is unchanged between nearby closed walks of actual traces.
-/
import FracDenom.ClockTwo
import FracDenom.ClockExact

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site h)}
variable {F G : ℕ → Finset (Site h)}

noncomputable def read (A : Finset (Site h)) := anchor (state A)

structure Motion (F : ℕ → Finset (Site h)) : Prop where
  wide : 3 ≤ h
  rich : ∀ z, Rich (F z)
  move : ∀ z, ∃ i, AtMost i (F z) (F (z+1))

theorem AtMost.one (e : AtMost i A B) (hp : 2 ≤ h) (u : Rich A) (v : Rich B) :
    -1 ≤ jump (read A) (read B) ∧ jump (read A) (read B) ≤ 1 := by
  have hh {a b : Trace h} (v : Change a b i) :
      -1 ≤ jump (anchor a) (anchor b) ∧ jump (anchor a) (anchor b) ≤ 1 := by
    cases v <;> simp [anchor,jump_stay,jump_in (show 0 < h by omega),
      jump_out (show 0 < h by omega)]
  exact hh (e.change hp u v)

theorem Motion.one (u : Motion F) (z : ℕ) :
    -1 ≤ jump (read (F z)) (read (F (z+1))) ∧
    jump (read (F z)) (read (F (z+1))) ≤ 1 :=
  (u.move z).choose_spec.one (le_trans (by decide) u.wide) (u.rich _) (u.rich _)

theorem Motion.propagate (u : Motion F) (hv : Fits (F z)) (n : ℕ) : Fits (F n) := by
  have ht (j : ℕ) : Fits (F j) ↔ Fits (F (j+1)) := by
    by_cases he : F j = F (j+1)
    · rw [he]
    have hm := ((u.move j).choose_spec.apart (le_trans (by decide) u.wide)
      (u.rich _) (u.rich _) he).2
    exact iff_of_true hm.1 hm.2.1
  have hh (j : ℕ) : Fits (F 0) ↔ Fits (F j) := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (ht _)
  exact (hh _).mp ((hh _).mpr hv)

theorem Motion.active (u : Motion F) (hw : wind (read ∘ F) n ≠ 0) :
    (∃ z, (F z).card = h) ∧ ∀ z, Fits (F z) := by
  obtain ⟨j,hj⟩ : ∃ j, F j ≠ F (j+1) := by
    by_contra! ht
    apply hw
    exact sum_eq_zero fun j _ => by simp only [Function.comp_apply,← ht j,jump_stay]
  have hv := (u.move j).choose_spec.apart (le_trans (by decide) u.wide)
    (u.rich _) (u.rich _) hj
  exact ⟨hv.1.elim (fun he => ⟨_,he⟩) (fun he => ⟨_,he⟩),u.propagate hv.2.1⟩

theorem square {i j k l : Site h} (hp : 3 ≤ h)
    (e : -1 ≤ jump i j ∧ jump i j ≤ 1) (f : -1 ≤ jump k l ∧ jump k l ≤ 1)
    (s : -2 ≤ jump i k ∧ jump i k ≤ 2) (t : -2 ≤ jump j l ∧ jump j l ≤ 2) :
    jump i j - jump k l = jump i k - jump j l := by
  apply sub_eq_zero.mp
  apply small_zero (h := h)
  · simp only [Int.cast_sub,jump_cast]; abel
  · unfold period; omega
  unfold period; omega

theorem Motion.parallel_of (u : Motion F) (v : Motion G) (hc : ∀ z, Close (F z) (G z))
    (hf : F n = F 0) (hg : G n = G 0) (hw : wind (read ∘ F) n ≠ 0) :
    wind (read ∘ F) n = wind (read ∘ G) n := by
  obtain ⟨⟨j,hj⟩,hF⟩ := u.active hw
  have hG := v.propagate ((hc j).fits (le_trans (by decide) u.wide) (u.rich _) (v.rich _) hj)
  have hh z := (hc z).bound (u.rich _) (v.rich _) (hF z) (hG z)
  have he : wind (read ∘ F) n - wind (read ∘ G) n =
      ∑ z ∈ range n, (jump (read (F z)) (read (G z)) -
        jump (read (F (z+1))) (read (G (z+1)))) := by
    rw [wind,wind,← sum_sub_distrib]
    exact sum_congr rfl fun z _ => square u.wide (u.one z) (v.one z) (hh z) (hh (z+1))
  rw [sum_range_sub' (fun z => jump (read (F z)) (read (G z))),hf,hg,sub_self] at he
  exact sub_eq_zero.mp he

theorem Motion.parallel (u : Motion F) (v : Motion G) (hc : ∀ z, Close (F z) (G z))
    (hf : F n = F 0) (hg : G n = G 0) :
    wind (read ∘ F) n = wind (read ∘ G) n := by
  by_cases hw : wind (read ∘ F) n = 0
  · by_cases hx : wind (read ∘ G) n = 0
    · exact hw.trans hx.symm
    apply (v.parallel_of u _ hg hf hx).symm
    intro z
    obtain ⟨S,hs,he⟩ := hc z
    exact ⟨S,hs,fun j hj => (he j hj).symm⟩
  exact u.parallel_of v hc hf hg hw

end FracDenom.OddPal
