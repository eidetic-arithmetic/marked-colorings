/-
Winding is unchanged between nearby closed walks of actual traces.
-/
import FracDenom.OrbitTwo
import FracDenom.OrbitExact

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}
variable {F G : ℕ → Finset (Site p)}

noncomputable def read (A : Finset (Site p)) := anchor (state A)

structure Motion (F : ℕ → Finset (Site p)) : Prop where
  rich : ∀ z, Rich (F z)
  move : ∀ z, ∃ i, AtMost i (F z) (F (z+1))

theorem AtMost.one (e : AtMost i A B) (hp : 2 ≤ p.h) (u : Rich A) (v : Rich B) :
    -1 ≤ jump (read A) (read B) ∧ jump (read A) (read B) ≤ 1 := by
  have hh {a b : Trace p} (v : Change a b i) :
      -1 ≤ jump (anchor a) (anchor b) ∧ jump (anchor a) (anchor b) ≤ 1 := by
    cases v <;> simp [anchor,jump_stay,jump_in (show 0 < p.h by omega),
      jump_out (show 0 < p.h by omega)]
  exact hh (e.change hp u v)

theorem Motion.one (u : Motion F) (z : ℕ) :
    -1 ≤ jump (read (F z)) (read (F (z+1))) ∧
    jump (read (F z)) (read (F (z+1))) ≤ 1 :=
  (u.move z).choose_spec.one p.rank (u.rich _) (u.rich _)

theorem Motion.propagate (u : Motion F) (hv : Fits (F z)) (n : ℕ) : Fits (F n) := by
  have ht (j : ℕ) : Fits (F j) ↔ Fits (F (j+1)) := by
    by_cases he : F j = F (j+1)
    · rw [he]
    have hm := ((u.move j).choose_spec.apart p.rank
      (u.rich _) (u.rich _) he).2
    exact iff_of_true hm.1 hm.2.1
  have hh (j : ℕ) : Fits (F 0) ↔ Fits (F j) := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (ht _)
  exact (hh _).mp ((hh _).mpr hv)

theorem Motion.active (u : Motion F) (hw : wind (read ∘ F) n ≠ 0) :
    (∃ z, (F z).card = p.h) ∧ ∀ z, Fits (F z) := by
  obtain ⟨j,hj⟩ : ∃ j, F j ≠ F (j+1) := by
    by_contra! ht
    apply hw
    exact sum_eq_zero fun j _ => by simp only [Function.comp_apply,← ht j,jump_stay]
  have hv := (u.move j).choose_spec.apart p.rank
    (u.rich _) (u.rich _) hj
  exact ⟨hv.1.elim (fun he => ⟨_,he⟩) (fun he => ⟨_,he⟩),u.propagate hv.2.1⟩

theorem square {i j k l : Site p}
    (e : -1 ≤ jump i j ∧ jump i j ≤ 1) (f : -1 ≤ jump k l ∧ jump k l ≤ 1)
    (s : -2 ≤ jump i k ∧ jump i k ≤ 2) (t : -2 ≤ jump j l ∧ jump j l ≤ 2) :
    jump i j - jump k l = jump i k - jump j l := by
  apply sub_eq_zero.mp
  apply small_zero (p := p)
  · simp only [Int.cast_sub,jump_cast]; abel
  · have := p.left.room; have := p.big; omega
  have := p.left.room; have := p.big; omega

theorem Motion.parallel_of (u : Motion F) (v : Motion G) (hc : ∀ z, Close (F z) (G z))
    (hf : F n = F 0) (hg : G n = G 0) (hw : wind (read ∘ F) n ≠ 0) :
    wind (read ∘ F) n = wind (read ∘ G) n := by
  obtain ⟨⟨j,hj⟩,hF⟩ := u.active hw
  have hG := v.propagate ((hc j).fits p.left.den (u.rich _) (v.rich _) hj)
  have hh z := (hc z).bound (u.rich _) (v.rich _) (hF z) (hG z)
  have he : wind (read ∘ F) n - wind (read ∘ G) n =
      ∑ z ∈ range n, (jump (read (F z)) (read (G z)) -
        jump (read (F (z+1))) (read (G (z+1)))) := by
    rw [wind,wind,← sum_sub_distrib]
    exact sum_congr rfl fun z _ => square (u.one z) (v.one z) (hh z) (hh (z+1))
  rw [sum_range_sub' (fun z => jump (read (F z)) (read (G z))),hf,hg,sub_self] at he
  exact sub_eq_zero.mp he

theorem Motion.parallel (u : Motion F) (v : Motion G) (hc : ∀ z, Close (F z) (G z))
    (hf : F n = F 0) (hg : G n = G 0) :
    wind (read ∘ F) n = wind (read ∘ G) n := by
  by_cases hw : wind (read ∘ F) n = 0
  · by_cases hx : wind (read ∘ G) n = 0
    · exact hw.trans hx.symm
    apply (v.parallel_of u _ hg hf hx).symm
    exact fun z => (hc z).symm

  exact u.parallel_of v hc hf hg hw

end FracDenom.Orbit
