/-
Fixing one row of a position preserves all singleton weights. A common minimum frame exists.
-/
import FracDenom.WholeOutside

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger

omit [Fintype U] [Fintype I] [Fintype Ω] in
theorem same_row {M : Marks U I} (a : ∀ u, u ≠ z → f' u = f u)
    (b : f' z (Merger.place M f z) = f z (Merger.place M f z)) :
    SameRow M f' ↔ SameRow M f := by
  have e (x : U) : Merger.place M f' x = Merger.place M f x := by
    by_cases d : x = z
    · subst x
      unfold Merger.place loc at *
      rw [Equiv.symm_apply_eq]
      exact (b.trans (Equiv.apply_symm_apply ..)).symm
    rw [Merger.place,Merger.place,loc,loc,a x d]
  simp only [SameRow,e]

theorem anchor (p : System univ t F) (f : Frame U I) (z : U) :
    ∃ o : I, ∀ f' : Frame U I, (∀ u, u ≠ z → f' u = f u) → f' z o = f z o →
      ∀ x, one F x f' = one F x f := by
  obtain ⟨a,⟨_,h⟩|⟨_,x,_,M,_,_,_,_,_,g,k⟩⟩ := Controller.necessary p
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by have := p.size; omega : 0 < Fintype.card I)
    exact ⟨i,fun f' _ _ u => (h u (mem_univ u) f').trans (h u (mem_univ u) f).symm⟩
  refine ⟨Merger.place M f z,fun f' h l u => ?_⟩
  by_cases d : u = x
  · subst u
    have e := k f'
    rw [same_row h l] at e
    exact Nat.add_right_cancel (e.trans (k f).symm)
  rw [g u (mem_univ _) d,g u (mem_univ _) d]

structure Bottom (F : (U → I) → Finset Ω) (t : ℕ) (f : Frame U I) : Prop where
  low : ∀ x f', one F x f ≤ one F x f'
  sum : (∑ x, one F x f) = t

theorem bottom (p : System univ t F) : ∃ f, Bottom F t f := by
  obtain ⟨a,⟨s,h⟩|⟨s,x,_,M,_,_,_,_,_,g,k⟩⟩ := Controller.necessary p
  · let f : Frame U I := fun _ => Equiv.refl I
    refine ⟨f,fun u f' => ?_,?_⟩
    · rw [h u (mem_univ _),h u (mem_univ _)]
    exact (sum_congr rfl fun u hu => h u hu f).trans s
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by have := p.size; omega : 0 < Fintype.card I)
  let f : Frame U I := fun u => Equiv.swap i (M.letter u)
  have h : SameRow M f := ⟨i,fun u _ => by simp [Merger.place,loc,f]⟩
  have e := k f
  simp only [h,↓reduceIte] at e
  refine ⟨f,fun u f' => ?_,?_⟩
  · by_cases d : u = x
    · subst u
      have := k f'
      split at this <;> omega
    rw [g u (mem_univ _) d,g u (mem_univ _) d]
  rw [← add_sum_erase _ _ (mem_univ x)] at s ⊢
  have q := sum_congr (s₁:=univ.erase x) rfl fun u hu =>
    g u (mem_univ _) (mem_erase.mp hu).1 f
  rw [q]
  rw [← e,add_right_comm] at s
  exact Nat.add_right_cancel s

theorem Bottom.free (q : Bottom F t f) (p : System univ t F) (S : Finset U) :
    face F f S = ∑ x ∈ S, one F x f := by
  rcases p.zero_one f with ⟨_,g⟩|⟨h,_⟩
  · exact g S (subset_univ _)
  unfold bill at h
  have := q.sum
  omega

end FracDenom.Whole
