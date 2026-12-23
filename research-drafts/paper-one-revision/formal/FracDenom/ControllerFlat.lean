/-
An array with no variable singleton weights has no loss, including when the alphabets are kept separate.
-/
import FracDenom.ControllerBind

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


theorem like {n : ℕ} (h : ∀ f, one F x f = n) : peak F x = n := by
  obtain ⟨f,e⟩ := reaches F x
  exact e.symm.trans (h f)

theorem flat (p : System U t F) (q : ∀ x ∈ U, Fixed F x) : ceiling F U = t := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    by_cases h : U.card ≤ 1
    · obtain ⟨f,hf⟩ := p.together
      exact (sum_congr (s₁:=U) (s₂:=U) rfl hf).symm.trans (p.trivial_bound f h)
    obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp (lt_of_not_ge h)
    obtain ⟨σ,he⟩ := merge p hx d (q x hx) (q y hy)
    let G := joinAt F x y σ
    have a (z) (hz : z ∈ U.erase y) (dz : z ≠ x) (f : Frame X I) :
        one G z f = peak F z := by
      rw [bind_other F f dz (mem_erase.mp hz).1]
      exact q z (mem_erase.mp hz).2 _
    have k : ∀ z ∈ U.erase y, Fixed G z := by
      intro z hz f
      by_cases dz : z=x
      · subst z
        exact (he f).trans (like he).symm
      exact (a z hz dz f).trans (like (a z hz dz)).symm
    have hG := ih (U.erase y) (erase_ssubset hy) (p.joinAt hx d σ) k
    have he' : (∑ z ∈ others U x y, peak G z) = ∑ z ∈ others U x y, peak F z := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨dz,hz⟩ := mem_erase.mp hz
      exact like (a z hz dz)
    unfold ceiling at *
    rw [peel_sum _ hx hy d,← hG,← add_sum_erase (U.erase y) _ (mem_erase.mpr ⟨d,hx⟩),
      like he]
    exact congrArg (peak F x + peak F y + ·) he'.symm

end FracDenom.Controller
