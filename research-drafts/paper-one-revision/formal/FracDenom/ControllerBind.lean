/-
One pair of constant positions always has a universally free alignment.
-/
import FracDenom.ControllerColumn

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


omit [Fintype X] in
theorem pinned (F : (X → I) → Finset Ω) (d : x ≠ y) (f : Frame X I) (σ : Equiv.Perm I) :
    one (joinAt F x y σ) x f =
      face F (turn (fun z => if z=x ∨ z=y then Equiv.refl I else f z) {y} σ) {x,y} := by
  rw [bind_one F f d]
  apply reindex (f x) (Equiv.refl I)
  intro i j
  congr 1
  funext z
  by_cases a : z=y
  · simp [a,mix,pin,turn_apply]
  by_cases b : z=x <;> simp [mix,pin,turn_apply,b,a,d]

theorem threshold (p : System U t F) (hx : x ∈ U) {n : ℕ} (h : peak F x ≤ n)
    (b : ∃ f, one F x f < n) : ∃ M, ∀ f, one F x f < n ↔ SameRow M f := by
  rcases h.eq_or_lt with rfl|e
  · obtain ⟨M,r⟩ := uniform p hx (fun a => not_loss.mpr (a _) b.choose_spec)
    exact ⟨M,r.rule⟩
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) p.size)
  let i := Classical.arbitrary I
  refine ⟨⟨∅,fun _ => i⟩,fun f => iff_of_true ((below F x f).trans_lt e) ?_⟩
  exact ⟨i,by simp⟩

theorem merge (p : System U t F) (hx : x ∈ U) (d : x ≠ y) (a : Fixed F x)
    (b : Fixed F y) : ∃ σ, ∀ f, one (joinAt F x y σ) x f = peak F x + peak F y := by
  obtain ⟨D⟩ := rotor p.size
  have up (σ) (f) : one (joinAt F x y σ) x f ≤ peak F x + peak F y := by
    rw [bind_one F f d]
    exact (p.pair d _).1.trans_eq (congrArg₂ (· + ·) (a _) (b _))
  let H := fun z f => one (joinAt F x y (D.shift z)) x f < peak F x + peak F y
  have hit (f) : Thick (fun z => H z f) := by
    simp only [H,pinned F d]
    exact column p d a b D _
  have rule (z) (h : ∃ f, H z f) : ∃ M, ∀ f, H z f ↔ SameRow M f := by
    obtain ⟨g,hg⟩ := reaches (joinAt F x y (D.shift z)) x
    exact threshold (p.joinAt hx d _) (mem_erase.mpr ⟨d,hx⟩) (hg.symm.trans_le (up _ g)) h
  obtain ⟨z,hz⟩ := blank D p.size H rule hit
  exact ⟨D.shift z,fun f => le_antisymm (up _ f) (le_of_not_gt (hz f))⟩

end FracDenom.Controller
