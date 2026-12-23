/-
Nonempty columns coincide when each misses one row and each row is empty, full or a singleton.
-/
import FracDenom.ControllerStep

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


def Thin (P : I → Prop) := ∀ a b, a ≠ b → P a → P b → ∀ d, P d

def Thick (P : I → Prop) := (∃ a, P a) → ∃ b, ∀ d, P d ↔ d ≠ b

theorem rigidity (hc : 3 ≤ Fintype.card I) (A : I → I → Prop)
    (h : ∀ i, Thin (A i)) (e : ∀ j, Thick (fun i => A i j))
    (ha : ∃ i, A i j) (hb : ∃ i, A i k) : ∀ i, A i j ↔ A i k := by
  obtain ⟨a,ea⟩ := e j ha
  obtain ⟨b,eb⟩ := e k hb
  dsimp only at ea eb
  by_cases q : a=b
  · exact fun i => by rw [ea i,eb i,q]
  have d : j ≠ k := by
    rintro rfl
    exact (ea a).mp ((eb a).mpr q) rfl
  obtain ⟨r,ra,rb⟩ := third hc a b
  have hr := h r j k d ((ea r).mpr ra) ((eb r).mpr rb)
  obtain ⟨s,sj,sk⟩ := third hc j k
  obtain ⟨m,em⟩ := e s ⟨r,hr s⟩
  have h₁ : a=m := by
    by_contra n
    exact (ea a).mp (h a s k sk ((em a).mpr n) ((eb a).mpr q) j) rfl
  have h₂ : b=m := by
    by_contra n
    exact (eb b).mp (h b s j sj ((em b).mpr n) ((ea b).mpr (Ne.symm q)) k) rfl
  exact (q (h₁.trans h₂.symm)).elim

end FracDenom.Controller
