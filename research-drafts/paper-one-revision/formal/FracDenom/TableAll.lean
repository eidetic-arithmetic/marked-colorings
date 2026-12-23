/-
Independent relations on all the first L folds. All use one
price schedule, even as the number and nature of the marks
vary. No compatibility between folds is required.
-/
import FracDenom.TablePad

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Critical Swing

variable {I : Type} {p L s : ℕ}

structure Large (p L : ℕ) : Prop where
  period : 2*L < p

def period (L : ℕ) := 2*L+1

theorem large (L : ℕ) : Large (period L) L := ⟨Nat.lt_succ_self _⟩

theorem Large.basis (h : Large p L) : Basis (budget p L) :=
  Interpolation.basis (by have := h.period; omega) L

theorem Large.rich (h : Large p L) {s : ℕ} (hs : s ∈ Icc 1 L) : Rich (budget p L) s :=
  Interpolation.rich h.period (mem_Icc.mp hs).1 (mem_Icc.mp hs).2

theorem Large.criterion [Fintype I] (h : Large p L) (R : Record (budget p L) I) :
    Provides (budget p L) (Icc 1 L) R ↔ ∀ s ∈ Icc 1 L, Invariant (R s) :=
  Interpolation.criterion h.basis (fun _ => h.rich)

theorem all_tables [Fintype I] (h : Large p L) (R : Record (budget p L) I)
    (hr : ∀ s ∈ Icc 1 L, Invariant (R s)) :
    ∃ d A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ N ≥ A,
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
        Fintype.card V = N ∧ Frame G a (Nat.log B (N/A)) d ∧
        Report G a (budget p L) (Icc 1 L) R := by
  obtain ⟨d,A,B,ha,hb,u⟩ := ((h.criterion R).mpr hr).every h.basis
  refine ⟨d,A,B,ha,hb,fun N hN => u _ _ ?_⟩
  exact (Nat.mul_le_mul_left A (Nat.pow_log_le_self B (Nat.div_pos hN ha).ne')).trans
    (Nat.mul_div_le N A)

end FracDenom.Interpolation
