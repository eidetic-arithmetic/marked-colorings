/-
Circulations on oriented edges. Only additive group arithmetic
is used in passing between vertex equations and cuts.
-/
import FracDenom.PlanarEmbed

open Finset
namespace FracDenom.Sweep

structure Arrows (V E : Type) where
  l : E → V
  r : E → V

variable {V E K : Type} [Fintype E] [AddCommGroup K]
    (A : Arrows V E) {w u : E → K}

noncomputable section
open Classical

def signed (P : V → Prop) (w : E → K) (e : E) :=
  (if P (A.l e) then w e else 0) - (if P (A.r e) then w e else 0)

def divg (w : E → K) (v : V) := ∑ e, signed A (· = v) w e

def Closed (w : E → K) := ∀ v, divg A w v = 0

theorem diff (w u : E → K) (v : V) :
    divg A (w-u) v = divg A w v - divg A u v := by
  rw [divg,divg,divg,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [signed,Pi.sub_apply]
  split_ifs <;> abel

variable [Fintype V]

theorem flux (P : V → Prop) (w : E → K) :
    ∑ e, signed A P w e = ∑ v ∈ univ.filter P, divg A w v := by
  simp only [divg]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  unfold signed
  rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]
  simp

theorem level (w : E → K) : ∑ v, divg A w v = 0 := by
  simpa [signed] using (flux A (fun _ => True) w).symm

theorem no_flux (hw : Closed A w) (P : V → Prop) : ∑ e, signed A P w e = 0 := by
  rw [flux]
  exact sum_eq_zero fun v _ => hw v

theorem recover (o : V) (h : ∀ v, v ≠ o → divg A w v = divg A u v) :
    divg A w = divg A u := by
  funext v
  by_cases e : v = o
  · subst v
    have h' := sum_eq_single o (f := divg A (w-u)) (s := univ)
      (fun v _ hv => by rw [diff,h v hv,sub_self]) (by simp)
    rw [level,diff,eq_comm,sub_eq_zero] at h'
    exact h'
  exact h _ e

abbrev Bit := ZMod 2
abbrev Flow := {w : E → Bit // Closed A w}
abbrev Label := Flow A → Bit

/-- The independent edge values are determined by vertex divergences
away from one root and a residual circulation. -/
theorem supply (o : V) :
    2 ^ Fintype.card E ≤ (2 ^ (Fintype.card V - 1)) * Fintype.card (Flow A) := by
  let D (w : E → Bit) (v : {v : V // v ≠ o}) := divg A w v.val
  let T (b : {v : V // v ≠ o} → Bit) := if h : ∃ w : E → Bit, D w = b then h.choose else 0
  have ht w : D (T (D w)) = D w := by
    have h : ∃ u, D u = D w := ⟨w,rfl⟩
    unfold T
    rw [dite_eq_left h]
    exact h.choose_spec
  have hd w : Closed A (w - T (D w)) := by
    have hh := recover A (w := T (D w)) (u := w) o
      (fun v h => congrFun (ht w) ⟨v,h⟩)
    intro i
    rw [diff,hh,sub_self]
  let f (w : E → Bit) : ({v : V // v ≠ o} → Bit) × Flow A :=
    (D w,⟨w - T (D w),hd w⟩)
  have hf : Function.Injective f := by
    intro w z h
    have he : D w = D z := congrArg Prod.fst h
    have hz : w - T (D w) = z - T (D z) := congrArg (fun t => t.2.val) h
    rw [he] at hz
    exact sub_left_inj.mp hz
  have h := Fintype.card_le_of_injective _ hf
  simpa only [Fintype.card_prod,Fintype.card_fun,Bit,ZMod.card,Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] using h

end
end FracDenom.Sweep
