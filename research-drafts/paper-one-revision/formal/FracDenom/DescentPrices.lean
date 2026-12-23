/-
Descent forces monotonicity of the excess. In particular, a
single independent table at t requires a strict rise of the
excess at the next fold, as well as strict subadditivity at t.
-/
import FracDenom.DescentRule
import FracDenom.LowMatching

open Finset SimpleGraph
namespace FracDenom.Descent
open Interpolation Swing

variable {V : Type} {G : SimpleGraph V} {f : ℕ → ℕ} {k n s t : ℕ}

theorem lower (hn : s ≤ n) (h : HasFold G (s+1) (n+2)) : HasFold G s n := by
  obtain ⟨Ω,i,he,⟨u⟩⟩ := h
  let e : Ω ≃ Names n := Fintype.equivOfCardEq (by simp [Names,he])
  obtain ⟨w,_⟩ := descend hn (u.relabel e)
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨w⟩⟩

theorem next (h : Price f) (hs : s+2 ≤ f (s+1)) : f s+2 ≤ f (s+1) := by
  obtain ⟨V,i,G,he⟩ := h
  have hu : HasFold G (s+1) (f (s+1)-2+2) :=
    foldPrice.le.mp (by rw [he]; omega)
  have := (lower (by omega) hu).bound
  rw [he] at this
  omega

theorem growth (h : Low.Scale f k) (ht : s ≤ t) : f s + 2*(t-s) ≤ f t := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have h₁ := h.room (t+1)
    have h₂ := next h.fits (s := t) (by omega)
    omega

theorem excess (h : Low.Scale f k) : Monotone (fun s => f s - 2*s) := by
  intro s t ht
  have := growth h ht
  dsimp only
  omega

theorem strict (h : Low.Input f k t) :
    f t + 3 ≤ f (t+1) ∧ ∀ i j, 0 < i → 0 < j → i+j = t → f t < f i + f j := by
  constructor
  · have hs : t + 2 ≤ bump f t (t+1) := by
      have := h.room (t+1)
      unfold bump; omega
    have he := next h.raised hs
    simp only [bump,ite_true,Nat.succ_ne_self,ite_false,add_zero] at he
    omega
  intro i j hi hj e
  have he := h.raised.subadd i j
  rw [e] at he
  simp only [bump,ite_true,show i ≠ t by omega,show j ≠ t by omega,ite_false] at he
  omega

end FracDenom.Descent
