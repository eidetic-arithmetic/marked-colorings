/-
Circular graphs give rounded prices, also for unreduced inputs.
A single unmarked vertex adds exactly the fold.
-/
import FracDenom.CircleSlack
import FracDenom.SwingCost

open SimpleGraph Finset
namespace FracDenom.Swing
open Rings

variable {p k d a b s n : ℕ}

theorem Price.one : Price (fun s => s) := by
  let G : SimpleGraph Unit := ⊥
  refine ⟨_,inferInstance,G,fun s => le_antisymm ?_ ?_⟩
  · let f : Fold G (Fin s) s := ⟨fun _ => univ,by simp,by simp [G]⟩
    exact HasFold.bound ⟨_,inferInstance,Fintype.card_fin _,⟨f⟩⟩
  obtain ⟨A,i,ha,⟨u⟩⟩ := foldPrice.has G s
  exact (u.size ()).symm.trans_le ((card_le_univ _).trans_eq ha)

theorem Price.circle (h : Ratio p k) : Price (roundUp p k) := by
  classical
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  refine ⟨_,inferInstance,Rings.circle p k,fun s =>
    (circle_fold h s).bound.antisymm ((rounded h.den).mpr ?_)⟩
  obtain ⟨A,i,ha,⟨u⟩⟩ := foldPrice.has (Rings.circle p k) s
  rw [← ha]
  exact lower h u

theorem scaled (hd : 0 < d) (hb : 0 < b) (s : ℕ) :
    roundUp (d*a) (d*b) s = roundUp a b s := by
  apply eq_of_forall_ge_iff
  intro n
  rw [rounded (Nat.mul_pos hd hb),rounded hb,mul_assoc,mul_assoc,
    mul_le_mul_iff_right₀ hd]

theorem Price.round (hk : 0 < k) (hp : 2*k < p) : Price (roundUp p k) := by
  let d := p.gcd k
  let a := p/d
  let b := k/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right p hk
  have hu : d*a = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p k)
  have hv : d*b = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right p k)
  have hb : 0 < b := Nat.pos_of_ne_zero fun e => hk.ne' (hv.symm.trans (by rw [e,mul_zero]))
  have ha : 2*b < a := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [mul_left_comm,hu,hv]
    exact hp
  have he : roundUp p k = roundUp a b := funext fun s =>
    (congrArg₂ (fun x y => roundUp x y s) hu.symm hv.symm).trans (scaled hd hb _)
  exact he.symm ▸ Price.circle ⟨hb,ha,Nat.coprime_div_gcd_div_gcd hd⟩

theorem ceil_eq (hk : 0 < k) (hl : p*s ≤ k*n) (hu : k*n < p*s+k) :
    roundUp p k s = n := by
  refine le_antisymm ((rounded hk).mpr hl) ?_
  have hr : p*s ≤ k * roundUp p k s := (rounded hk).mp le_rfl
  by_contra! hh
  have he := Nat.mul_le_mul_left k (show roundUp p k s + 1 ≤ n from hh)
  rw [Nat.mul_succ] at he
  omega

end FracDenom.Swing
