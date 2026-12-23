/-
Moving any cover to a strictly lower rate preserves its entire jump and makes every changed fold loose.
-/
import FracDenom.TransferRate

open Finset SimpleGraph
namespace FracDenom.Transfer

open Splice Swing Interpolation
variable {f h u v a b : ℕ → ℕ} {L B s t : ℕ} {E : Finset ℕ}
open Rings Mixed
variable {P d q r k c : ℕ}

theorem move (w : Ratio P d) (m : Base h q r) (hr : P*r < d*q) (hv : Covers h v) (L : ℕ) :
    ∃ u z, Covers u z ∧ Base u P d ∧ Base z P d ∧
      FiniteChange (roundUp P d) u ∧ FiniteChange (roundUp P d) z ∧
      Same L h u ∧ (∀ s ≤ L, z s = v s) ∧
      (∀ s, z s-u s = v s-h s) ∧ ∀ s, u s ≠ z s → P*s < d*u s := by
  have hp : 3 ≤ h 1 := (CeilingTests.three w).trans (compare w m hr.le 1)
  obtain ⟨B,hB⟩ := hv.finite hp
  obtain ⟨u,hu,e,b,loose⟩ := late w m hr (L+B)
  let a (s) := v s-h s
  have ha : Early (L+B) a := by
    intro s hs
    simp [a,hB s (by omega)]
  have hh : h+a = v := funext fun _ => Nat.add_sub_of_le (hv.strict.le _)
  have hz : Covers u (u+a) := by
    have h' : Covers (h+0) (h+a) := by rw [add_zero,hh]; exact hv
    simpa only [add_zero] using e.carry (fun _ _ => rfl : Early (L+B) 0) ha h'
  have ht : FiniteChange (roundUp P d) (u+a) := by
    obtain ⟨D,hd⟩ := hu.last
    exact ⟨D+L+B+1,fun s hs => by simp [ha s (by omega),hd s (by omega)]⟩
  refine ⟨u,u+a,hz,b,keeps_base (CeilingTests.minimum w) hz.high (hu.low.trans hz.strict.le) ht,
    hu.last,ht,⟨fun _ hs => e.initial _ (by omega),fun x hx =>
      e.change x (fun _ hs => hx _ (by omega))⟩,?_,?_,?_⟩
  · intro s hs
    rw [Pi.add_apply,e.initial s (by omega)]
    exact congrFun hh s
  · intro s
    simp [a]
  intro s hs
  apply loose s
  · by_contra! he
    obtain ⟨V,j,G,hg⟩ := hv.high
    have h0 := (hg 0).symm.trans (foldPrice.series G).zero
    exact hs (by simp [a,Nat.eq_zero_of_le_zero he,h0])
  by_contra! he
  exact hs (by simp [ha s he])

end FracDenom.Transfer
