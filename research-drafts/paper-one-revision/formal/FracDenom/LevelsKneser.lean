/-
A single Kneser factor and the first counterexample from two-name descent.
-/
import FracDenom.LevelsStrip
import FracDenom.DescentPrices

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

variable {n b : ℕ} {hs : 0 < s}

theorem pull (h : HasFold (Farey.kg n s hs) t b) (hg : HasFold G s n) : HasFold G t b := by
  classical
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := h
  obtain ⟨A,j,hA,⟨g⟩⟩ := hg
  let u := g.relabel (Fintype.equivFinOfCardEq hA)
  exact ⟨_,i,hn,⟨f.pull (fun v => ⟨u.colors v,u.size v⟩) (fun _ _ e => u.separate e)⟩⟩

theorem single (hs : 0 < s) (hd : d+2 < c) (hb : c*s ≤ n) :
    HasFold (Farey.kg n s hs) t (c*t+d) ↔ ∃ k, s*k=t ∧ (n-c*s)*k ≤ d := by
  have hh := Blocks.implication (s := fun _ : Unit => s) (b := fun _ => n-c*s)
    (t := t) (fun _ => hs) hd
  rw [Nat.add_sub_of_le hb] at hh
  constructor
  · intro he
    obtain ⟨v,hv,hu⟩ := hh.mp fun _ _ _ ho => pull he (ho ())
    exact ⟨v (),by simpa using hv,by simpa using hu⟩
  rintro ⟨k,hk,hu⟩
  exact hh.mpr ⟨fun _ => k,by simpa using hk,by simpa using hu⟩
    _ inferInstance _ (fun _ => Median.kg_names _ hs)

theorem missing (hs : 0 < s) (hc : 3 ≤ c) (hb : c*s ≤ n) (h : ¬ s ∣ t) :
    c*t+(c-2) ≤ foldPrice (Farey.kg n s hs) t := by
  by_contra! he
  have hu := foldPrice.le.mp (show foldPrice (Farey.kg n s hs) t ≤ c*t+(c-3) by omega)
  obtain ⟨k,hk,-⟩ := (single hs (show c-3+2 < c by omega) hb).mp hu
  exact h ⟨k,hk.symm⟩

theorem descent (hc : 3 ≤ c) (h : HasFold G (t+1) (c*(t+1))) :
    HasFold G t (c*t+(c-2)) := by
  apply Descent.lower
  · exact le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < c)) (Nat.le_add_right ..)
  rw [show c*t+(c-2)+2=c*(t+1) by rw [mul_add,mul_one]; omega]
  exact h

theorem last (hs : 0 < s) (hc : 3 ≤ c) (h : ¬ s ∣ t) (k : s ∣ t+1) :
    foldPrice (Farey.kg (c*s) s hs) t = c*t+(c-2) := by
  refine le_antisymm (HasFold.bound (descent hc ?_)) (missing hs hc le_rfl h)
  obtain ⟨j,hj⟩ := k
  rw [hj,mul_comm s j,mul_left_comm]
  exact (Median.kg_names _ hs).mul _

theorem next (hc : 3 ≤ c) (ht : 0 < t) :
    foldPrice (Farey.kg (c*(t+1)) (t+1) (Nat.succ_pos _)) t = c*t+(c-2) :=
  last _ hc (fun h => (Nat.le_of_dvd ht h).not_gt (Nat.lt_succ_self _)) (dvd_refl _)

end FracDenom.Levels
