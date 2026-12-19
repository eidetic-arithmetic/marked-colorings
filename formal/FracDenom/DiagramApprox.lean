/-
Pay once for the largest displacement, at any fold. In the small
box the argument also works when there is no optimal point.
-/
import FracDenom.DiagramPins
import FracDenom.Window

namespace FracDenom.Diagram

variable {J R : Type} {m L s d : ℕ} {M : Family J m} {T : Finset J} {z : Fin m → ℕ}

def Within (S : AddSubmonoid (Data m)) (L s d : ℕ) (z : Fin m → ℕ) :=
  s ≤ L*d ∨ ∃ x ∈ convexHull ℝ (slopes S), ∀ i, |(z i:ℝ)-s*x i| ≤ ↑(L*d)

namespace ListOf

variable [Fintype R] [DecidableEq J] (A : ListOf M R)

theorem relaxed (hl : 0 < L) (hs : 0 < s) (hz : ∀ i, z i ≤ s) (e : Within (M T) L s d z) :
    ∃ y : Index J R m → ℝ, A.Feasible L s y ∧ y (ctrl none) ≤ d ∧ y (ctrl none) < s ∧
      (∀ j ∈ T, y (ctrl (some j)) = 0) ∧ ∀ i, y (out i) = z i := by
  have zb (i) : 0 ≤ (z i:ℝ) ∧ (z i:ℝ) ≤ s := ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (hz i)⟩
  have hl' : (1:ℝ) < ↑(L+1:ℕ) := by exact_mod_cast Nat.succ_lt_succ hl
  have h0 : (0:ℝ) < ↑(L+1:ℕ) := zero_lt_one.trans hl'
  by_cases h : s ≤ (L+1)*d
  · let b := (s:ℝ)/↑(L+1:ℕ)
    have bb : b < s := div_lt_self (by positivity) hl'
    have bd : b ≤ d := (div_le_iff₀ h0).mpr (by rw [mul_comm]; exact_mod_cast h)
    have bh : ↑(L+1:ℕ)*b = (s:ℝ) := mul_div_cancel₀ _ h0.ne'
    refine ⟨put (fun i => (z i:ℝ)) (fun _ => 0) (flags T s b),?_,bd,bb,
      fun j hj => by simp [put,flags,hj],fun _ => rfl⟩
    exact pack ⟨by unfold b; positivity,bb.le⟩ zb (fun _ => le_rfl)
      (by simp [degree]) (by rw [bh]; simp [degree]) (fun i => by
        rw [bh]; simp [observation,hz]) (fun _ _ => by simp [banned,ite_self])
  · have hm : L*d ≤ (L+1)*d := Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨x,hx,hz'⟩ := e.resolve_left (fun he => h (he.trans hm))
    obtain ⟨t,ht,rfl⟩ := A.from_hull hx
    have hw := ht.scale (Nat.cast_nonneg s)
    rw [mul_one] at hw
    have bd : (d:ℝ) < s := by
      have : d < s := (Nat.le_mul_of_pos_left d (Nat.succ_pos _)).trans_lt (lt_of_not_ge h)
      exact_mod_cast this
    refine ⟨put (fun i => (z i:ℝ)) (fun r => s*t r) (flags T s d),?_,le_rfl,bd,
      fun j hj => by simp [put,flags,hj],fun _ => rfl⟩
    refine pack ⟨Nat.cast_nonneg _,bd.le⟩ zb hw.pos hw.total.le ?_ ?_
      (fun j hj => (hw.allowed j hj).le)
    · rw [hw.total,sub_self]; positivity
    · intro i
      rw [scale_obs]
      exact (hz' i).trans (by exact_mod_cast hm)

theorem affordable (hl : 0 < L) (hs : 0 < s) (hd : 0 < d)
    (hz : ∀ i, z i ≤ s) (e : Within (M T) L s d z) :
    ∃ (y : Index J R m → ℝ) (u : Index J R m → ℕ), A.Feasible L s y ∧
      (∀ i, Window s d (y i) (u i)) ∧ Locked T u ∧ ∀ i, u (out i) = z i := by
  classical
  obtain ⟨y,hy,hb,hb',hj,hi⟩ := A.relaxed hl hs hz e
  let u (k : Index J R m) := if k = ctrl none then 0 else ⌊y k⌋₊
  refine ⟨y,u,hy,fun i => ?_,⟨by simp [u],fun j h => ?_⟩,fun i => ?_⟩
  · unfold u
    split
    · subst i; exact Window.drop hb hb'
    · exact Window.floor hd (hy.box i).1
  · simp [u,hj j h]
  · simp [u,hi i,out,ctrl]

end ListOf
end FracDenom.Diagram
