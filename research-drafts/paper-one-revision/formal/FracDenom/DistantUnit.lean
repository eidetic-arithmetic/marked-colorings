/-
A forced unit overlap joins equal sets at every threshold multiple.
Even at nonmultiples equal sets extend on the minimum palette.
-/
import FracDenom.DistantPalette

open SimpleGraph Finset
namespace FracDenom.Distant
open Rings

variable {V Ω : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {p k L s t : ℕ} (h : Ratio p k) (e : Band p k 1 1 L G a b)

include e in
theorem unit_equal [Fintype Ω] [DecidableEq Ω] (f : Fold G Ω (k*t))
    (hn : Fintype.card Ω = p*t) : f.colors a = f.colors b := by
  apply f.joint_full.mp
  simpa using e.count f hn

include h e

theorem unit_grid (t : ℕ) : pairCount G a b (k*t) (p*t) (k*t) := by
  have hc : HasFold G (k*t) (p*t) := by
    rw [← foldPrice.le,e.price,cost,rounded_mul h.den]
    simp
  classical
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := hc
  exact ⟨Ω,i,inferInstance,f,hn,fun _ => f.joint_full.mpr (unit_equal e f hn)⟩

theorem unit_round (hl : 0 < L) (s : ℕ) : pairCount G a b s (roundUp p k s) s := by
  have hr : s%k < k := Nat.mod_lt s h.den
  have hh : pairCount G a b (s%k) (roundUp p k (s%k)) (s%k) := by
    by_cases hz : s%k = 0
    · have hz' : roundUp p k 0 = 0 := Nat.eq_zero_of_le_zero ((rounded h.den).mpr (by simp))
      rw [hz,hz']
      exact Occurs.zero
    · have he : ¬ k ∣ s%k := fun h' => hr.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h')
      simpa only [extra,ite_eq_right he,add_zero] using
        e.free _ (Nat.pos_of_ne_zero hz) (hr.le.trans (Nat.le_mul_of_pos_right k hl)) _ le_rfl
  have hf : pairCount G a b (k*(s/k)+s%k) (roundUp p k (k*(s/k)+s%k)) (k*(s/k)+s%k) := by
    rw [rounded_add h.den]
    exact Occurs.add (unit_grid h e (s/k)) hh
  rwa [Nat.div_add_mod] at hf

theorem unit_fill (hl : 0 < L) [Fintype Ω] [DecidableEq Ω]
    (hn : p*s ≤ k*Fintype.card Ω) (A : Finset Ω) (hA : A.card = s) :
    PairSets G a b s A A := by
  apply (PairSets.iff hA hA).mpr
  rw [inter_self,hA]
  exact Occurs.pad (unit_round h e hl s) ((rounded h.den).mpr hn)

omit h in
theorem unit_free [Fintype Ω] [DecidableEq Ω] (hs : 0 < s) (hl : s ≤ k*L)
    (hn : extra p k s ≤ Fintype.card Ω) (A B : Finset Ω) (hA : A.card = s) (hB : B.card = s) :
    PairSets G a b s A B := by
  apply (PairSets.iff hA hB).mpr
  exact Occurs.pad (e.free s hs hl _ ((card_le_card inter_subset_left).trans_eq hA)) hn

end FracDenom.Distant
