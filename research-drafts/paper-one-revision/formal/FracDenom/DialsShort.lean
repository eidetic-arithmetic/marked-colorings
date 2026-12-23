/-
For small denominators one bit per prefix is enough.
The differences between successive prefix sizes are equal.
-/
import FracDenom.DialsRatio

open Finset
namespace FracDenom.Dials

def ray (u v : ℕ) : Guard.Table := fun s z => ∃ t, v*t = s ∧ u*t = z

namespace Short
open Branch

variable {v u s : ℕ}

def test (i : Fin (v+1)) : Test (Fin (v+1)) := fun a => a i = true

def step (i : Fin v) (b : Fin (v+1)) : Rule (Fin (v+1)) := fun _ σ =>
  (∀ j, test i.castSucc (σ j) → test i.succ (σ j)) ∧
    tally σ (test i.succ) = tally σ (test i.castSucc)+tally σ (test b)

def path (b : Fin (v+1)) : Rule (Fin (v+1)) := fun s σ =>
  tally σ (test 0) = 0 ∧ tally σ (test (Fin.last v)) = s ∧ ∀ i, step i b s σ

theorem small (i : Fin (v+1)) : Local 1 (test i) := variable_bit _ _

theorem compile_step (i : Fin v) (b : Fin (v+1)) :
    Compiles 2 (budget 2 + 2*budget 2) (step i b) := by
  have hp := small i.castSucc
  have hq := small i.succ
  have hi := hp.pair (F := fun p q => p → q) hq
  have hd := hp.not.and hq
  refine (hi.every.both (hd.equal ((small b).small (by decide)))).iff ?_
  intro s σ
  refine and_congr_right fun h => ?_
  have he : tally σ (test i.succ) = tally σ (test i.castSucc) +
      tally σ (fun a => ¬ test i.castSucc a ∧ test i.succ a) := by
    rw [tally_sum,tally_sum,tally_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hh : test i.castSucc (σ j)
    · simp [hh,h j hh]
    · by_cases he : test i.succ (σ j) <;> simp [hh,he]
  rw [he,Nat.add_left_cancel_iff]

theorem compile_path (b : Fin (v+1)) :
    Compiles 2 (budget 2 + (budget 2 + v*(budget 2 + 2*budget 2))) (path b) := by
  have ha := ((small (0 : Fin (v+1))).small (by decide : 1 ≤ 2)).zero
  have hb := ((small (Fin.last v)).small (by decide : 1 ≤ 2)).every
  have hc := Compiles.group (Q := fun i => step i b) (fun i => compile_step i b)
  rw [Fintype.card_fin] at hc
  refine (ha.both (hb.both hc)).iff fun s σ => ?_
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [← tally_all]
  have := tally_not σ (test (Fin.last v))
  omega

theorem read {b : Fin (v+1)} {σ : Fin s → Fin (v+1) → Bool} (h : path b s σ)
    (i : Fin (v+1)) : tally σ (test i) = i.val * tally σ (test b) := by
  induction i using Fin.induction with
  | zero => simpa using h.1
  | succ i ih => rw [(h.2.2 i).2,ih,Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]

theorem fill (hv : 0 < v) (t : ℕ) :
    ∃ σ, path ⟨1,Nat.succ_lt_succ hv⟩ (v*t) σ ∧ tally σ (test ⟨1,Nat.succ_lt_succ hv⟩) = t := by
  let σ (j : Fin (v*t)) (i : Fin (v+1)) := decide (j.val < i.val*t)
  have hh (i : Fin (v+1)) : tally σ (test i) = i.val*t := by
    have hi := Nat.mul_le_mul_right t (Nat.lt_succ_iff.mp i.isLt)
    simpa [σ,tally,test,min_eq_right hi] using Guard.prefix_count (v*t) (i.val*t)
  have ht : tally σ (test ⟨1,Nat.succ_lt_succ hv⟩) = t := by rw [hh,one_mul]
  refine ⟨σ,⟨by simp [hh],by simp [hh],fun i => ⟨?_,?_⟩⟩,ht⟩
  · intro j
    simp only [test,σ,decide_eq_true_eq,Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]
    omega
  · rw [ht,hh,hh,Fin.val_succ,Fin.val_castSucc,Nat.succ_mul]

theorem table (hv : 0 < v) (hu : u ≤ v) :
    Guard.entry (path ⟨1,Nat.succ_lt_succ hv⟩) ⟨u,hu.trans_lt (Nat.lt_succ_self _)⟩ = ray u v := by
  ext s z
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    refine ⟨_,(read hσ (Fin.last v)).symm.trans hσ.2.1,?_⟩
    refine (read hσ ⟨u,hu.trans_lt (Nat.lt_succ_self _)⟩).symm.trans ?_
    unfold tally test
    congr 3
  · rintro ⟨t,rfl,rfl⟩
    obtain ⟨σ,hσ,ht⟩ := fill hv t
    refine ⟨σ,hσ,?_⟩
    have := read hσ ⟨u,hu.trans_lt (Nat.lt_succ_self _)⟩
    rw [ht] at this
    refine Eq.trans ?_ this
    unfold tally test
    congr 3

end Short
end FracDenom.Dials
