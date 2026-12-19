/-
Both orientations of an arbitrary cut collection form one
balanced collection. This identifies the slope without an
orientation restriction.
-/
import FracDenom.StretchSlope

open Finset SimpleGraph
namespace FracDenom.Stretch
open Tables

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w v : Cuts V} {D P r l : ℕ}

def reverse (w : Cuts V) : Cuts V := fun S => w Sᶜ

theorem paired (f : Finset V → ℕ) :
    (∑ S, f Sᶜ) = ∑ S, f S :=
  Fintype.sum_equiv (⟨Compl.compl,Compl.compl,compl_compl,compl_compl⟩ :
    Finset V ≃ Finset V) (fun S => f Sᶜ) f (fun _ => rfl)

theorem rev_count (w : Cuts V) : count (reverse w) = count w := paired w

theorem rev_load (w : Cuts V) (i : V) : load w i + load (reverse w) i = count w := by
  have hr := paired (fun S : Finset V => if i ∉ S then w S else 0)
  rw [load,load,sum_filter,sum_filter]
  simp only [mem_compl,not_not] at hr
  unfold reverse
  rw [hr,← sum_add_distrib,count]
  exact sum_congr rfl fun S _ => by by_cases h : i ∈ S <;> simp [h]

theorem rev_cost (w : Cuts V) (i j : V) : cost (reverse w) 1 i j = cost w 1 i j := by
  have hr := paired (fun S => if wrong 1 i j S then w S else 0)
  simp only [cost,sum_filter,reverse]
  simpa [wrong,not_iff_not] using hr

theorem both (w : Cuts V) : Flat (count w) 0 (w+reverse w) := by
  constructor
  · rw [show count (w+reverse w) = count w+count (reverse w) by simp [count,sum_add_distrib],
      rev_count,two_mul,add_zero]
  intro i
  simpa [load,sum_add_distrib] using rev_load w i

theorem Covers.both (hw : Covers G D w) : Covers G (2*D) (w+reverse w) := by
  have hr : Covers G D (reverse w) := fun i j h => (rev_cost ..).trans_le (hw h)
  rw [two_mul]; exact hw.add hr

def CutRate (G : SimpleGraph V) (a : ℝ) :=
  (∀ (u : Cuts V) (d : ℕ), Covers G d u → (count u:ℝ) ≤ a*d) ∧
  ∃ (u : Cuts V) (d : ℕ), 0 < d ∧ Covers G d u ∧ (count u:ℝ) = a*d

variable [Fintype G.edgeSet]

theorem universal (hl : Two.Loop G l) (hc : G.Connected)
    (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r) (hw : Leader G (period r 0) w)
    (v : Cuts V) (D : ℕ) (hv : Covers G D v) :
    (count v:ℝ) ≤ (count w:ℝ)/period r 0*D := by
  let t := 2*small r 0 + 1
  have ht : Odd t := ⟨_,rfl⟩
  have hu : Odd (t+2) := ht.add_even (by decide)
  have ha := affine hl hc hr ht hu (by omega) (by unfold t; omega) hw
  let z : Record Empty := (count v,Tables.observe (Empty.elim : Empty → V) (v+reverse v))
  have hz : Frame G Empty.elim (2*D) 0 z := ⟨_,both v,hv.both,rfl⟩
  have he := gain hl ht hu (by omega) hz
  rw [hz.size,show z.1 = count v by rfl,ha] at he
  rw [show t+2-t = 2 by omega] at he
  push_cast at he
  linarith

theorem cut_rate (hl : Two.Loop G l) (hc : G.Connected)
    (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r) (hw : Leader G (period r 0) w) :
    CutRate G ((count w:ℝ)/period r 0) := by
  refine ⟨universal hl hc hr hw,w,_,period_pos r 0,hw.bound,?_⟩
  have h : (0:ℝ) < period r 0 := by exact_mod_cast period_pos r 0
  rw [div_mul_cancel₀ _ h.ne']

end FracDenom.Stretch
