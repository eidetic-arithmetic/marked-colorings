/-
Going forward by the same shift P times cannot beat the
integral decomposition in a single step.
-/
import FracDenom.StretchBudget

open Finset SimpleGraph
namespace FracDenom.Stretch
open Tables

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {t u d l P j r : ℕ} {a c : ℝ}

theorem backward (ha : CutRate G a) (hl : Two.Loop G l)
    (hc : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V+r)
    (ht : Odd t) (hb : onset r 0 ≤ t) (hd : 0 < d) (j : ℕ) :
    defect G a t d ≤ defect G a (t+period r 0*j) d := by
  let P := period r 0
  have hu := ht.add_even ((period_even r 0).mul_right j)
  obtain ⟨z,hz,he⟩ := (attain hl hu d).1
  have hg : buffer r (Fintype.card Empty)+small r (Fintype.card Empty)*d ≤ t*d := by
    rw [Fintype.card_empty]
    refine le_trans ?_ (Nat.mul_le_mul_right d hb)
    rw [onset,add_mul,add_comm]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _
  have hu' : t*d + j*d*period r (Fintype.card Empty) = (t+P*j)*d := by
    rw [Fintype.card_empty]; unfold P; ring
  obtain ⟨y,f,hf,hy,hh⟩ := (criterion hc hr ht hu hg hu').mp hz
  have hq : ∀ i, ((total Empty (f i):ℕ):ℝ) ≤ a*P := by
    intro i
    obtain ⟨v,_,hv,hv'⟩ := (hh i).count
    rw [Fintype.card_empty] at hv
    change (Across.size (f i):ℝ) ≤ _
    rw [hv']; exact ha.1 _ _ hv
  have hs : ((∑ i, total Empty (f i):ℕ):ℝ) ≤ (j:ℝ)*d*(a*P) := by
    rw [Nat.cast_sum]
    simpa using sum_le_sum (s := univ) (fun i _ => hq i)
  have hm : (Across.size y:ℝ) ≤ maximum G t d := by exact_mod_cast (attain hl ht d).2 _ hy
  have eq : maximum G (t+P*j) d = Across.size y + ∑ i, total Empty (f i) := by
    rw [← he]
    change total Empty z = total Empty y + _
    rw [hf,map_add,map_sum]
  unfold defect
  rw [eq,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  change a*t*d-maximum G t d ≤ a*(t+P*(j:ℝ))*d - _
  linarith

theorem recur (ha : CutRate G a) (hl : Two.Loop G l)
    (hc : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V+r)
    (ht : Odd t) (hb : onset r 0 ≤ t) (hd : 0 < d)
    (hj : Even j) (hs : Step G a (j*d)) :
    defect G a (t+j) d = defect G a t d := by
  refine le_antisymm (forward hl ht hj hs) ?_
  let b := period r 0 - 1
  have he : period r 0 = 1+b := (Nat.add_sub_of_le (period_pos ..)).symm
  have h' := hs.scale b
  rw [← mul_assoc] at h'
  refine (backward ha hl hc hr ht hb hd j).trans ?_
  rw [he,add_mul,one_mul,← add_assoc]
  exact forward hl (ht.add_even hj) (hj.mul_left b) h'

theorem difference (ha : CutRate G a) (hl : Two.Loop G l)
    (hc : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V+r)
    (ht : Odd t) (hb : onset r 0 ≤ t) (hd : 0 < d)
    (hj : Even j) (hs : Step G a (j*d)) :
    (maximum G (t+j) d:ℝ) = maximum G t d + a*j*d := by
  have he := recur ha hl hc hr ht hb hd hj hs
  unfold defect at he
  rw [Nat.cast_add] at he
  linarith
end FracDenom.Stretch
