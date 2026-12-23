/-
Backtrack along an edge missed by a prescribed letter, then traverse the smaller odd cycle once.
-/
import FracDenom.ClockUniform

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
variable {u b : Site m}
variable {R : Site h → Finset (Site m)} {r : ℕ}
open Rings (arc mem_arc arc_card self_mem)
variable {x y : Site m}

def progress (d t : ℕ) := if t < 2*d then t%2 else t-2*d

theorem progress_next (d t : ℕ) :
    progress d (t+1) = progress d t + 1 ∨ progress d t = progress d (t+1) + 1 := by
  unfold progress
  split_ifs <;> omega

def tick (i : Site h) := (-(2*i)).val

theorem tick_injective : Function.Injective (tick (h := h)) := by
  intro j k he
  have hh : -(2*j) = -(2*k) := ZMod.val_injective _ he
  linear_combination (j-k) * twice h + (h:Site h) * hh

theorem tick_next (i : Site h) :
    tick (i+(h:Site h)) = tick i + 1 ∨ tick i + 1 = period h ∧ tick (i+(h:Site h)) = 0 := by
  have he : -(2*(i+(h:Site h))) = -(2*i)+1 := by linear_combination -twice h
  have ht := ZMod.val_lt (-(2*i))
  have hv : -(2*(i+(h:Site h))) = ↑(tick i+1) := by rw [he,tick,Nat.cast_succ,ZMod.natCast_zmod_val]
  unfold tick at *
  rw [hv]
  rcases lt_or_eq_of_le (show (-(2*i)).val + 1 ≤ period h by omega) with hu|hu
  · left; exact ZMod.val_natCast_of_lt hu
  right
  exact ⟨hu,by rw [hu,ZMod.natCast_self,ZMod.val_zero]⟩

def traverse (x : Site m) (d t : ℕ) : Site m := x+1+(progress d t:Site m)*m

def back (x : Site m) (d : ℕ) (i : Site h) := traverse x d (tick i)

theorem back_maps (e : h = m+d) (x : Site m) : Maps (h := h) (back x d) := by
  intro i
  unfold Near back traverse
  rcases tick_next i with ht|⟨ht,hu⟩
  · rw [ht]
    rcases progress_next d (tick i) with hn|hn
    · left; rw [hn,Nat.cast_succ]; ring
    right; rw [hn,Nat.cast_succ]; ring
  left
  have hv : progress d (tick i)+1 = period m := by
    unfold period progress at *; split <;> omega
  have he : progress d 0 = 0 := by simp [progress]
  rw [hu,he,Nat.cast_zero,zero_mul,add_zero]
  have hs : (progress d (tick i) : Site m)+1 = 0 := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,hv,ZMod.natCast_self]
  linear_combination -(m:Site m)*hs

theorem back_late (e : x ∈ arc m (back x d i)) : 2*d ≤ tick i := by
  by_contra! he
  obtain ⟨t,ht,ht'⟩ := mem_arc.mp e
  simp only [back,traverse,progress,ite_eq_left he] at ht'
  have hv : ((1+tick i%2*m+t:ℕ):Site m) = 0 := by
    push_cast
    linear_combination ht'
  have hu := congrArg ZMod.val hv
  rw [ZMod.val_natCast_of_lt (by
    unfold period
    rcases (show tick i%2=0 ∨ tick i%2=1 by omega) with r|r <;> rw [r] <;> omega),
    ZMod.val_zero] at hu
  omega

theorem back_inj (e : h = m+d) (hi : x ∈ arc m (back x d i))
    (hj : x ∈ arc m (back x d j)) (he : back x d i = back x d j) : i = j := by
  have hv : ∀ k : Site h, 2*d ≤ tick k → tick k-2*d < period m := by
    intro k _
    have hk : tick k < period h := ZMod.val_lt _
    unfold period at *; omega
  have hu := back_late hi
  have ht := back_late hj
  simp only [back,traverse,progress,ite_eq_right (not_lt.mpr hu),ite_eq_right (not_lt.mpr ht)] at he
  have hh : ((tick i-2*d:ℕ):Site m) = ↑(tick j-2*d:ℕ) := by
    linear_combination (↑(tick i-2*d:ℕ) - ↑(tick j-2*d:ℕ) : Site m) * twice m - 2*he
  have := Rings.cast_eq (hv i hu) (hv j ht) hh
  exact tick_injective (by omega)

end FracDenom.OddPal
