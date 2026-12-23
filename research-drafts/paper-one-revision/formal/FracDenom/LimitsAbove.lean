/-
A uniform cutoff and a least majorant at every strictly higher rational rate.
-/
import FracDenom.LimitsRate

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings


def cutoff (f : ℕ → ℕ) (q b : ℕ) := q * (b * (q * f 1))

theorem eventual (hf : PriceSeries f) (hb : 0 < b) (hq : 0 < q)
    (e : b*f q < a*q) (w : Floor g a b) (hs : cutoff f q b ≤ s) :
    f s ≤ g s := by
  let m := s/q
  let r := s%q
  have h : b*(q*f 1) ≤ m := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [mul_comm]
    exact hs
  have hr : r < q := Nat.mod_lt s hq
  have eq : m*q+r = s := Nat.div_add_mod' s q
  have hj : f r ≤ q*f 1 := by
    simpa only [mul_one] using (hf.mult_le r 1).trans (Nat.mul_le_mul_right (f 1) hr.le)
  apply Nat.le_of_mul_le_mul_left _ hb
  refine le_trans ?_ (w s)
  rw [← eq]
  calc
    _ ≤ b*(m*f q+f r) := Nat.mul_le_mul_left _
      ((hf.add _ _).trans (Nat.add_le_add_right (hf.mult_le ..) _))
    _ = m*(b*f q) + b*f r := by ring
    _ ≤ m*(b*f q) + m := Nat.add_le_add_left ((Nat.mul_le_mul_left b hj).trans h) _
    _ = m*(b*f q+1) := by ring
    _ ≤ m*(a*q) := Nat.mul_le_mul_left _ e
    _ = a*(m*q) := mul_left_comm ..
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem max_cut (h : LocalPrice f) (hb : 0 < b) (hq : 0 < q)
    (e : b*f q < a*q) (w : Floor g a b) (hl : max q (cutoff f q b) ≤ L) :
    (fun t => max (f t) (g t)) = fun t => max (cut f L t) (g t) := by
  have hq' := entry (L := L) (s := q) h (by omega)
  have h1 := entry (L := L) (s := 1) h (by omega)
  funext t
  rcases le_or_gt t L with ht|ht
  · rw [entry h (by omega : t ≤ L+1)]
  have hs : cutoff f q b ≤ t := by omega
  have i := eventual (localSeries h) hb hq e w hs
  have j := eventual (series (price f L)) hb hq (a := a) (by rwa [hq']) w
    (s := t) (by simpa only [cutoff,h1] using hs)
  rw [max_eq_right i,max_eq_right j]

theorem higher (h : LocalPrice f) (hg : Price g) (r : Rate g a b) (e : ¬Floor f a b) :
    Price (fun t => max (f t) (g t)) ∧
    Splice.FiniteChange g (fun t => max (f t) (g t)) ∧
    Rate (fun t => max (f t) (g t)) a b := by
  unfold Floor at e
  push Not at e
  obtain ⟨q,k⟩ := e
  have hq : 0 < q := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) k)
  have last : Splice.FiniteChange g (fun t => max (f t) (g t)) :=
    ⟨_,fun _ i => max_eq_right (eventual (localSeries h) r.pos hq k r.floor i)⟩
  refine ⟨?_,last,rate_of_tail (series hg) r (fun _ => le_max_right ..) last⟩
  rw [max_cut h r.pos hq k r.floor le_rfl]
  exact (price ..).maximum hg

def lift (f : ℕ → ℕ) (a b t : ℕ) := max (f t) (roundUp a b t)

theorem ceiling (hb : 0 < b) (a : ℕ) : Rate (roundUp a b) a b := by
  refine ⟨hb,fun _ => (rounded hb).mp le_rfl,b,hb,?_⟩
  simpa only [mul_one,mul_comm] using
    (show a*b = b*roundUp a b (b*1) by rw [rounded_mul hb,mul_one,mul_comm])

theorem least (h : LocalPrice f) (hb : 0 < b) (ha : 2*b < a) (e : ¬Floor f a b) :
    Price (lift f a b) ∧ Rate (lift f a b) a b ∧
    Splice.FiniteChange (roundUp a b) (lift f a b) ∧ f ≤ lift f a b ∧
    ∀ g, f ≤ g → Floor g a b → lift f a b ≤ g := by
  obtain ⟨p,t,r⟩ := higher h (Price.round hb ha) (ceiling hb a) e
  exact ⟨p,r,t,fun _ => le_max_left ..,
    fun g w v s => max_le (w s) ((rounded hb).mpr (v s))⟩

theorem agreement (hb : 0 < b) (f : ℕ → ℕ) (a t : ℕ) :
    lift f a b t = f t ↔ a*t ≤ b*f t := by
  rw [lift,max_eq_left_iff,rounded hb]

theorem admissible (n : ¬∃ q, Best f q) (w : f ≤ g)
    (r : Rate g a b) : ¬ Floor f a b := by
  obtain ⟨t,ht,e⟩ := r.touch
  intro hf
  have u := (hf t).antisymm ((Nat.mul_le_mul_left b (w t)).trans_eq e.symm)
  apply n
  exact (Rate.best (f := f) (a := a) (b := b) ⟨r.pos,hf,t,ht,u⟩).imp
    (fun _ i => i.1)

end FracDenom.Limits
