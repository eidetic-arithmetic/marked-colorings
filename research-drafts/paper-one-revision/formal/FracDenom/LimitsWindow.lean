/-
The full range of rational rates and a greatest prefix extension.
-/
import FracDenom.LimitsAbove

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings


structure Extension (f : ℕ → ℕ) (L a b : ℕ) (g : ℕ → ℕ) : Prop where
  price : Price g
  above : f ≤ g
  initial : ∀ t ≤ L, g t = f t
  rate : Rate g a b

def Fits (f : ℕ → ℕ) (L a b : ℕ) :=
  ∀ t, 0 < t → t ≤ L → a*t ≤ b*f t

theorem Extension.fits (w : Extension f L a b g) : Fits f L a b :=
  fun t _ ht => by rw [← w.initial t ht]; exact w.rate.floor _

theorem endpoint (h : LocalPrice f) (n : ¬∃ q, Best f q)
    (hq : 0 < q) (hl : q ≤ L+1) (e : Fits f (L+1) (f q) q) :
    Extension f (L+1) (f q) q (cut f L) := by
  have j : roundUp (f q) q ≤ cut f L := pull (Price.round hq (missed h n hq))
    (fun t ht hp => (rounded hq).mpr (e t ht hp))
  refine ⟨price ..,agrees h L,fun _ i => entry h i,hq,
    fun t => (rounded hq).mp (j t),q,hq,?_⟩
  rw [entry h hl,mul_comm]

theorem top (h : LocalPrice f) (n : ¬∃ q, Best f q) (L : ℕ) :
    ∃ q, 0 < q ∧ q ≤ L+1 ∧ Extension f (L+1) (f q) q (cut f L) := by
  obtain ⟨q,hq,hL,e⟩ := finiteBest f (Nat.succ_pos L)
  exact ⟨q,hq,hL,endpoint h n hq hL e⟩

theorem room_of_miss (h : LocalPrice f) (n : ¬∃ q, Best f q) (e : ¬Floor f a b) :
    2*b < a := by
  by_contra! u
  apply e
  intro t
  rcases eq_zero_or_pos t with rfl|ht
  · simp
  refine (Nat.mul_le_mul_right _ u).trans ?_
  rw [mul_comm 2 b,mul_assoc]
  exact Nat.mul_le_mul_left _ (missed h n ht).le

theorem first (h : LocalPrice f) (n : ¬∃ q, Best f q)
    (hb : 0 < b) (e : ¬Floor f a b) (k : Fits f L a b) :
    Extension f L a b (lift f a b) ∧
    ∀ g, f ≤ g → Floor g a b → lift f a b ≤ g := by
  obtain ⟨p,r,_,w,u⟩ := least h hb (room_of_miss h n e) e
  refine ⟨⟨p,w,fun t ht => (agreement hb ..).mpr ?_,r⟩,u⟩
  rcases eq_zero_or_pos t with rfl|hp
  · simp
  exact k t hp ht

theorem range_iff (h : LocalPrice f) (n : ¬∃ q, Best f q) :
    (∃ g, Extension f L a b g) ↔ 0 < b ∧ ¬Floor f a b ∧ Fits f L a b :=
  ⟨fun ⟨_,w⟩ => ⟨w.rate.pos,admissible n w.above w.rate,w.fits⟩,
    fun ⟨hb,e,k⟩ => ⟨_,(first h n hb e k).1⟩⟩

theorem below (g' : Extension f (L+1) a b g) : g ≤ cut f L :=
  pull g'.price (fun t _ hl => (g'.initial t hl).le)

theorem cap_rate (w : Extension f (L+1) a b g) (x : Extension f (L+1) p q (cut f L)) :
    a*q ≤ b*p :=
  x.rate.compare (fun t => (w.rate.floor t).trans (Nat.mul_le_mul_left _ (below w t)))

theorem at_endpoint (x : Extension f (L+1) p q (cut f L)) (hb : 0 < b)
    (u : a*q = b*p) : Extension f (L+1) a b (cut f L) := by
  obtain ⟨t,ht,e⟩ := x.rate.touch
  refine ⟨x.price,x.above,x.initial,hb,x.rate.least u.le,t,ht,?_⟩
  apply Nat.eq_of_mul_eq_mul_left x.rate.pos
  rw [← mul_assoc,mul_comm q a,u,mul_assoc,e,mul_left_comm]

theorem lower (h : LocalPrice f) (n : ¬∃ q, Best f q)
    (e : f ≤ g) (r : Rate g a b) (L : ℕ) :
    ∃ q, 0 < q ∧ b*f q < a*q ∧ Extension f L (f q) q (lift f (f q) q) ∧
      lift f (f q) q < g := by
  have neg := admissible n e r
  unfold Floor at neg
  push Not at neg
  obtain ⟨i,w⟩ := neg
  have hi : 0 < i := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) w)
  obtain ⟨q,hq,_,j⟩ := finiteBest f (hi.trans_le (le_max_right L i))
  have k : b*f q < a*q := by
    suffices b*f q*i < a*q*i from Nat.lt_of_mul_lt_mul_right this
    calc
      _ = b*(f q*i) := mul_assoc ..
      _ ≤ b*(q*f i) := Nat.mul_le_mul_left _ (j i hi (le_max_right ..))
      _ = q*(b*f i) := mul_left_comm ..
      _ < q*(a*i) := Nat.mul_lt_mul_of_pos_left w hq
      _ = _ := by ring
  have hn : ¬Floor f (f q) q := fun z => n ⟨q,hq,z⟩
  obtain ⟨x,y⟩ := first (L := L) h n hq hn (fun t ht ht' => j t ht (by omega))
  refine ⟨q,hq,k,x,⟨y _ e (r.least (by rw [mul_comm _ b,mul_comm q]; exact k.le)),?_⟩⟩
  intro hg
  exact k.not_ge (x.rate.compare (fun t => (r.floor t).trans (Nat.mul_le_mul_left _ (hg t))))

end FracDenom.Limits
