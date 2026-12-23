/-
A hidden count of one gives the entire spectrum of tight folds
and every eventual shift of the multicoloring price.
-/
import FracDenom.BalanceSlice

open SimpleGraph Finset
namespace FracDenom.Balance
open Excess Halves FixedTrim

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b c w : V}
    {x y d n k : ℕ}

theorem periods (a : V) (hk : 0 < k) (h : ∀ s, TightFold G s ↔ k ∣ s) :
    FirstFold G k ∧ tightGcd G = k ∧
    ∀ r, (∃ T v, Shifts (foldPrice G) T r v) ↔ k ∣ r := by
  have hf := first_of_multiples hk h
  have he : tightGcd G = k := Nat.dvd_antisymm hf.2.1.gcd
    (Nat.dvd_setGcd_iff.mpr fun s hs => (h s).mp hs)
  refine ⟨hf,he,fun r => ?_⟩
  rw [← he]
  exact ⟨fun ⟨_,_,g⟩ => (foldPrice.necessary g).2,fun hd =>
    ⟨_,(foldPrice.by_size a G r).mpr hd⟩⟩

theorem orders (h : Forced G b w n k 1) (hne : b ≠ w) (hk : 0 < k) (hf : HasFold G k n)
    (s : ℕ) : TightFold G s ↔ k ∣ s := by
  have hp := h.price hne hk (by decide) hf
  have he : Two.ConstantEvent G (univ.filter (MeetsBoth {b} {w})) 1 k :=
    fun f hh => h.event hne hk f (hh.trans hp)
  have ht : TightFold G k := ⟨n,hf,by rw [hp,div_mul_cancel₀ _ (by positivity)]⟩
  constructor
  · intro hs
    by_cases hz : s = 0
    · simp [hz]
    exact he.dvd hk (by simp) (by omega) hs
  rintro ⟨i,rfl⟩
  rw [mul_comm]
  exact ht.times _

def Exact (G : SimpleGraph V) (a b : V) (k x y : ℕ) :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, 3*Fintype.card Ω = 8*s →
    ∀ X Y : State Ω s,
    (∃ F : Fold G Ω s, F.colors a = X.val ∧ F.colors b = Y.val) ↔
    k ∣ s ∧ x*s ≤ k*meet X Y ∧ k*meet X Y ≤ y*s

theorem Named.exact (h : Named G a b n k x y) (hk : 0 < k) (hn : 3*n = 8*k)
    (hp : fracChromaticNumber G = 8/3) (ho : ∀ s, TightFold G s ↔ k ∣ s) :
    Exact G a b k x y := by
  intro Ω i _ s he
  have eq (j : ℕ) (hj : s = k*j) : Fintype.card Ω = n*j := by
    rw [hj,← mul_assoc,← hn,mul_assoc] at he
    omega
  by_cases e : k ∣ s
  · obtain ⟨j,hj⟩ := e
    have hi := eq j hj
    subst s
    intro X Y
    rw [h j hi,mul_left_comm x k,mul_left_comm y k,
      mul_le_mul_iff_right₀ hk,mul_le_mul_iff_right₀ hk]
    simp
  intro X Y
  refine iff_of_false ?_ (fun g => e g.1)
  rintro ⟨F,_⟩
  apply e
  apply (ho s).mp
  refine ⟨_,⟨Ω,i,rfl,⟨F⟩⟩,?_⟩
  have he' : (3:ℝ)*Fintype.card Ω = 8*s := by exact_mod_cast he
  rw [hp]
  linarith

end FracDenom.Balance
