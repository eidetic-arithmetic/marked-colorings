/-
For a coprime count, the specified fold is the first optimal one,
as well as the least eventual period. Already at the fixed price
eight thirds it can grow exponentially.
-/
import FracDenom.DyadWindow
import FracDenom.PriceBound
import FracDenom.TreeOptimal

open SimpleGraph Finset
namespace FracDenom.Dyad

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {p k j N t : ℕ}

theorem Pin.orders (h : Pin G x y p k j) (hk : 0 < k) (hc : Nat.Coprime j k) (s : ℕ) :
    TightFold G s ↔ k ∣ s := by
  have he : Two.ConstantEvent G (univ.filter (MeetsBoth {x} {y})) j k :=
    fun f hf => (h.optimal f hf).2.2
  have ht : TightFold G k := ⟨p,h.fold,by rw [h.price,div_mul_cancel₀ _ (by positivity)]⟩
  constructor
  · intro hs
    by_cases hz : s = 0
    · simp [hz]
    exact he.dvd hk hc (by omega) hs
  rintro ⟨i,rfl⟩
  rw [mul_comm]
  exact ht.times _

theorem Pin.period (h : Pin G x y p k j) (hk : 0 < k) (hc : Nat.Coprime j k) :
    FirstFold G k ∧ tightGcd G = k ∧
    ∀ d, (∃ T w, Shifts (foldPrice G) T d w) ↔ k ∣ d := by
  have hf := first_of_multiples hk (h.orders hk hc)
  have hp := tightGcd_pos G
  obtain ⟨N,hn⟩ := tight_eventually G
  have hl : N ≤ N*tightGcd G := Nat.le_mul_of_pos_right _ hp
  have h₁ := (h.orders hk hc _).mp (hn _ hl (dvd_mul_left ..))
  have h₂ := (h.orders hk hc _).mp (hn _ (le_trans
    hl (Nat.le_add_right _ (tightGcd G))) (dvd_add (dvd_mul_left ..) (dvd_refl _)))
  have he : tightGcd G = k := Nat.dvd_antisymm hf.2.1.gcd
    ((Nat.dvd_add_right h₁).mp h₂)
  refine ⟨hf,he,fun d => ?_⟩
  rw [← he]
  exact ⟨fun ⟨_,_,h⟩ => (foldPrice.necessary h).2,fun hd =>
    ⟨_,(foldPrice.by_size x G d).mpr hd⟩⟩

theorem fixed_price (hn : 1196+720*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (x y : Fin N),
      Pin G x y (32*2^t) (12*2^t) 1 ∧ fracChromaticNumber G = 8/3 ∧
      FirstFold G (12*2^t) ∧ tightGcd G = 12*2^t ∧
      (∀ d, (∃ T w, Shifts (foldPrice G) T d w) ↔ 12*2^t ∣ d) ∧
      (∀ s, TightFold G s ↔ 12*2^t ∣ s) := by
  obtain ⟨G,x,y,h⟩ := window (p := 8) (q := 3) (u := t) (x := 1) (by decide) (by decide)
    (by decide) (by decide) (by simp) (by have : 0 < (2:ℕ)^t := pow_pos (by decide) t; omega) hn
  rw [← mul_assoc,← mul_assoc] at h
  change Pin G x y (32*2^t) (12*2^t) 1 at h
  obtain ⟨hf,hg,hh⟩ := h.period (by positivity) (by simp)
  refine ⟨G,x,y,h,?_,hf,hg,hh,h.orders (by positivity) (by simp)⟩
  rw [h.price]; push_cast; field_simp; ring

theorem period_bound [Nonempty V] (h : TreewidthLE G t) :
    (tightGcd G : ℝ) ≤ Real.exp (treewidthConstantSharp t * Fintype.card V) := by
  obtain ⟨k,hk,hb,ht,_⟩ := Tree.common h
  exact le_trans (by exact_mod_cast Nat.le_of_dvd hk ht.gcd) hb

end FracDenom.Dyad
