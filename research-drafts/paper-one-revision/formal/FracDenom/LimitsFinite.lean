/-
Finite implication detects both attainment and exceptional prices below two.
-/
import FracDenom.LimitsProduct
import FracDenom.LowStrict

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings


def Forces (u : ℕ → ℕ) :=
  ∃ L, ∀ f, Price f → Through f u L → f ≤ u

def Greatest (u f : ℕ → ℕ) :=
  Price f ∧ f ≤ u ∧ ∀ g, Price g → g ≤ u → g ≤ f

theorem greatest (h : Forces u) : ∃ f, Greatest u f := by
  obtain ⟨L,e⟩ := h
  exact ⟨_,price u L,e _ (price ..) (fun i hi h => fits u L i hi (by omega)),
    fun g hg hu => pull hg (fun i _ _ => hu i)⟩

theorem empty (hf : Price f) (hl : f t < t) : ∀ i, f i = 0 := by
  obtain ⟨V,i,G,e⟩ := hf
  have : IsEmpty V := ⟨fun x => by
    obtain ⟨A,j,ha,⟨z⟩⟩ := foldPrice.has G t
    exact hl.not_ge (((z.size x).symm.trans_le (card_le_univ _)).trans_eq (ha.trans (e _)))⟩
  intro s
  rw [← e]
  exact Nat.eq_zero_of_le_zero (by simpa using (HasFold.each G s).bound)

theorem edgeless (hf : Price f) (hl : f t < 2*t) : ∀ s, f s ≤ s := by
  classical
  obtain ⟨V,i,G,e⟩ := hf
  have he (x y) (h : G.Adj x y) : False := by
    obtain ⟨A,j,ha,⟨z⟩⟩ := foldPrice.has G t
    have H := card_le_univ (z.colors x ∪ z.colors y)
    rw [card_union_of_disjoint (z.separate h),z.size,z.size,ha,e] at H
    omega
  intro s
  rw [← e]
  exact HasFold.bound ⟨Fin s,inferInstance,Fintype.card_fin _,⟨⟨fun _ => univ,
    by simp,fun x y h => (he x y h).elim⟩⟩⟩

theorem low (hl : u t < 2*t) : Forces u := by
  by_cases h : ∀ s, s ≤ u s
  · exact ⟨t,fun f hf he s =>
      (edgeless hf ((he t (by omega) le_rfl).trans_lt hl) s).trans (h s)⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun f hf he s =>
    (empty hf ((he i (by omega) le_rfl).trans_lt hi) s).trans_le (Nat.zero_le _)⟩

theorem finiteBest (u : ℕ → ℕ) (hl : 0 < L) :
    ∃ t, 0 < t ∧ t ≤ L ∧ ∀ s, 0 < s → s ≤ L → u t * s ≤ t * u s := by
  have hn : (Icc 1 L).Nonempty := ⟨L,mem_Icc.mpr ⟨hl,le_rfl⟩⟩
  obtain ⟨t,ht,e⟩ := exists_min_image _ (fun j => (u j : ℚ)/j) hn
  obtain ⟨a,b⟩ := mem_Icc.mp ht
  refine ⟨t,a,b,fun s hs h => ?_⟩
  have v := (div_le_div_iff₀ (by positivity : (0:ℚ) < t) (by positivity : (0:ℚ) < s)).mp
    (e s (mem_Icc.mpr ⟨hs,h⟩))
  rw [mul_comm t]
  exact_mod_cast v

theorem strict (h : ∀ s, 2*s ≤ u s) (e : ¬∃ q, Best u q) (ht : 0 < t) :
    2*t < u t := by
  refine (h t).lt_of_ne (fun he => e ⟨t,ht,fun s => ?_⟩)
  rw [← he,mul_right_comm,mul_comm _ t]
  exact Nat.mul_le_mul_left _ (h _)

theorem forces_iff : Forces u ↔ (∃ s, u s < 2*s) ∨ ∃ q, Best u q := by
  refine ⟨?_,?_⟩
  · rintro ⟨L,h⟩
    by_contra! hn
    obtain ⟨t,ht,hl,v⟩ := finiteBest u (Nat.succ_pos L)
    have w := Price.round ht (strict hn.1 (by simpa using hn.2) ht)
    have e := h _ w (fun i hi hj => (rounded ht).mpr (v i hi (by omega)))
    exact hn.2 t ⟨ht,fun s => (rounded ht).mp (e s)⟩
  · rintro (⟨s,h⟩|⟨q,h⟩)
    · exact low h
    obtain ⟨N,_,w⟩ := suffice h
    exact ⟨N,fun f hf => (w f (series hf)).mpr⟩

end FracDenom.Limits
