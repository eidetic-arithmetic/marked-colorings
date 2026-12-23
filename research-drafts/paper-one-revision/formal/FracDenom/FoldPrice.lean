/-
The minimum palette sequence is subadditive and its prices are sums
of prices of bounded orders. A slice of a minimum palette realizes
the corresponding summand, with all memberships fixed.
-/
import FracDenom.PriceSeries
import FracDenom.Reach

open Finset SimpleGraph
namespace FracDenom
variable {V Ω : Type} {G : SimpleGraph V} {s n q t : ℕ}

noncomputable def foldPrice (G : SimpleGraph V) (s : ℕ) := sInf { n | HasFold G s n }

lemma HasFold.bound (h : HasFold G s n) : foldPrice G s ≤ n :=
  Nat.sInf_le (s := { n | HasFold G s n }) h

lemma LeastFold.eq (h : LeastFold G s n) : foldPrice G s = n :=
  le_antisymm h.1.bound (h.2 _ (Nat.sInf_mem (s := { m | HasFold G s m }) ⟨_,h.1⟩))

variable [Fintype V]

theorem HasFold.each (G : SimpleGraph V) (s : ℕ) : HasFold G s (s*Fintype.card V) := by
  have he : HasFold G 1 (Fintype.card V) :=
    ⟨V,inferInstance,rfl,⟨⟨fun v => {v},fun _ => card_singleton _,fun v w e =>
      disjoint_singleton.mpr e.ne⟩⟩⟩
  simpa using he.mul s

namespace foldPrice
theorem has (G : SimpleGraph V) (s : ℕ) : HasFold G s (foldPrice G s) :=
  Nat.sInf_mem (s := {n | HasFold G s n}) ⟨_,HasFold.each _ _⟩

theorem least (G : SimpleGraph V) (s : ℕ) : LeastFold G s (foldPrice G s) :=
  ⟨has _ _,fun _ h => h.bound⟩

theorem le : foldPrice G s ≤ n ↔ HasFold G s n :=
  ⟨(has _ _).pad,HasFold.bound⟩

theorem series (G : SimpleGraph V) : PriceSeries (foldPrice G) :=
  ⟨Nat.eq_zero_of_le_zero (HasFold.zero G 0).bound,fun _ _ => ((has _ _).add (has _ _)).bound⟩

variable [DecidableEq V]

theorem lower (G : SimpleGraph V) (s : ℕ) :
    fracChromaticNumber G * s ≤ (foldPrice G s : ℝ) := by
  by_cases hs : 0 < s
  · exact (le_div_iff₀ (by positivity : (0:ℝ) < s)).mp ((has _ _).ratio hs)
  · simp [show s=0 by omega]

theorem tight_iff : TightFold G q ↔ (foldPrice G q : ℝ) = fracChromaticNumber G * q := by
  refine ⟨?_,fun h => ⟨_,has _ _,h⟩⟩
  rintro ⟨n,hn,he⟩
  exact le_antisymm (le_trans (by exact_mod_cast hn.bound) he.le) (lower _ _)

variable [DecidableEq Ω] [Fintype Ω] {f : Fold G Ω s} {S : Finset Ω}

omit [DecidableEq V] in
theorem part (a : V) (h : f.Part S t) (hm : Fintype.card Ω = foldPrice G s) :
    PriceSeries.Slice (foldPrice G) s t ∧ foldPrice G t = S.card ∧
      foldPrice G (s-t) = Fintype.card Ω - S.card := by
  have hle := f.whole.mono h (subset_univ _) a
  have hc : S.card ≤ Fintype.card Ω := card_le_univ S
  have hp := h.hasFold.bound
  have he := (f.whole.sdiff h (subset_univ _)).hasFold.bound
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at he
  have hl := (series G).add t (s-t)
  rw [Nat.add_sub_of_le hle] at hl
  exact ⟨⟨hle,by omega⟩,by omega,by omega⟩

theorem pieces (a : V) (G : SimpleGraph V) :
    PriceSeries.Pieces (foldPrice G) (atomBound (Fintype.card V)) := by
  classical
  intro t ht
  obtain ⟨A,i,hn,⟨g⟩⟩ := has G t
  have hp : 0 < (univ : Finset A).card := ht.trans_le (g.whole.le a)
  obtain ⟨T,-,hl,hb,u,hg⟩ := g.whole.small a hp
  obtain ⟨he,hu,-⟩ := part a hg hn
  have hu' : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,(series G).zero] at hu
    omega
  have := (hg.le a).trans hb
  exact ⟨t-u,he.flip,by omega,by omega⟩

theorem mult (hq : TightFold G q) (k : ℕ) : foldPrice G (k*q) = k*foldPrice G q := by
  apply le_antisymm ((series G).mult_le k q)
  have h := lower G (k*q)
  rw [Nat.cast_mul,mul_left_comm,← tight_iff.mp hq] at h
  exact_mod_cast h

/-- The small residue of any given minimum palette has tight complement. -/
theorem compact (a : V) (f : Fold G Ω s) (hm : Fintype.card Ω = foldPrice G s)
    (hq : 0 < q) (ht : TightFold G q) :
    ∃ U : Finset Ω, ∃ u, f.Part U u ∧ q ∣ s-u ∧
      U.card ≤ (q-1)*atomBound (Fintype.card V) ∧
      f.Part (univ \ U) (s-u) ∧ (((univ \ U).card : ℕ) : ℝ) = fracChromaticNumber G * (s-u : ℕ) := by
  obtain ⟨U,u,h,hd,hb⟩ := f.residue a hq
  refine ⟨U,u,h,hd,hb,f.whole.sdiff h (subset_univ _),?_⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,← (part a h hm).2.2]
  obtain ⟨k,hk⟩ := hd
  rw [hk,mul_comm q,mult ht,Nat.cast_mul,tight_iff.mp ht,Nat.cast_mul,mul_left_comm]

end foldPrice
end FracDenom
