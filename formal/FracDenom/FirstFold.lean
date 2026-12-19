/-
The least positive fold attaining the fractional ratio. Its sharp
realization cost holds even when no pair of vertices is prescribed.
-/
import FracDenom.DirectForcing
import FracDenom.HigherFolds

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {b q s : ℕ}

def TightFold (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ n : ℕ, HasFold G s n ∧ (n : ℝ) = fracChromaticNumber G * s

def FirstFold (G : SimpleGraph V) (q : ℕ) : Prop :=
  0 < q ∧ TightFold G q ∧ ∀ s, 0 < s → TightFold G s → q ≤ s

theorem tightFold_int (hχ : fracChromaticNumber G = b) :
    TightFold G s ↔ Nonempty (IntColoring G b s) := by
  rw [← hasFold_mul_iff]
  constructor
  · rintro ⟨n,hn,he⟩
    rw [hχ] at he
    have : n = b*s := by exact_mod_cast he
    exact this ▸ hn
  · exact fun h => ⟨_,h,by rw [hχ,Nat.cast_mul]⟩

theorem hasFold_of_multiset (w : Finset V → ℕ) (hi : ∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V))
    (hc : ∀ v, s ≤ ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I) :
    HasFold G s (∑ I, w I) := by
  let n := ∑ I, w I
  obtain ⟨g,hg,hP⟩ := list_of_counts w (rfl : ∑ I, w I = n)
  let C : V → Finset (Fin n) := fun v => univ.filter fun k => v ∈ g k
  have hd : ∀ ⦃v u⦄, G.Adj v u → Disjoint (C v) (C u) := by
    intro v u e; rw [Finset.disjoint_left]
    intro k hv hu
    exact hi _ (hg k) (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hu).2 e.ne e
  obtain ⟨f,-⟩ := Fold.trim C (s := s) (fun v => by
    unfold C; rw [hP (fun J => v ∈ J)]; exact hc v) hd
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨f⟩⟩

lemma clear_weights (f : FracColoring G) (hq : 0 < q)
    (hf : ∀ I, ∃ p : ℤ, f.w I = p / q) :
    ∃ w : Finset V → ℕ, ∀ I, (w I : ℝ) = f.w I * q := by
  choose p hp using hf
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨fun I => (p I).toNat,fun I => ?_⟩
  have he := (div_eq_iff hqr.ne').mp (hp I).symm
  have hn : 0 ≤ p I := by
    have : (0 : ℝ) ≤ p I := he.symm ▸ mul_nonneg (f.nonneg I) hqr.le
    exact_mod_cast this
  rw [← he]
  exact_mod_cast Int.toNat_of_nonneg hn

/-- The determinant bound controls a whole optimal coloring, hence a
fold realizing the optimum, at every fractional chromatic number. -/
theorem small_tight_fold (G : SimpleGraph V) :
    ∃ q : ℕ, 0 < q ∧ TightFold G q ∧ q^2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨f,hf,q,hq,-,hN,hw⟩ := exists_optimal_common_denominator G
  obtain ⟨w,he⟩ := clear_weights f hq hw
  refine ⟨q,hq,⟨∑ I, w I,hasFold_of_multiset w ?_ ?_,?_⟩,hN⟩
  · intro I hi
    by_contra hn
    have : (w I : ℝ) = 0 := by rw [he,f.indep I hn,zero_mul]
    exact hi (by exact_mod_cast this)
  · intro v
    have h := mul_le_mul_of_nonneg_right (f.cover v) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    rw [one_mul, Finset.sum_mul] at h
    simp_rw [← he] at h
    exact_mod_cast h
  · rw [Nat.cast_sum,← hf,FracColoring.weight,Finset.sum_mul]
    exact Finset.sum_congr rfl fun I _ => he I

theorem FirstFold.bound (h : FirstFold G q) : q^2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨d,hd,ht,hN⟩ := small_tight_fold G
  exact (Nat.pow_le_pow_left (h.2.2 d hd ht) 2).trans hN

theorem FirstFold.cost (h : FirstFold G q) (hN : 2 ≤ Fintype.card V) :
    Base3.forcingSize q ≤ 4 * (Fintype.card V : ℝ) :=
  Base3.forcingSize_lower hN h.1 h.bound

theorem first_of_multiples (hq : 0 < q) (h : ∀ s, TightFold G s ↔ q ∣ s) : FirstFold G q :=
  ⟨hq,(h q).mpr (dvd_refl q),fun s hs he => Nat.le_of_dvd hs ((h s).mp he)⟩

namespace Direct

theorem Forces.tight {a v : V} {p : ℕ} (h : Forces G a v p q) (hq : 0 < q)
    (hc : p.Coprime q) (s : ℕ) : TightFold G s ↔ q ∣ s :=
  (tightFold_int (b := 3) (by simpa using h.chi)).trans (h.scales hq hc s)

/-- A marked graph of optimal order already attains the sharp unmarked
cost, in a connected graph of maximum degree four. -/
theorem first_fold (q : ℕ) (hq : 0 < q) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      H.Connected ∧ (∀ v, TriangleAt H v) ∧ fracChromaticNumber H = 3 ∧ DegLE H 4 ∧
      FirstFold H q ∧ (∀ s, TightFold H s ↔ q ∣ s) ∧
      (Fintype.card U : ℝ) ≤ Base3.uniformConstant * Base3.forcingSize q := by
  obtain ⟨U,j,k,H,a,v,h,hN⟩ := exact_mass3 1 q hq hq
  have ht := h.tight hq (Nat.coprime_one_left q)
  exact ⟨U,j,k,H,h.connected,h.triangles,h.chi,h.degree,first_of_multiples hq ht,ht,hN⟩

end Direct
end FracDenom
