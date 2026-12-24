import GroundTenAllBridge
import HMCoreSlack

namespace StahlFour
namespace GroundTenAll

/-- The one-mark obstruction also recovers ordinary chromatic lower bound. -/
theorem ordinary_from_one_mark : UniformLower 10 1 4 := by
  intro fs hf
  by_cases hb : 4 ≤ fs.length
  · exact hb
  · exfalso
    obtain ⟨gs,hgs,hl⟩ := ground_pad_cover fs 1 3 hf (by omega)
    let x : Fin 10 := 0
    have hc := cover_append_stars gs 1 (fun _ => 0) (unitWeight x) hgs
    have he : (fun i => 0 + unitWeight x i) = unitWeight x := by funext i; simp
    rw [he] at hc
    apply cover_four_exclusion x (gs ++ stars (unitWeight x)) hc
    rw [List.length_append,hl]
    change 3 + weight (unitWeight x) = 4
    rw [weight_unit]

/-- Exact capacity input; isolated from the finite one-mark lower bound.
    The ordinary and marked obstructions are independent of this premise. -/
def ResidualCapacityTen : Prop :=
  ∀ (e : Fin 10 → Nat) (rest : List (Family 10)),
    (∀ g ∈ rest, Nonstar g ∧ Intersecting g) →
    Covers rest 1 e → 210 + 84 * weight e ≤ 75 * rest.length

theorem weight_one_unit (e : Fin 10 → Nat) (x : Fin 10) (he : e x = 1) (hw : weight e ≤ 1) :
    e = unitWeight x := by
  have hz := ground_zero_weight e x
  have hwz : weight (groundZeroAt e x) = 0 := by omega
  funext i
  by_cases hi : i = x
  · subst i; simp [unitWeight,he]
  · have hwi := weight_bound (groundZeroAt e x) i
    rw [hwz] at hwi
    simp [groundZeroAt, hi] at hwi
    simp [unitWeight,hi,hwi]

theorem residual_exclusion (hcap : ResidualCapacityTen) (q : Nat) (hq : 2 ≤ q)
    (e : Fin 10 → Nat) (rest : List (Family 10))
    (hr : ∀ g ∈ rest, Nonstar g ∧ Intersecting g)
    (hc : Covers rest 1 e) (hl : rest.length = 10+weight e-7)
    (hm : ∃ x, e x = q-1) : False := by
  have hp := hcap e rest hr hc
  have hw : weight e ≤ 1 := by omega
  obtain ⟨x,hx⟩ := hm
  have hb := weight_bound e x
  have hx1 : e x = 1 := by omega
  have hunit := weight_one_unit e x hx1 hw
  rw [hunit] at hc hl
  rw [weight_unit] at hl
  exact cover_four_exclusion x rest hc (by omega)

theorem ground_ten_all_folds_of_capacity (hcap : ResidualCapacityTen) : LastResidueLower 10 := by
  intro q
  induction q with
  | zero => intro hq; omega
  | succ r ih =>
    intro hq
    by_cases hr : r = 0
    · subst r
      simpa using ordinary_from_one_mark
    · intro fs hf
      by_cases hb : (r+1)*10-6 ≤ fs.length
      · exact hb
      · have hfold : UniformLower 10 (4*((r+1)-1)-3) (((r+1)-1)*10-6) := by
          simpa using ih (by omega)
        obtain ⟨e,rest,hn,hc,hl,he,hm⟩ :=
          ground_normalize_failure 9 (r+1) (by omega) (by omega)
            (ground_nine_lower (r+1) hq) hfold fs hf (by omega)
        exact False.elim (residual_exclusion hcap (r+1) (by omega) e rest hn hc hl hm)

theorem ground_ten_marked_of_capacity (hcap : ResidualCapacityTen) : MarkedLower 10 :=
  (marked_iff_last_residue (by decide : 8 ≤ 10)).2 (ground_ten_all_folds_of_capacity hcap)

/-- The precise classical Hilton–Milner theorem needed here. -/
def HiltonMilnerTen : Prop :=
  ∀ f : Family 10, Intersecting f → Nonstar f → StahlStructure.familyCard f ≤ 75

theorem capacity_of_HiltonMilner (hm : HiltonMilnerTen) : ResidualCapacityTen := by
  intro e rest hr hc
  have hd := StahlStructure.residual_demand_capacity rest e hc
  have hn : StahlStructure.binom 10 4 = 210 := by decide
  have hn' : StahlStructure.binom (10-1) 3 = 84 := by decide
  rw [hn,hn'] at hd
  have hs := StahlStructure.sum_pointwise_le rest StahlStructure.familyCard (fun _ => 75)
    (fun f hf => hm f (hr f hf).2 (hr f hf).1)
  have hsum : (rest.map (fun _ => (75 : Nat))).sum = 75*rest.length := by
    simpa [Nat.mul_comm] using (const_sum rest (fun _ => true) 75)
  rw [hsum] at hs
  omega

theorem capacity_of_HanKohayakawa (hk : StahlStructure.HanKohayakawaBound 10) : ResidualCapacityTen := by
  intro e rest hr hc
  have hns : ∀ f ∈ rest, ∀ i, ¬ IsStar f i := fun f hf i hi => (hr f hf).1 ⟨i,hi⟩
  have hd := StahlStructure.residual_slack_HK 10 hk rest e hc hns
  have hn : StahlStructure.binom 10 4 = 210 := by decide
  have hn' : StahlStructure.binom (10-1) 3 = 84 := by decide
  have hm : StahlStructure.hmMaximum 10 = 75 := by decide
  rw [hn,hn',hm] at hd
  omega

theorem ground_ten_all_folds_HM (hm : HiltonMilnerTen) : LastResidueLower 10 :=
  ground_ten_all_folds_of_capacity (capacity_of_HiltonMilner hm)

theorem ground_ten_all_folds_HK (hk : StahlStructure.HanKohayakawaBound 10) : LastResidueLower 10 :=
  ground_ten_all_folds_of_capacity (capacity_of_HanKohayakawa hk)

#print axioms ground_ten_all_folds_HM
#print axioms ground_ten_all_folds_HK
#print axioms ordinary_from_one_mark
#print axioms residual_exclusion
#print axioms ground_ten_all_folds_of_capacity
#print axioms ground_ten_marked_of_capacity
end GroundTenAll
end StahlFour

