import HMCoreExact
namespace StahlStructure
open StahlFour

def hmDegrees : List Nat := [26,37,100]
def hkDegrees : List Nat := [22,27,38,43,64,85,90]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem degree_sum_exclusion :
    ∀ a ∈ hmDegrees, ∀ b ∈ hmDegrees,
    ∀ z1 ∈ hkDegrees, ∀ z2 ∈ hkDegrees,
    ∀ z3 ∈ hkDegrees, ∀ z4 ∈ hkDegrees,
      a+b+z1+z2+z3+z4 ∈ [192,276] → a = 26 ∧ b = 26 := by decide

theorem hm_degree_member (x y : Fin 11) (B : FourSet 11) (hx : B.val x = false) :
    familyDegree (hmFamily x B) y ∈ hmDegrees := by
  rw [hm_degrees_eleven x y B hx]
  by_cases he : y = x
  · simp [he,hmDegrees]
  · cases h : B.val y <;> simp [he,h,hmDegrees]

theorem some_low_mark (B : FourSet n) (e : Fin n → Nat) (he : weight e = 2) :
    ∃ y, B.val y = true ∧ e y ≤ 1 := by
  classical
  apply Classical.byContradiction
  intro h
  have hh : ∀ y, B.val y = true → 2 ≤ e y := by
    intro y hy
    by_cases hle : e y ≤ 1
    · exact False.elim (h ⟨y,hy,hle⟩)
    · omega
  have hl := sum_pointwise_le (List.finRange n)
    (fun y => if B.val y then 2 else 0)
    (fun y => e y) (by
      intro y _
      cases hy : B.val y
      · simp
      · exact hh y hy)
  rw [const_sum,B.property] at hl
  change 4*2 ≤ weight e at hl
  omega

theorem hm_size_eleven (x : Fin 11) (B : FourSet 11) (hx : B.val x = false) :
    familyCard (hmFamily x B) = 101 := by
  have h := hm_card_formula x B hx
  have h1 : binom (11-5) 3 = 20 := by decide
  have h2 : binom (11-1) 3 = 120 := by decide
  rw [h1,h2] at h
  omega

/-- Actual eleven-point equality obstruction, given the degree spectra
    of each of the four HK-extremal classes.  The sole missing bridge
    in this argument is deriving this degree premise from the precise
    equality templates of Han–Kohayakawa. No headline lower bound is
    assumed. -/
theorem eleven_four_extremal_degrees
    (x1 x2 : Fin 11) (B1 B2 : FourSet 11)
    (hx1 : B1.val x1 = false) (hx2 : B2.val x2 = false)
    (f1 f2 f3 f4 : Family 11) (e : Fin 11 → Nat)
    (he : weight e = 2)
    (hc : Covers [hmFamily x1 B1, hmFamily x2 B2, f1,f2,f3,f4] 1 e)
    (hc1 : familyCard f1 = 92) (hc2 : familyCard f2 = 92)
    (hc3 : familyCard f3 = 92) (hc4 : familyCard f4 = 92)
    (hd1 : ∀ y, familyDegree f1 y ∈ hkDegrees)
    (hd2 : ∀ y, familyDegree f2 y ∈ hkDegrees)
    (hd3 : ∀ y, familyDegree f3 y ∈ hkDegrees)
    (hd4 : ∀ y, familyDegree f4 y ∈ hkDegrees) : False := by
  let fs := [hmFamily x1 B1,hmFamily x2 B2,f1,f2,f3,f4]
  have hcap : (fs.map familyCard).sum = 570 := by
    simp [fs,hm_size_eleven x1 B1 hx1,hm_size_eleven x2 B2 hx2,hc1,hc2,hc3,hc4]
  obtain ⟨y,hy,hyl⟩ := some_low_mark B1 e he
  have hs := exact_degree_eleven fs e hc he hcap y
  have hy' : y ≠ x1 := by
    intro hh
    subst y
    simp_all
  have hd : familyDegree (hmFamily x1 B1) y = 37 := by
    simp [hm_degrees_eleven x1 y B1 hx1,hy',hy]
  have hm : e y = 0 ∨ e y = 1 := by omega
  let a := familyDegree (hmFamily x1 B1) y
  let b := familyDegree (hmFamily x2 B2) y
  let z1 := familyDegree f1 y
  let z2 := familyDegree f2 y
  let z3 := familyDegree f3 y
  let z4 := familyDegree f4 y
  have hsum : a+b+z1+z2+z3+z4 = 192 + 84 * e y := by
    simp only [fs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hs
    change a+(b+(z1+(z2+(z3+z4)))) = _ at hs
    omega
  have hdeg : a+b+z1+z2+z3+z4 ∈ [192,276] := by
    rw [hsum]
    rcases hm with hm | hm <;> simp [hm]
  have hbad := degree_sum_exclusion a (hm_degree_member x1 y B1 hx1)
    b (hm_degree_member x2 y B2 hx2) z1 (hd1 y) z2 (hd2 y) z3 (hd3 y) z4 (hd4 y) hdeg
  change a = 37 at hd
  omega

#print axioms degree_sum_exclusion
#print axioms some_low_mark
#print axioms eleven_four_extremal_degrees
end StahlStructure
