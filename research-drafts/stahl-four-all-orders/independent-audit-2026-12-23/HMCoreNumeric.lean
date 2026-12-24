import HMCoreMasks
namespace StahlStructure
open StahlFour

theorem supported_spec (w s : Mask n) :
    supported w s = true ↔ ∀ i, s i = true → w i = true := by
  simp only [supported,List.all_eq_true,List.mem_finRange,forall_const,
    Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h i hi
    rcases h i with h | h
    · simp_all
    · exact h
  · intro h i
    cases hs : s i
    · exact Or.inl rfl
    · exact Or.inr (h i hs)

def supportFamily (w : Mask n) : Family n := fun s => supported w s.val

def withoutPoint (w : Mask n) (x : Fin n) : Mask n := fun i => w i && !(i == x)

def starIn (w : Mask n) (x : Fin n) : Family n :=
  fun s => supportFamily w s && s.val x

theorem supportCard_eq (w : Mask n) :
    familyCard (supportFamily w) = binom (maskSize w) 4 := by
  rw [← countAllowed_eq_binom]
  unfold familyCard
  rw [hmVertices_eq_allFour,allFour,List.countP_filterMap]
  unfold countAllowed
  apply List.countP_congr
  intro s hs
  unfold maybeFour
  have hsize : (List.finRange n).countP s = 4 ↔ maskSize s = 4 := Iff.rfl
  by_cases h : maskSize s = 4
  · simp [dif_pos (hsize.mpr h),h,supportFamily] <;> rfl
  · simp [dif_neg (fun h' => h (hsize.mp h')),h]

theorem supported_without (w s : Mask n) (x : Fin n) :
    supported (withoutPoint w x) s = true ↔ supported w s = true ∧ s x = false := by
  rw [supported_spec,supported_spec]
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := h i hi
      simp only [withoutPoint,Bool.and_eq_true] at hh
      exact hh.1
    · cases hs : s x
      · rfl
      · have hh := h x hs
        simp [withoutPoint] at hh
  · rintro ⟨h,hx⟩ i hi
    have hi' : i ≠ x := by
      intro he
      subst i; simp_all
    simp [withoutPoint,h i hi,hi']

theorem starIn_partition_point (w : Mask n) (x : Fin n) (s : FourSet n) :
    (if starIn w x s then 1 else 0) + (if supportFamily (withoutPoint w x) s then 1 else 0) =
      (if supportFamily w s then 1 else 0) := by
  have hh := supported_without w s.val x
  unfold starIn supportFamily
  cases h1 : supported w s.val <;> cases h2 : s.val x <;>
    cases h3 : supported (withoutPoint w x) s.val <;> simp_all

theorem starIn_partition_count (w : Mask n) (x : Fin n) :
    familyCard (starIn w x) + familyCard (supportFamily (withoutPoint w x)) =
      familyCard (supportFamily w) := by
  unfold familyCard
  generalize hmVertices n = xs
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have hpt := starIn_partition_point w x s
    simp only [List.countP_cons] at *
    omega

theorem maskSize_without (w : Mask n) (x : Fin n) (hx : w x = true) :
    maskSize w = maskSize (withoutPoint w x) + 1 := by
  unfold maskSize
  have hcount := (List.nodup_finRange n).count (a := x)
  simp only [List.mem_finRange,ite_true] at hcount
  change (List.finRange n).countP (fun i => i == x) = 1 at hcount
  rw [← hcount]
  generalize List.finRange n = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.countP_cons,withoutPoint] at *
    by_cases he : i = x
    · subst i
      simp [hx]
      omega
    · have hb : (i == x) = false := by simpa using he
      simp only [hb, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

theorem starIn_card (w : Mask n) (x : Fin n) (hx : w x = true) :
    familyCard (starIn w x) = binom (maskSize w - 1) 3 := by
  have h := starIn_partition_count w x
  rw [supportCard_eq,supportCard_eq,maskSize_without w x hx] at h
  rw [maskSize_without w x hx]
  simp only [Nat.add_sub_cancel]
  change familyCard (starIn w x) + binom (maskSize (withoutPoint w x)) 4 =
    binom (maskSize (withoutPoint w x)) 3 + binom (maskSize (withoutPoint w x)) 4 at h
  omega

theorem star_card (x : Fin n) : familyCard (star x) = binom (n-1) 3 := by
  have h := starIn_card (fun _ => true) x rfl
  have hsize : maskSize (fun _ : Fin n => true) = n := by
    simp [maskSize,List.countP_true]
  rw [hsize] at h
  have he : starIn (fun _ => true) x = star x := by
    funext s
    have ht : supported (fun _ => true) s.val = true := (supported_spec _ _).mpr (by simp)
    simp [starIn,supportFamily,star,ht]
  simpa [he] using h

theorem supported_complement (B s : FourSet n) :
    supported (fun i => !(B.val i)) s.val = true ↔ ¬ Meets s B := by
  rw [supported_spec]
  constructor
  · intro h hm
    obtain ⟨i,hs,hb⟩ := hm
    have ht := h i hs
    simp [hb] at ht
  · intro h i hi
    cases hb : B.val i
    · rfl
    · exact False.elim (h ⟨i,hi,hb⟩)

theorem starAvoid_card (x : Fin n) (B : FourSet n) (hx : B.val x = false) :
    familyCard (starAvoid x B) = binom (n-5) 3 := by
  let w : Mask n := fun i => !(B.val i)
  have hw : w x = true := by simp [w,hx]
  have h := starIn_card w x hw
  have hsum := countP_split (List.finRange n) B.val
  rw [B.property,List.length_finRange] at hsum
  change 4 + maskSize w = n at hsum
  have he : starIn w x = starAvoid x B := by
    funext s
    apply Bool.eq_iff_iff.mpr
    change (supported w s.val && s.val x) = true ↔ starAvoid x B s = true
    rw [Bool.and_eq_true,starAvoid_mem]
    exact (and_comm.trans (and_congr_right fun _ => supported_complement B s))
  rw [he] at h
  have hsize : maskSize w - 1 = n - 5 := by omega
  rw [hsize] at h
  exact h

/-- Actual Hilton-Milner capacity, in the usual binomial formula,
    uniformly over every permitted center and exceptional four-set. -/
theorem hm_card_formula (x : Fin n) (B : FourSet n) (hx : B.val x = false) :
    familyCard (hmFamily x B) + binom (n-5) 3 = binom (n-1) 3 + 1 := by
  have h := hm_capacity_identity x B hx
  rwa [star_card,starAvoid_card x B hx] at h

theorem hm_card_ten (x : Fin 10) (B : FourSet 10) (hx : B.val x = false) :
    familyCard (hmFamily x B) = 75 := by
  have h := hm_card_formula x B hx
  have ha : binom (10-5) 3 = 10 := by decide
  have hb : binom (10-1) 3 = 84 := by decide
  rw [ha,hb] at h
  omega

theorem hm_contained_capacity_ten (f : Family 10) (h : HMContained f) :
    familyCard f ≤ 75 := by
  obtain ⟨x,B,hx,hs⟩ := h
  have h1 := familyCard_mono hs
  rwa [hm_card_ten x B hx] at h1

#print axioms supportCard_eq
#print axioms star_card
#print axioms starAvoid_card
#print axioms hm_card_formula
#print axioms hm_card_ten
#print axioms hm_contained_capacity_ten
end StahlStructure
