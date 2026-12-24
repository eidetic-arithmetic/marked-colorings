import HMCoreSlack
namespace StahlStructure
open StahlFour

def degreeFamily (f : Family n) (y : Fin n) : Family n :=
  fun s => f s && s.val y

noncomputable def familyDegree (f : Family n) (y : Fin n) : Nat :=
  familyCard (degreeFamily f y)

theorem familyCard_congr {f g : Family n} (h : ∀ s, f s = true ↔ g s = true) :
    familyCard f = familyCard g := by
  unfold familyCard
  exact List.countP_congr (fun s _ => h s)

theorem degree_starIn (w : Mask n) (x y : Fin n) :
    familyDegree (starIn w x) y + familyCard (starIn (withoutPoint w y) x) =
      familyCard (starIn w x) := by
  unfold familyDegree familyCard
  generalize hmVertices n = xs
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have hh := supported_without w s.val y
    simp only [List.countP_cons,degreeFamily,starIn,supportFamily] at *
    have hp (a b c d : Bool) (h : d = true ↔ a = true ∧ c = false) :
        (if a && b && c then 1 else 0 : Nat) + (if d && b then 1 else 0) =
          (if a && b then 1 else 0) := by
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all
    have hpoint := hp (supported w s.val) (s.val x) (s.val y)
      (supported (withoutPoint w y) s.val) hh
    rw [Nat.add_add_add_comm,ih]
    erw [hpoint]
    rfl

theorem degree_starIn_formula (w : Mask n) (x y : Fin n)
    (hxy : x ≠ y) (hx : w x = true) (hy : w y = true) :
    familyDegree (starIn w x) y = binom (maskSize w - 2) 2 := by
  have h := degree_starIn w x y
  have hx' : withoutPoint w y x = true := by simp [withoutPoint,hx,hxy]
  rw [starIn_card _ _ hx',starIn_card _ _ hx] at h
  have hsize := maskSize_without w y hy
  have hpos : 1 ≤ maskSize (withoutPoint w y) := by
    have hh := List.countP_pos_iff.mpr ⟨x,List.mem_finRange x,hx'⟩
    change 0 < maskSize (withoutPoint w y) at hh
    omega
  let m := maskSize (withoutPoint w y) - 1
  have h1 : maskSize w - 1 = m+1 := by omega
  have h2 : maskSize w - 2 = m := by omega
  change familyDegree (starIn w x) y + binom m 3 =
    binom (maskSize w - 1) 3 at h
  rw [h1] at h
  rw [h2]
  change familyDegree (starIn w x) y + binom m 3 = binom m 2 + binom m 3 at h
  omega

theorem degree_starIn_center (w : Mask n) (x : Fin n) :
    familyDegree (starIn w x) x = familyCard (starIn w x) := by
  unfold familyDegree
  apply familyCard_congr
  intro s
  simp [degreeFamily,starIn,Bool.and_assoc]

theorem degree_star_formula (x y : Fin n) (hxy : x ≠ y) :
    familyDegree (star x) y = binom (n-2) 2 := by
  have hh := degree_starIn_formula (fun _ => true) x y hxy rfl rfl
  have he : starIn (fun _ => true) x = star x := by
    funext s
    have ht : supported (fun _ => true) s.val = true := (supported_spec _ _).mpr (by simp)
    simp [starIn,supportFamily,star,ht]
  rw [he] at hh
  simpa [maskSize,List.countP_true] using hh

theorem degree_star_center (x : Fin n) :
    familyDegree (star x) x = familyCard (star x) := by
  unfold familyDegree
  apply familyCard_congr
  intro s; simp [degreeFamily,star]

theorem add_pair_counts (a b c d e f g h : Nat)
    (h1 : a+b = c+d) (h2 : e+f = g+h) :
    (a+e)+(b+f) = (c+g)+(d+h) := by omega

theorem degree_hm_partition (x y : Fin n) (B : FourSet n) (hx : B.val x = false) :
    familyDegree (hmFamily x B) y + familyDegree (starAvoid x B) y =
      familyDegree (star x) y + (if B.val y then 1 else 0) := by
  let singleton := hmSingleton B
  have hsing : familyDegree singleton y = if B.val y then 1 else 0 := by
    cases hy : B.val y
    · have he : degreeFamily singleton y = (fun _ => false) := by
        funext s
        by_cases hs : s = B
        · subst s; simp [degreeFamily,singleton,hmSingleton,hy]
        · simp [degreeFamily,singleton,hmSingleton,hs]
      simp [familyDegree,he,familyCard]
    · have he : degreeFamily singleton y = singleton := by
        funext s
        by_cases hs : s = B
        · subst s; simp [degreeFamily,singleton,hmSingleton,hy]
        · simp [degreeFamily,singleton,hmSingleton,hs]
      rw [familyDegree,he]
      exact familyCard_singleton B
  rw [← hsing]
  unfold familyDegree familyCard
  generalize hmVertices n = xs
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have hpt := hm_card_point x B s hx
    simp only [List.countP_cons,degreeFamily] at *
    have hp (a b c d t : Bool)
        (h : (if a then 1 else 0 : Nat) + (if b then 1 else 0) =
          (if c then 1 else 0) + (if d then 1 else 0)) :
        (if a && t then 1 else 0 : Nat) + (if b && t then 1 else 0) =
        (if c && t then 1 else 0) + (if d && t then 1 else 0) := by
      cases t <;> simp_all
    have hpoint := hp (hmFamily x B s) (starAvoid x B s) (star x s)
      (singleton s) (s.val y) hpt
    exact add_pair_counts _ _ _ _ _ _ _ _ ih hpoint

theorem degree_starAvoid_zero (x y : Fin n) (B : FourSet n) (hy : B.val y = true) :
    familyDegree (starAvoid x B) y = 0 := by
  have he : degreeFamily (starAvoid x B) y = (fun _ => false) := by
    funext s
    cases hs : s.val y
    · simp [degreeFamily,hs]
    · have h : starAvoid x B s = false := by
        cases ht : starAvoid x B s
        · rfl
        · exact False.elim ((starAvoid_mem x B s).mp ht |>.2 ⟨y,hs,hy⟩)
      simp [degreeFamily,h]
  simp [familyDegree,he,familyCard]

theorem degree_starAvoid_card_center (x : Fin n) (B : FourSet n) :
    familyDegree (starAvoid x B) x = familyCard (starAvoid x B) := by
  unfold familyDegree
  apply familyCard_congr
  intro s
  constructor
  · intro h; exact (by simpa [degreeFamily] using h : starAvoid x B s = true ∧ s.val x = true).1
  · intro h
    have ht := (starAvoid_mem x B s).mp h
    simp [degreeFamily,h,ht.1]

theorem degree_starAvoid_other (x y : Fin n) (B : FourSet n)
    (hx : B.val x = false) (hy : B.val y = false) (hxy : x ≠ y) :
    familyDegree (starAvoid x B) y = binom (n-6) 2 := by
  let w : Mask n := fun i => !(B.val i)
  have hw : w x = true := by simp [w,hx]
  have hw' : w y = true := by simp [w,hy]
  have h := degree_starIn_formula w x y hxy hw hw'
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
  have hsize : maskSize w - 2 = n - 6 := by omega
  rwa [hsize] at h

/-- Actual point degree of a full HM family at its center, exceptional
    points, and all remaining points. -/
theorem hm_degrees_eleven (x y : Fin 11) (B : FourSet 11) (hx : B.val x = false) :
    familyDegree (hmFamily x B) y = if y = x then 100 else if B.val y then 37 else 26 := by
  have h := degree_hm_partition x y B hx
  by_cases he : y = x
  · subst y
    rw [degree_star_center,degree_starAvoid_card_center,star_card,starAvoid_card x B hx,hx] at h
    have h1 : binom (11-1) 3 = 120 := by decide
    have h2 : binom (11-5) 3 = 20 := by decide
    rw [h1,h2] at h
    simp only [ite_true]
    simp at h
    omega
  · rw [degree_star_formula x y (Ne.symm he)] at h
    have h1 : binom (11-2) 2 = 36 := by decide
    rw [h1] at h
    cases hy : B.val y
    · rw [degree_starAvoid_other x y B hx hy (Ne.symm he)] at h
      have h2 : binom (11-6) 2 = 10 := by decide
      rw [h2] at h
      simp only [he,hy,Bool.false_eq_true,↓reduceIte] at *
      omega
    · rw [degree_starAvoid_zero x y B hy] at h
      simp only [he,hy,↓reduceIte] at *
      omega

#print axioms degree_star_formula
#print axioms degree_hm_partition
#print axioms hm_degrees_eleven
end StahlStructure
