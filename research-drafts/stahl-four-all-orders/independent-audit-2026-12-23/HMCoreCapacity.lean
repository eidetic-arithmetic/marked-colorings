import HMCoreRepresentation

namespace StahlStructure
open StahlFour

/-- A duplicate-free finite enumeration obtained without assuming
    uniqueness of the pre-existing executable mask generator. -/
def hmDistinct [DecidableEq α] : List α → List α
  | [] => []
  | a::as => if a ∈ as then hmDistinct as else a::hmDistinct as

theorem hmDistinct_mem [DecidableEq α] (a : α) (xs : List α) :
    a ∈ hmDistinct xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [hmDistinct]
  | cons b xs ih =>
    by_cases h : b ∈ xs
    · simp [hmDistinct,h,ih]
      intro he; simpa [he] using h
    · simp [hmDistinct,h,ih]

theorem hmDistinct_nodup [DecidableEq α] (xs : List α) :
    (hmDistinct xs).Nodup := by
  induction xs with
  | nil => simp [hmDistinct]
  | cons a xs ih =>
    by_cases h : a ∈ xs
    · simp [hmDistinct,h,ih]
    · simp [hmDistinct,h,ih,hmDistinct_mem]

noncomputable def hmVertices (n : Nat) : List (FourSet n) := by
  classical
  exact hmDistinct (allFour n)

theorem hmVertices_complete (s : FourSet n) : s ∈ hmVertices n := by
  classical
  simpa [hmVertices,hmDistinct_mem] using allFour_complete s

theorem hmVertices_nodup (n : Nat) : (hmVertices n).Nodup := by
  classical
  exact hmDistinct_nodup _

noncomputable def familyCard (f : Family n) : Nat := (hmVertices n).countP f

theorem familyCard_mono {f g : Family n} (h : Subfamily f g) :
    familyCard f ≤ familyCard g := by
  unfold familyCard
  generalize hmVertices n = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a
    simp only [List.countP_cons]
    cases h1 : f a <;> cases h2 : g a <;> simp_all <;> omega

noncomputable def starAvoid (x : Fin n) (B : FourSet n) : Family n := by
  classical
  exact fun s => decide (s.val x = true ∧ ¬ Meets s B)

theorem starAvoid_mem (x : Fin n) (B s : FourSet n) :
    starAvoid x B s = true ↔ s.val x = true ∧ ¬ Meets s B := by
  classical
  simp [starAvoid]

theorem familyCard_singleton (B : FourSet n) :
    familyCard (fun s => by classical exact decide (s = B)) = 1 := by
  classical
  unfold familyCard
  have h := (hmVertices_nodup n).count (a := B)
  simp only [hmVertices_complete,if_true] at h
  change (hmVertices n).countP (fun s => s == B) = 1 at h
  rw [← h]
  apply List.countP_congr
  intro s hs
  simp [beq_iff_eq]

noncomputable def hmSingleton (B : FourSet n) : Family n := by
  classical
  exact fun s => decide (s = B)

theorem hm_card_point (x : Fin n) (B s : FourSet n) (hx : B.val x = false) :
    (if hmFamily x B s then 1 else 0) + (if starAvoid x B s then 1 else 0) =
      (if star x s then 1 else 0) + (if hmSingleton B s then 1 else 0) := by
  classical
  have hh := hm_mem x B s
  have ha := starAvoid_mem x B s
  by_cases he : s = B
  · subst s
    have hm : hmFamily x B B = true := hh.mpr (Or.inl rfl)
    have ha' : starAvoid x B B = false := by
      cases h : starAvoid x B B
      · rfl
      · have h' := ha.mp h; simp [hx] at h'
    simp [hm,ha',star,hx,hmSingleton]
  · cases hs : s.val x
    · have hm : hmFamily x B s = false := by
        cases h : hmFamily x B s
        · rfl
        · have h' := hh.mp h; simp [he,hs] at h'
      have ha' : starAvoid x B s = false := by
        cases h : starAvoid x B s
        · rfl
        · have h' := ha.mp h; simp [hs] at h'
      simp [hm,ha',star,hs,he,hmSingleton]
    · by_cases hmeet : Meets s B
      · have hm := hh.mpr (Or.inr ⟨hs,hmeet⟩)
        have ha' : starAvoid x B s = false := by
          cases h : starAvoid x B s
          · rfl
          · exact False.elim ((ha.mp h).2 hmeet)
        simp [hm,ha',star,hs,he,hmSingleton]
      · have hm : hmFamily x B s = false := by
          cases h : hmFamily x B s
          · rfl
          · have h' := hh.mp h; simp [he,hmeet] at h'
        have ha' := ha.mpr ⟨hs,hmeet⟩
        simp [hm,ha',star,hs,he,hmSingleton]

/-- The exact cardinal decomposition underlying the HM capacity
    formula: the number of its regular members is exactly the star
    size minus those star members avoiding B; one exceptional member
    is then added. No duplicates and no unknown family capacity enter. -/
theorem hm_capacity_identity (x : Fin n) (B : FourSet n)
    (hx : B.val x = false) :
    familyCard (hmFamily x B) + familyCard (starAvoid x B) =
      familyCard (star x) + 1 := by
  classical
  let singleton : Family n := hmSingleton B
  have hsingle : familyCard singleton = 1 := familyCard_singleton B
  rw [← hsingle]
  unfold familyCard
  generalize hmVertices n = xs
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have hpt := hm_card_point x B s hx
    simp only [List.countP_cons,singleton,hmSingleton,decide_eq_true_eq] at *
    omega

theorem hm_capacity_upper (f : Family n) (x : Fin n) (B : FourSet n)
    (hx : B.val x = false) (h : Subfamily f (hmFamily x B)) :
    familyCard f + familyCard (starAvoid x B) ≤ familyCard (star x) + 1 := by
  have h1 := familyCard_mono h
  have h2 := hm_capacity_identity x B hx
  omega

#print axioms hmVertices_complete
#print axioms hmVertices_nodup
#print axioms familyCard_mono
#print axioms familyCard_singleton
#print axioms hm_card_point
#print axioms hm_capacity_identity
#print axioms hm_capacity_upper
end StahlStructure
