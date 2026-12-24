import StructureCoreObstruction

namespace StahlStructure
open StahlFour

/-- The actual four-uniform Hilton–Milner family, not just a numerical
    capacity predicate. -/
noncomputable def hmFamily (x : Fin n) (B : FourSet n) : Family n := by
  classical
  exact fun s => decide (s = B ∨ (s.val x = true ∧ Meets s B))

theorem hm_mem (x : Fin n) (B s : FourSet n) :
    hmFamily x B s = true ↔ s = B ∨ (s.val x = true ∧ Meets s B) := by
  classical
  simp [hmFamily]

def HMContained (f : Family n) : Prop :=
  ∃ x B, B.val x = false ∧ Subfamily f (hmFamily x B)

theorem hm_intersecting (x : Fin n) (B : FourSet n) :
    Intersecting (hmFamily x B) := by
  intro s t hs ht
  rcases (hm_mem x B s).mp hs with hs | hs <;>
    rcases (hm_mem x B t).mp ht with ht | ht
  · subst s; subst t
    obtain ⟨i,hi⟩ := four_nonempty B
    exact ⟨i,hi,hi⟩
  · subst s
    exact meets_sym ht.2
  · subst t
    exact hs.2
  · exact ⟨x,hs.1,ht.1⟩

theorem hm_exception (x : Fin n) (B s : FourSet n)
    (hx : B.val x = false) :
    (hmFamily x B s = true ∧ s.val x = false) ↔ s = B := by
  constructor
  · rintro ⟨hs,hsc⟩
    rcases (hm_mem x B s).mp hs with hs | hs
    · exact hs
    · simp_all
  · intro h; subst s
    exact ⟨(hm_mem x B B).mpr (Or.inl rfl), hx⟩

/-- For an intersecting family containing an off-center member B,
    membership in its actual HM template is equivalent to B being the
    unique off-center member. -/
theorem hm_iff_unique_exception (f : Family n) (hf : Intersecting f)
    (x : Fin n) (B : FourSet n) (hx : B.val x = false) (hb : f B = true) :
    Subfamily f (hmFamily x B) ↔
      ∀ s : FourSet n, f s = true → s.val x = false → s = B := by
  constructor
  · intro h s hs hsc
    exact (hm_exception x B s hx).mp ⟨h s hs,hsc⟩
  · intro h s hs
    apply (hm_mem x B s).mpr
    cases hsc : s.val x
    · exact Or.inl (h s hs hsc)
    · exact Or.inr ⟨rfl,hf s B hs hb⟩

theorem hm_centered (f : Family n) (h : HMContained f) :
    ∃ c : CenteredClass n, c.family = f ∧ c.exceptional.val c.center = false := by
  obtain ⟨x,B,hx,h⟩ := h
  refine ⟨⟨x,B,f,?_⟩,rfl,hx⟩
  intro s hs
  rcases (hm_mem x B s).mp (h s hs) with he | he
  · exact Or.inr he
  · exact Or.inl he.1

noncomputable def fullHM (c : CenteredClass n) : CenteredClass n :=
  ⟨c.center,c.exceptional,hmFamily c.center c.exceptional,by
    intro s hs
    rcases (hm_mem c.center c.exceptional s).mp hs with h | h
    · exact Or.inr h
    · exact Or.inl h.1⟩

theorem contained_list_centered (xs : List (Family n))
    (h : ∀ f ∈ xs, HMContained f) :
    ∃ cs : List (CenteredClass n), centralFamilies cs = xs ∧ cs.length = xs.length ∧
      ∀ c ∈ cs, c.exceptional.val c.center = false ∧
        Subfamily c.family (hmFamily c.center c.exceptional) := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons f fs ih =>
    obtain ⟨x,B,hx,hsub⟩ := h f (by simp)
    let c : CenteredClass n := ⟨x,B,f,by
      intro s hs
      rcases (hm_mem x B s).mp (hsub s hs) with he | he
      · exact Or.inr he
      · exact Or.inl he.1⟩
    obtain ⟨cs,hc,hl,hh⟩ := ih (fun g hg => h g (by simp [hg]))
    refine ⟨c::cs,?_,?_,?_⟩
    · simp [centralFamilies,c,← hc]
    · simp [hl]
    · intro d hd
      rcases List.mem_cons.mp hd with he | he
      · subst d; exact ⟨hx,hsub⟩
      · exact hh d he

theorem incidence_enlarge_list (cs : List (CenteredClass n))
    (h : ∀ c ∈ cs, Subfamily c.family (hmFamily c.center c.exceptional))
    (s : FourSet n) :
    incidence (centralFamilies cs) s ≤ incidence (centralFamilies (cs.map fullHM)) s := by
  induction cs with
  | nil => simp [centralFamilies,incidence]
  | cons c cs ih =>
    have ht := ih (fun d hd => h d (by simp [hd]))
    have hc := h c (by simp) s
    simp only [centralFamilies,List.map_cons,incidence,List.countP_cons] at *
    simp only [fullHM]
    cases h1 : c.family s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have h2 := hc h1
      simp only [h2, ↓reduceIte]
      omega

theorem hm_enlargement_preserves (cs : List (CenteredClass n)) (fs : List (Family n))
    (e : Fin n → Nat)
    (h : ∀ c ∈ cs, Subfamily c.family (hmFamily c.center c.exceptional))
    (hc : Covers (centralFamilies cs ++ fs) 1 e) :
    Covers (centralFamilies (cs.map fullHM) ++ fs) 1 e := by
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with hm | hm
    · obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
      obtain ⟨c,_,hcd⟩ := List.mem_map.mp hd
      subst d; subst f
      exact hm_intersecting _ _
    · exact hc.1 f (List.mem_append.mpr (Or.inr hm))
  · intro s
    have hh := incidence_enlarge_list cs h s
    have hd := hc.2 s
    simp only [incidence,List.countP_append] at *
    omega

/-- The eight-point obstruction on genuine HM-contained families. No
    HM classification or extremal-size theorem is a premise. -/
theorem hm_eight_obstruction (hn : 8 ≤ n) (xs : List (Family n))
    (f : Family n) (e : Fin n → Nat)
    (hHM : ∀ g ∈ xs, HMContained g)
    (hc : Covers (xs ++ [f]) 1 e)
    (ht : xs.length + 8 = n + weight e) (hsize : xs.length ≤ 34) : False := by
  obtain ⟨cs,hc',hl,_⟩ := contained_list_centered xs hHM
  rw [← hc'] at hc
  exact eight_point_obstruction hn cs f e hc (by omega) (by omega)

#print axioms hm_intersecting
#print axioms hm_exception
#print axioms hm_iff_unique_exception
#print axioms hm_centered
#print axioms contained_list_centered
#print axioms incidence_enlarge_list
#print axioms hm_enlargement_preserves
#print axioms hm_eight_obstruction
end StahlStructure
