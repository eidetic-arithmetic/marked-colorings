import StahlFour

namespace StahlStructure
open StahlFour

/-- Disjoint masks, using actual four-set vertices. -/
def Disjoint (s t : FourSet n) : Prop :=
  ∀ i, ¬(s.val i = true ∧ t.val i = true)

theorem four_nonempty (s : FourSet n) : ∃ i, s.val i = true := by
  have h : 0 < (List.finRange n).countP s.val := by rw [s.property]; decide
  obtain ⟨i, _, hi⟩ := List.countP_pos_iff.mp h
  exact ⟨i, hi⟩

theorem pair_incidence (fs : List (Family n)) (s t : FourSet n)
    (hd : Disjoint s t) (hf : ∀ f ∈ fs, Intersecting f) :
    incidence fs s + incidence fs t ≤ fs.length := by
  induction fs with
  | nil => simp [incidence]
  | cons f fs ih =>
    have htail := ih (fun g hg => hf g (by simp [hg]))
    have hbad : ¬(f s = true ∧ f t = true) := by
      intro h
      obtain ⟨i, hi⟩ := hf f (by simp) s t h.1 h.2
      exact hd i hi
    simp only [incidence,List.countP_cons,List.length_cons] at *
    cases h1 : f s <;> cases h2 : f t <;> simp_all <;> omega

/-- Cardinality-certified four-mask from four distinct listed ground points. -/
def nodeMask (xs : List (Fin n)) : Mask n := fun i => xs.contains i

theorem nodeMask_card (xs : List (Fin n)) (h : xs.Nodup) :
    (List.finRange n).countP (nodeMask xs) = xs.length := by
  rw [List.countP_eq_length_filter]
  let ys := (List.finRange n).filter (nodeMask xs)
  have hn : ys.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  have h1 : ys ⊆ xs := by
    intro i hi
    exact List.contains_iff_mem.mp (List.mem_filter.mp hi).2
  have h2 : xs ⊆ ys := by
    intro i hi
    exact List.mem_filter.mpr ⟨List.mem_finRange i,List.contains_iff_mem.mpr hi⟩
  exact Nat.le_antisymm (hn.length_le_of_subset h1) (h.length_le_of_subset h2)

def fromNodes (xs : List (Fin n)) (h : xs.Nodup) (hl : xs.length = 4) : FourSet n :=
  ⟨nodeMask xs, (nodeMask_card xs h).trans hl⟩

theorem fromNodes_mem (xs : List (Fin n)) (h : xs.Nodup) (hl : xs.length = 4) (i : Fin n) :
    (fromNodes xs h hl).val i = true ↔ i ∈ xs :=
  List.contains_iff_mem

theorem nodup_map_injective (j : α → β) (hj : Function.Injective j)
    (xs : List α) (h : xs.Nodup) : (xs.map j).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact h.1 ((hj he) ▸ hy)

/-- A complementary pair partitions its reference mask. -/
def Partitions (w : Mask n) (s t : FourSet n) : Prop :=
  Disjoint s t ∧ ∀ i, (s.val i || t.val i) = w i

def maskWeight (w : Mask n) (e : Fin n → Nat) : Nat :=
  ((List.finRange n).map (fun i => if w i then e i else 0)).sum

theorem marked_partition {w : Mask n} (s t : FourSet n) (h : Partitions w s t)
    (e : Fin n → Nat) : marked e s + marked e t = maskWeight w e := by
  unfold marked maskWeight
  rw [← sum_map_add]
  congr 1
  apply List.map_inj_left.mpr
  intro i _
  have hi := h.2 i
  have hd := h.1 i
  cases hs : s.val i <;> cases ht : t.val i <;> cases hw : w i <;>
    simp_all

/-- A pair meeting every member of a genuine family. -/
def PairTransversal (f : Family n) (a b : Fin n) : Prop :=
  ∀ s, f s = true → s.val a = true ∨ s.val b = true

def Meets (s t : FourSet n) : Prop :=
  ∃ i, s.val i = true ∧ t.val i = true

def MaximalIntersecting (f : Family n) : Prop :=
  Intersecting f ∧ ∀ s : FourSet n, (∀ t, f t = true → Meets s t) → f s = true

theorem contains_transversal (f : Family n) (hf : MaximalIntersecting f)
    (a b : Fin n) (hab : PairTransversal f a b)
    (s : FourSet n) (ha : s.val a = true) (hb : s.val b = true) : f s = true := by
  apply hf.2
  intro t ht
  rcases hab t ht with h | h
  · exact ⟨a,ha,h⟩
  · exact ⟨b,hb,h⟩

/-- Exactly the equivalence used for the two-traces obstruction: all
    off-center members contain a,b iff both x-a and x-b are transversals. -/
theorem off_center_equiv (f : Family n) (x a b : Fin n) :
    (∀ s, f s = true → s.val x = false → s.val a = true ∧ s.val b = true) ↔
      PairTransversal f x a ∧ PairTransversal f x b := by
  constructor
  · intro h
    constructor <;> intro s hs
    · cases hx : s.val x
      · exact Or.inr (h s hs hx).1
      · exact Or.inl rfl
    · cases hx : s.val x
      · exact Or.inr (h s hs hx).2
      · exact Or.inl rfl
  · intro h s hs hx
    have ha := h.1 s hs
    have hb := h.2 s hs
    simp [hx] at ha hb
    exact ⟨ha,hb⟩

/-- All edges of a pairwise intersecting simple graph share a center
    or lie among the three edges of one triangle. This is a theorem
    over an arbitrary vertex type, without any graph assumptions hidden. -/
def Touch {α : Type} (a b c d : α) : Prop :=
  a = c ∨ a = d ∨ b = c ∨ b = d

theorem edge_star_or_triangle {α : Type} [Inhabited α] (G : α → α → Prop)
    (sym : ∀ a b, G a b → G b a)
    (simple : ∀ a b, G a b → a ≠ b)
    (inter : ∀ a b c d, G a b → G c d → Touch a b c d) :
    (∃ x, ∀ a b, G a b → a = x ∨ b = x) ∨
      (∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        G x y ∧ G x z ∧ G y z ∧
        ∀ a b, G a b →
          ((a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z))) := by
  classical
  by_cases empty : ∃ a b, G a b
  · obtain ⟨x,y,hxy⟩ := empty
    by_cases hs : ∀ a b, G a b → a = x ∨ b = x
    · exact Or.inl ⟨x,hs⟩
    by_cases ht : ∀ a b, G a b → a = y ∨ b = y
    · exact Or.inl ⟨y,ht⟩
    simp only [Classical.not_forall, not_or] at hs ht
    obtain ⟨a,b,hab,hax,hbx⟩ := hs
    obtain ⟨c,d,hcd,hcy,hdy⟩ := ht
    have h1 := inter x y a b hxy hab
    have h2 := inter x y c d hxy hcd
    have hyx : y ≠ x := Ne.symm (simple _ _ hxy)
    have h3 : ∃ z, z ≠ x ∧ z ≠ y ∧ G y z := by
      rcases h1 with h | h | h | h
      · exact False.elim (hax h.symm)
      · exact False.elim (hbx h.symm)
      · subst a; exact ⟨b,hbx,Ne.symm (simple _ _ hab),hab⟩
      · subst b; exact ⟨a,hax,simple _ _ hab,sym _ _ hab⟩
    have h4 : ∃ w, w ≠ x ∧ w ≠ y ∧ G x w := by
      rcases h2 with h | h | h | h
      · subst c; exact ⟨d,Ne.symm (simple _ _ hcd),hdy,hcd⟩
      · subst d; exact ⟨c,simple _ _ hcd,hcy,sym _ _ hcd⟩
      · exact False.elim (hcy h.symm)
      · exact False.elim (hdy h.symm)
    obtain ⟨z,hzx,hzy,hyz⟩ := h3
    obtain ⟨w,hwx,hwy,hxw⟩ := h4
    have he := inter y z x w hyz hxw
    unfold Touch at he
    have hwz : w = z := by
      rcases he with h | h | h | h
      · exact False.elim (hyx h)
      · exact False.elim (hwy h.symm)
      · exact False.elim (hzx h)
      · exact h.symm
    subst w
    refine Or.inr ⟨x,y,z,simple _ _ hxy,Ne.symm hzx,Ne.symm hzy,hxy,hxw,hyz,?_⟩
    intro a b hab
    have hxy' := inter x y a b hxy hab
    have hxz' := inter x z a b hxw hab
    have hyz' := inter y z a b hyz hab
    unfold Touch at *
    constructor
    · apply Classical.byContradiction; intro h
      simp only [not_or] at h
      obtain ⟨ha1,ha2,ha3⟩ := h
      have h1 : x = b ∨ y = b := by
        rcases hxy' with e | e | e | e
        · exact False.elim (ha1 e.symm)
        · exact Or.inl e
        · exact False.elim (ha2 e.symm)
        · exact Or.inr e
      rcases h1 with e | e <;> subst b
      · rcases hyz' with e | e | e | e
        · exact ha2 e.symm
        · exact hyx e
        · exact ha3 e.symm
        · exact hzx e
      · rcases hxz' with e | e | e | e
        · exact ha1 e.symm
        · exact (simple _ _ hxy) e
        · exact ha3 e.symm
        · exact hzy e
    · apply Classical.byContradiction; intro h
      simp only [not_or] at h
      obtain ⟨hb1,hb2,hb3⟩ := h
      have h1 : x = a ∨ y = a := by
        rcases hxy' with e | e | e | e
        · exact Or.inl e
        · exact False.elim (hb1 e.symm)
        · exact Or.inr e
        · exact False.elim (hb2 e.symm)
      rcases h1 with e | e <;> subst a
      · rcases hyz' with e | e | e | e
        · exact hyx e
        · exact hb2 e.symm
        · exact hzx e
        · exact hb3 e.symm
      · rcases hxz' with e | e | e | e
        · exact (simple _ _ hxy) e
        · exact hb1 e.symm
        · exact hzy e
        · exact hb3 e.symm
  · exact Or.inl ⟨default,fun a b h => False.elim (empty ⟨a,b,h⟩)⟩

#print axioms pair_incidence
#print axioms nodeMask_card
#print axioms marked_partition
#print axioms off_center_equiv
#print axioms edge_star_or_triangle
end StahlStructure

namespace StahlStructure
open StahlFour

theorem countP_split (xs : List α) (p : α → Bool) :
    xs.countP p + xs.countP (fun i => !(p i)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons,List.length_cons]
    cases h : p x <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte] <;> omega

theorem at_least_four (xs : List α) (h : 4 ≤ xs.length) :
    ∃ a b c d tail, xs = a :: b :: c :: d :: tail := by
  cases xs with
  | nil => simp at h
  | cons a ys =>
    cases ys with
    | nil => simp at h
    | cons b zs =>
      cases zs with
      | nil => simp at h
      | cons c ts =>
        cases ts with
        | nil => simp at h
        | cons d tail => exact ⟨a,b,c,d,tail,rfl⟩

/-- In a ground set of size at least eight, two disjoint pairs have
    disjoint extensions to four-sets. The construction uses four fresh
    ground points; their existence is proved from the actual finRange. -/
theorem disjoint_pair_extensions (hn : 8 ≤ n) (a b c d : Fin n)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ s t : FourSet n, s.val a = true ∧ s.val b = true ∧
      t.val c = true ∧ t.val d = true ∧ Disjoint s t := by
  let xs := [a,b,c,d]
  have hxs : xs.Nodup := by
    simp [xs,List.nodup_cons,hab,hcd,hac,had,hbc,hbd]
  have hc : (List.finRange n).countP (nodeMask xs) = 4 := nodeMask_card xs hxs
  let ys := (List.finRange n).filter (fun i => !(nodeMask xs i))
  have hys : ys.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  have hp := countP_split (List.finRange n) (nodeMask xs)
  rw [List.length_finRange,hc,List.countP_eq_length_filter] at hp
  change 4 + ys.length = n at hp
  obtain ⟨u,v,w,z,tail,he⟩ := at_least_four ys (by omega)
  have hy_not (i : Fin n) (hi : i ∈ ys) : i ∉ xs := by
    intro hh
    have hm := (List.mem_filter.mp hi).2
    have hs : nodeMask xs i = true := List.contains_iff_mem.mpr hh
    simp [hs] at hm
  have hu : u ∈ ys := by simp [he]
  have hv : v ∈ ys := by simp [he]
  have hw : w ∈ ys := by simp [he]
  have hz : z ∈ ys := by simp [he]
  have hu' := hy_not u hu
  have hv' := hy_not v hv
  have hw' := hy_not w hw
  have hz' := hy_not z hz
  simp [xs] at hu' hv' hw' hz'
  rw [he] at hys
  simp only [List.nodup_cons,List.mem_cons,not_or] at hys
  have huv : u ≠ v := hys.1.1
  have huw : u ≠ w := hys.1.2.1
  have huz : u ≠ z := hys.1.2.2.1
  have hvw : v ≠ w := hys.2.1.1
  have hvz : v ≠ z := hys.2.1.2.1
  have hwz : w ≠ z := hys.2.2.1.1
  have hs : [a,b,u,v].Nodup := by
    simp [List.nodup_cons,hab,Ne.symm hu'.1,Ne.symm hu'.2.1,
      Ne.symm hv'.1,Ne.symm hv'.2.1,huv]
  have ht : [c,d,w,z].Nodup := by
    simp [List.nodup_cons,hcd,Ne.symm hw'.2.2.1,Ne.symm hw'.2.2.2,
      Ne.symm hz'.2.2.1,Ne.symm hz'.2.2.2,hwz]
  refine ⟨fromNodes _ hs rfl,fromNodes _ ht rfl,?_,?_,?_,?_,?_⟩
  · exact (fromNodes_mem _ hs rfl a).mpr (by simp)
  · exact (fromNodes_mem _ hs rfl b).mpr (by simp)
  · exact (fromNodes_mem _ ht rfl c).mpr (by simp)
  · exact (fromNodes_mem _ ht rfl d).mpr (by simp)
  · intro i hi
    have h1 := (fromNodes_mem _ hs rfl i).mp hi.1
    have h2 := (fromNodes_mem _ ht rfl i).mp hi.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1 h2
    rcases h1 with e | e | e | e <;> subst i <;>
      simp_all
    · rcases h2 with e | e
      · exact hw'.1 e.symm
      · exact hz'.1 e.symm
    · rcases h2 with e | e
      · exact hw'.2.1 e.symm
      · exact hz'.2.1 e.symm

def PairGraph (f : Family n) (a b : Fin n) : Prop :=
  a ≠ b ∧ PairTransversal f a b

theorem pair_graph_sym (f : Family n) (a b : Fin n) (h : PairGraph f a b) :
    PairGraph f b a := ⟨Ne.symm h.1,fun s hs => (h.2 s hs).symm⟩

theorem transversals_intersect (hn : 8 ≤ n) (f : Family n) (hf : MaximalIntersecting f)
    (a b c d : Fin n) (hab : PairGraph f a b) (hcd : PairGraph f c d) :
    Touch a b c d := by
  classical
  apply Classical.byContradiction
  intro h
  simp only [Touch,not_or] at h
  obtain ⟨s,t,ha,hb,hc,hd,hdj⟩ :=
    disjoint_pair_extensions hn a b c d hab.1 hcd.1 h.1 h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨i,hi⟩ := hf.1 s t
    (contains_transversal _ hf _ _ hab.2 _ ha hb)
    (contains_transversal _ hf _ _ hcd.2 _ hc hd)
  exact hdj i hi

/-- The actual pair-transversal graph of a maximal intersecting family
    on four-sets is a star or a triangle, as in pair_transversals.tex. -/
theorem transversal_star_or_triangle (hn : 8 ≤ n) (f : Family n)
    (hf : MaximalIntersecting f) :
    (∃ x, ∀ a b, PairGraph f a b → a = x ∨ b = x) ∨
      (∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        PairGraph f x y ∧ PairGraph f x z ∧ PairGraph f y z ∧
        ∀ a b, PairGraph f a b →
          ((a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z))) := by
  letI : Inhabited (Fin n) := ⟨⟨0,by omega⟩⟩
  exact edge_star_or_triangle (PairGraph f) (pair_graph_sym f) (fun _ _ h => h.1)
    (transversals_intersect hn f hf)

#print axioms disjoint_pair_extensions
#print axioms transversals_intersect
#print axioms transversal_star_or_triangle

end StahlStructure

