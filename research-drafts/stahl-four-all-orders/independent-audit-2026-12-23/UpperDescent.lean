import StahlFour
namespace StahlFour

/-- Recolor a retained name using the earlier names in its ordered palette.
  If both deleted names occur, insert the first absent name.
  If neither occurs, remove the first present name. Otherwise keep the name. -/
def shifted (a b : Family n) (pre : List (Family n)) (f : Family n) : Family n :=
  fun s => if a s && b s then f s || pre.all (fun g => g s)
    else if !a s && !b s then f s && pre.any (fun g => g s)
    else f s

def descentScan (a b : Family n) (pre : List (Family n)) :
    List (Family n) → List (Family n)
  | [] => []
  | f::fs => shifted a b pre f :: descentScan a b (pre++[f]) fs

theorem length_descentScan (a b : Family n) (pre fs : List (Family n)) :
    (descentScan a b pre fs).length = fs.length := by
  induction fs generalizing pre with
  | nil => rfl
  | cons f fs ih => simp [descentScan, ih]

theorem count_descentScan_both (a b : Family n) (pre fs : List (Family n)) (s : FourSet n)
    (ha : a s = true) (hb : b s = true) :
    incidence (descentScan a b pre fs) s =
      incidence fs s + (if pre.all (fun g => g s) && !(fs.all (fun g => g s)) then 1 else 0) := by
  induction fs generalizing pre with
  | nil => simp [descentScan, incidence]
  | cons f fs ih =>
    unfold descentScan
    simp only [incidence, List.countP_cons, shifted, ha, hb, Bool.true_and, ↓reduceIte]
    have hh := ih (pre ++ [f])
    simp only [incidence] at hh
    rw [hh]
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    by_cases hf : f s = true <;> by_cases hp : pre.all (fun g => g s) = true <;> by_cases ht : fs.all (fun g => g s) = true <;> simp [hf,hp,ht] <;> omega

theorem count_descentScan_neither (a b : Family n) (pre fs : List (Family n)) (s : FourSet n)
    (ha : a s = false) (hb : b s = false) :
    incidence (descentScan a b pre fs) s +
      (if !(pre.any (fun g => g s)) && fs.any (fun g => g s) then 1 else 0) =
      incidence fs s := by
  induction fs generalizing pre with
  | nil => simp [descentScan, incidence]
  | cons f fs ih =>
    unfold descentScan
    simp only [incidence, List.countP_cons, shifted, ha, hb, Bool.false_and,
      Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
    have hh := ih (pre ++ [f])
    simp only [incidence, List.any_append, List.any_cons, List.any_nil, Bool.or_false] at hh
    simp only [List.any_cons]
    by_cases hf : f s = true <;> by_cases hp : pre.any (fun g => g s) = true <;> by_cases ht : fs.any (fun g => g s) = true <;> simp [hf,hp,ht] at hh ⊢ <;> omega

theorem count_descentScan_one (a b : Family n) (pre fs : List (Family n)) (s : FourSet n)
    (h : a s ≠ b s) :
    incidence (descentScan a b pre fs) s = incidence fs s := by
  induction fs generalizing pre with
  | nil => rfl
  | cons f fs ih =>
    have hs : shifted a b pre f s = f s := by
      cases ha : a s <;> cases hb : b s <;> simp [ha,hb] at h ⊢ <;> simp [shifted,ha,hb]
    change incidence (shifted a b pre f :: descentScan a b (pre++[f]) fs) s = incidence (f::fs) s
    simp only [incidence,List.countP_cons,hs]
    have hh := ih (pre++[f])
    simp only [incidence] at hh
    rw [hh]


/-- If a name is inserted at s, it conflicts with no retained name at t. -/
theorem shifted_new_intersects (a b : Family n) (pre : List (Family n)) (f : Family n)
    (hia : Intersecting a) (hib : Intersecting b)
    (hip : ∀ g ∈ pre, Intersecting g)
    (s t : FourSet n) (hfs : f s = false)
    (hs : shifted a b pre f s = true) (ht : shifted a b pre f t = true) :
    ∃ i : Fin n, s.val i = true ∧ t.val i = true := by
  have hnew : a s = true ∧ b s = true ∧ pre.all (fun g => g s) = true := by
    cases h1 : a s <;> cases h2 : b s <;> simp [shifted,h1,h2,hfs] at hs ⊢
    exact hs
  by_cases h1 : a t = true
  · exact hia s t hnew.1 h1
  by_cases h2 : b t = true
  · exact hib s t hnew.2.1 h2
  have h1' : a t = false := Bool.eq_false_iff.mpr h1
  have h2' : b t = false := Bool.eq_false_iff.mpr h2
  have hp : pre.any (fun g => g t) = true := by
    simp [shifted,h1',h2'] at ht
    exact List.any_eq_true.mpr ht.2
  obtain ⟨g,hg,hgt⟩ := List.any_eq_true.mp hp
  exact hip g hg s t (List.all_eq_true.mp hnew.2.2 g hg) hgt

theorem shifted_intersecting (a b : Family n) (pre : List (Family n)) (f : Family n)
    (hia : Intersecting a) (hib : Intersecting b)
    (hip : ∀ g ∈ pre, Intersecting g) (hif : Intersecting f) :
    Intersecting (shifted a b pre f) := by
  intro s t hs ht
  by_cases hfs : f s = true
  · by_cases hft : f t = true
    · exact hif s t hfs hft
    · obtain ⟨i,hi1,hi2⟩ := shifted_new_intersects a b pre f hia hib hip t s
        (Bool.eq_false_iff.mpr hft) ht hs
      exact ⟨i,hi2,hi1⟩
  · exact shifted_new_intersects a b pre f hia hib hip s t
      (Bool.eq_false_iff.mpr hfs) hs ht

theorem descentScan_intersecting (a b : Family n) (pre fs : List (Family n))
    (hia : Intersecting a) (hib : Intersecting b) (hip : ∀ g ∈ pre, Intersecting g)
    (hif : ∀ g ∈ fs, Intersecting g) :
    ∀ g ∈ descentScan a b pre fs, Intersecting g := by
  induction fs generalizing pre with
  | nil => simp [descentScan]
  | cons f fs ih =>
    intro g hg
    simp only [descentScan,List.mem_cons] at hg
    have hf : Intersecting f := hif f (List.mem_cons.mpr (Or.inl rfl))
    rcases hg with rfl | hg
    · exact shifted_intersecting a b pre f hia hib hip hf
    · apply ih (pre++[f]) _ (fun g h => hif g (List.mem_cons.mpr (Or.inr h))) g hg
      intro g hg
      simp only [List.mem_append,List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hip g hg
      · exact hf


/-- Remove two names from an actual palette, reducing the guaranteed
    uniform demand by exactly one, with no new conflicts. -/
theorem two_name_descent_cons (a b : Family n) (fs : List (Family n))
    (base : Nat) (hb : 2 ≤ base)
    (hsize : base+1 ≤ (a::b::fs).length)
    (hc : Covers (a::b::fs) base (fun _ => 0)) :
    Covers (descentScan a b [] fs) (base-1) (fun _ => 0) := by
  constructor
  · exact descentScan_intersecting a b [] fs
      (hc.1 a (by simp)) (hc.1 b (by simp)) (by simp)
      (fun g hg => hc.1 g (by simp [hg]))
  · intro s
    have hh := hc.2 s
    rw [marked_const] at hh ⊢
    simp only [Nat.mul_zero, Nat.add_zero] at hh ⊢
    have ho : incidence (a::b::fs) s =
        incidence fs s + (if a s then 1 else 0) + (if b s then 1 else 0) := by
      simp only [incidence, List.countP_cons]
      omega
    rw [ho] at hh
    by_cases ha : a s = true
    · by_cases hb' : b s = true
      · have hw := count_descentScan_both a b [] fs s ha hb'
        by_cases hf : fs.all (fun g => g s) = true
        · have hfull : incidence fs s = fs.length :=
            List.countP_eq_length.mpr (List.all_eq_true.mp hf)
          simp [hf] at hw
          simp at hsize
          omega
        · simp [hf] at hw
          simp [ha,hb'] at hh
          omega
      · have hw := count_descentScan_one a b [] fs s (by simp [ha,hb'])
        simp [ha,hb'] at hh
        omega
    · by_cases hb' : b s = true
      · have hw := count_descentScan_one a b [] fs s (by simp [ha,hb'])
        simp [ha,hb'] at hh
        omega
      · have hw := count_descentScan_neither a b [] fs s
          (Bool.eq_false_iff.mpr ha) (Bool.eq_false_iff.mpr hb')
        simp [ha,hb'] at hh
        simp at hw
        split at hw <;> omega

def firstFour (n : Nat) : Mask n := fun i => decide (i.val < 4)
def nextFour (n : Nat) : Mask n := fun i => decide (4 ≤ i.val ∧ i.val < 8)

theorem count_firstFour (n : Nat) (hn : 8 ≤ n) :
    (List.finRange n).countP (firstFour n) = 4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 7
    · subst n; decide
    · have h8 : 8 ≤ n := by omega
      rw [List.finRange_succ_last,List.countP_append,List.countP_map]
      have hcomp : firstFour (n+1) ∘ Fin.castSucc = firstFour n := by rfl
      rw [hcomp, ih h8]
      simp [firstFour,Fin.last,show ¬ n < 4 by omega]

theorem count_nextFour (n : Nat) (hn : 8 ≤ n) :
    (List.finRange n).countP (nextFour n) = 4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 7
    · subst n; decide
    · have h8 : 8 ≤ n := by omega
      rw [List.finRange_succ_last,List.countP_append,List.countP_map]
      have hcomp : nextFour (n+1) ∘ Fin.castSucc = nextFour n := by rfl
      rw [hcomp, ih h8]
      simp [nextFour,Fin.last,show ¬ n < 8 by omega]

/-- A fixed pair of disjoint vertices gives the two-fold cardinality bound. -/
theorem disjoint_incidence_bound (fs : List (Family n)) (s t : FourSet n)
    (hd : ∀ i, ¬(s.val i = true ∧ t.val i = true))
    (hi : ∀ f ∈ fs, Intersecting f) :
    incidence fs s + incidence fs t ≤ fs.length := by
  induction fs with
  | nil => simp [incidence]
  | cons f fs ih =>
    have h := ih (fun g hg => hi g (List.mem_cons.mpr (Or.inr hg)))
    have hnot : ¬(f s = true ∧ f t = true) := by
      intro hh
      obtain ⟨i,his,hit⟩ := hi f (List.mem_cons.mpr (Or.inl rfl)) s t hh.1 hh.2
      exact hd i ⟨his,hit⟩
    simp only [incidence,List.countP_cons,List.length_cons] at h ⊢
    by_cases hs : f s = true <;> by_cases ht : f t = true <;>
      simp [hs,ht] at hnot ⊢ <;> omega

theorem two_fold_cardinality (n base : Nat) (hn : 8 ≤ n) (fs : List (Family n))
    (hc : Covers fs base (fun _ => 0)) :
    2*base ≤ fs.length := by
  let s : FourSet n := ⟨firstFour n,count_firstFour n hn⟩
  let t : FourSet n := ⟨nextFour n,count_nextFour n hn⟩
  have hd : ∀ i, ¬(s.val i = true ∧ t.val i = true) := by
    intro i hh
    simp [s,t,firstFour,nextFour] at hh
    omega
  have h := disjoint_incidence_bound fs s t hd hc.1
  have hs := hc.2 s
  have ht := hc.2 t
  rw [marked_const] at hs ht
  omega

theorem two_name_descent (n base : Nat) (hn : 8 ≤ n) (hb : 2 ≤ base)
    (fs : List (Family n)) (hc : Covers fs base (fun _ => 0)) :
    ∃ gs : List (Family n), Covers gs (base-1) (fun _ => 0) ∧
      gs.length + 2 = fs.length := by
  have hlen := two_fold_cardinality n base hn fs hc
  match fs with
  | [] => simp at hlen; omega
  | [a] => simp at hlen; omega
  | a::b::rest =>
    refine ⟨descentScan a b [] rest, two_name_descent_cons a b rest base hb (by omega) hc, ?_⟩
    rw [length_descentScan]
    simp


theorem iterated_two_name_descent (n base r : Nat) (hn : 8 ≤ n) (hr : r < base)
    (fs : List (Family n)) (hc : Covers fs base (fun _ => 0)) :
    ∃ gs : List (Family n), Covers gs (base-r) (fun _ => 0) ∧
      gs.length + 2*r = fs.length := by
  induction r generalizing base fs with
  | zero => exact ⟨fs, by simpa using hc, by simp⟩
  | succ r ih =>
    obtain ⟨ys,hy,hly⟩ := two_name_descent n base hn (by omega) fs hc
    obtain ⟨zs,hz,hlz⟩ := ih (base-1) (by omega) ys hy
    exact ⟨zs, by simpa only [show base-1-r = base-(r+1) by omega] using hz, by omega⟩

theorem uniform_star_cover (n q : Nat) :
    Covers (stars (n:=n) (fun _ => q)) (4*q) (fun _ => 0) ∧
      (stars (n:=n) (fun _ => q)).length = q*n := by
  constructor
  · constructor
    · exact starsFrom_intersecting _ _
    · intro s
      have hi : incidence (stars (fun _ => q)) s = 4*q := by
        unfold stars
        rw [incidence_starsFrom]
        exact marked_const q s
      rw [marked_const, hi]
      omega
  · unfold stars
    rw [length_starsFrom]
    change weight (n:=n) (fun _ => q) = q*n
    rw [weight_const,Nat.mul_comm]

/-- Explicit upper construction in the true palette model, including arbitrary
    point weights. The stars contribute qn colors; the descent removes 2r. -/
theorem affine_palette_upper (n q r : Nat) (hn : 8 ≤ n) (hq : 1 ≤ q) (hr : r < 4)
    (e : Fin n → Nat) :
    ∃ fs : List (Family n), Covers fs (4*q-r) e ∧
      fs.length = q*n-2*r+weight e := by
  obtain ⟨hc,hl⟩ := uniform_star_cover n q
  obtain ⟨gs,hg,hlg⟩ :=
    iterated_two_name_descent n (4*q) r hn (by omega) _ hc
  have he := cover_append_stars gs (4*q-r) (fun _ => 0) e hg
  have hh : Covers (gs ++ stars e) (4*q-r) e := by simpa using he
  refine ⟨gs ++ stars e, hh, ?_⟩
  simp only [List.length_append,stars,length_starsFrom,weight] at ⊢
  omega

/-- All lower residues follow from the last one by the actual descent. -/
theorem stahl_lower_from_last (n : Nat) (hn : 8 ≤ n) (hlast : LastResidueLower n) :
    StahlLower n := by
  intro q r hq hr fs hc
  obtain ⟨gs,hg,hlg⟩ :=
    iterated_two_name_descent n (4*q-r) (3-r) hn (by omega) fs hc
  have hh : Covers gs (4*q-3) (fun _ => 0) := by
    simpa only [show 4*q-r-(3-r) = 4*q-3 by omega] using hg
  have h := hlast q hq gs hh
  have hqn := Nat.mul_le_mul_right n hq
  simp at hqn
  omega

/-- Padding augments any marks to their total, which is itself a legitimate
    uniform instance at an increased value of q. -/
theorem affine_palette_lower_from_last (n q r : Nat) (hn : 8 ≤ n) (hq : 1 ≤ q)
    (hr : r < 4) (hlast : LastResidueLower n) (e : Fin n → Nat)
    (fs : List (Family n)) (hc : Covers fs (4*q-r) e) :
    q*n-2*r+weight e ≤ fs.length := by
  let p := weight e
  have hqn := Nat.mul_le_mul_right n hq
  simp at hqn
  apply marked_lower_from_uniform n (4*q-r) (q*n-2*r) p e (weight_bound e) _ fs hc
  have h := stahl_lower_from_last n hn hlast (q+p) r (by omega) hr
  have hb : 4*(q+p)-r = (4*q-r)+4*p := by omega
  have hp : (q+p)*n-2*r = (q*n-2*r)+n*p := by
    rw [Nat.add_mul,Nat.mul_comm p n]
    omega
  rw [hb,hp] at h
  exact h

/-- Full equality conditional on the genuine last-residue lower statement.
    Its premise is the remaining graph theorem, not a numerical inequality. -/
theorem stahl_marked_exact_from_last (n : Nat) (hn : 8 ≤ n) (hlast : LastResidueLower n)
    (q r : Nat) (hq : 1 ≤ q) (hr : r < 4) (e : Fin n → Nat) :
    (∃ fs : List (Family n), Covers fs (4*q-r) e ∧
      fs.length = q*n-2*r+weight e) ∧
    (∀ fs : List (Family n), Covers fs (4*q-r) e →
      q*n-2*r+weight e ≤ fs.length) := by
  exact ⟨affine_palette_upper n q r hn hq hr e,
    fun fs hc => affine_palette_lower_from_last n q r hn hq hr hlast e fs hc⟩

/-- The matching case n=8 follows directly from a disjoint vertex pair. -/
theorem matching_last : LastResidueLower 8 := by
  intro q hq fs hc
  have h := two_fold_cardinality 8 (4*q-3) (by decide) fs hc
  omega

theorem stahl_eight_exact (q r : Nat) (hq : 1 ≤ q) (hr : r < 4) (e : Fin 8 → Nat) :
    (∃ fs : List (Family 8), Covers fs (4*q-r) e ∧
      fs.length = q*8-2*r+weight e) ∧
    (∀ fs : List (Family 8), Covers fs (4*q-r) e →
      q*8-2*r+weight e ≤ fs.length) :=
  stahl_marked_exact_from_last 8 (by decide) matching_last q r hq hr e

#print axioms shifted_intersecting
#print axioms descentScan_intersecting
#print axioms count_descentScan_both
#print axioms count_descentScan_neither
#print axioms count_descentScan_one
#print axioms two_name_descent_cons
#print axioms two_fold_cardinality
#print axioms two_name_descent
#print axioms iterated_two_name_descent
#print axioms uniform_star_cover
#print axioms affine_palette_upper
#print axioms stahl_lower_from_last
#print axioms affine_palette_lower_from_last
#print axioms stahl_marked_exact_from_last
#print axioms matching_last
#print axioms stahl_eight_exact

end StahlFour
