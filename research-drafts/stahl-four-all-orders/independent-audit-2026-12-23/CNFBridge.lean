import RUP
import StahlFour

namespace StahlCNF
open StahlRUP

/-- All k-element selections from a list (index selections, not values). -/
def selections : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (selections k xs).map (x::·) ++ selections (k+1) xs

theorem selections_sound (k : Nat) (xs ys : List α)
    (h : ys ∈ selections k xs) : ys.length = k ∧ List.Sublist ys xs := by
  induction xs generalizing k ys with
  | nil =>
    cases k <;> simp [selections] at h
    simp [h]
  | cons x xs ih =>
    cases k with
    | zero => simp [selections] at h; simp [h]
    | succ k =>
      simp only [selections, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs,hz,he⟩ | h
      · obtain ⟨hl, hs⟩ := ih k zs hz
        subst ys
        exact ⟨by simp [hl], List.Sublist.cons_cons x hs⟩
      · obtain ⟨hl, hs⟩ := ih (k+1) ys h
        exact ⟨hl, List.Sublist.cons x hs⟩

def positive (ys : List Nat) : Clause := ys.map (fun i => (i,true))
def negative (ys : List Nat) : Clause := ys.map (fun i => (i,false))

def exactBlock (vars : List Nat) (d : Nat) : List Clause :=
  (selections (vars.length-d+1) vars).map positive ++
  (selections (d+1) vars).map negative

theorem positive_sound (v : Valuation) (xs ys : List Nat) (d : Nat)
    (hd : xs.countP v = d) (h : ys ∈ selections (xs.length-d+1) xs) :
    Satisfies v (positive ys) := by
  have ⟨hlen, hs⟩ := selections_sound _ _ _ h
  by_cases hh : ∃ i ∈ ys, v i = true
  · obtain ⟨i, hi, ht⟩ := hh
    exact ⟨(i,true), List.mem_map.mpr ⟨i,hi,rfl⟩, ht⟩
  · exfalso
    have hfalse : ys.countP (fun i => !v i) = ys.length := by
      apply List.countP_eq_length.mpr
      intro i hi
      cases he : v i with
      | false => rfl
      | true => exact False.elim (hh ⟨i,hi,he⟩)
    have hsub := hs.countP_le (p := fun i => !v i)
    rw [hfalse, hlen] at hsub
    have htotal := List.length_eq_countP_add_countP v (l := xs)
    have hneg : (fun i => decide (¬ v i = true)) = (fun i => !v i) := by
      funext i; cases v i <;> rfl
    rw [hneg, hd] at htotal
    have hdle : d ≤ xs.length := by omega
    omega

theorem negative_sound (v : Valuation) (xs ys : List Nat) (d : Nat)
    (hd : xs.countP v = d) (h : ys ∈ selections (d+1) xs) :
    Satisfies v (negative ys) := by
  have ⟨hlen, hs⟩ := selections_sound _ _ _ h
  by_cases hh : ∃ i ∈ ys, v i = false
  · obtain ⟨i, hi, ht⟩ := hh
    exact ⟨(i,false), List.mem_map.mpr ⟨i,hi,rfl⟩, ht⟩
  · exfalso
    have htrue : ys.countP v = ys.length := by
      apply List.countP_eq_length.mpr
      intro i hi
      cases he : v i with
      | false => exact False.elim (hh ⟨i,hi,he⟩)
      | true => rfl
    have hsub := hs.countP_le (p := v)
    rw [htrue, hlen, hd] at hsub
    omega

theorem exactBlock_sound (v : Valuation) (xs : List Nat) (d : Nat)
    (hd : xs.countP v = d) :
    ∀ c ∈ exactBlock xs d, Satisfies v c := by
  intro c hc
  simp only [exactBlock, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨ys,hy,he⟩ | ⟨ys,hy,he⟩
  · subst c
    exact positive_sound v xs ys d hd hy
  · subst c
    exact negative_sound v xs ys d hd hy

/-- Keep at most d true entries, leaving the same row length. -/
def trim : Nat → List Bool → List Bool
  | _, [] => []
  | d, false::xs => false :: trim d xs
  | 0, true::xs => false :: trim 0 xs
  | d+1, true::xs => true :: trim d xs

theorem trim_length (d : Nat) (xs : List Bool) : (trim d xs).length = xs.length := by
  induction xs generalizing d with
  | nil => cases d <;> rfl
  | cons x xs ih => cases x <;> cases d <;> simp [trim, ih]

theorem trim_count (d : Nat) (xs : List Bool) :
    (trim d xs).countP id = min d (xs.countP id) := by
  induction xs generalizing d with
  | nil => cases d <;> simp [trim]
  | cons x xs ih =>
    cases x <;> cases d <;>
      simp [trim, ih] <;> omega

theorem trim_true (d : Nat) (xs : List Bool) (i : Nat)
    (ht : (trim d xs)[i]? = some true) : xs[i]? = some true := by
  induction xs generalizing d i with
  | nil => simp [trim] at ht
  | cons x xs ih =>
    cases x <;> cases d <;> cases i <;> simp [trim] at ht ⊢
    all_goals try solve | exact ih _ _ ht

def rowBits (fs : List (StahlFour.Family n)) (s : StahlFour.FourSet n) : List Bool :=
  fs.map (fun f => f s)

theorem rowBits_count (fs : List (StahlFour.Family n)) (s : StahlFour.FourSet n) :
    (rowBits fs s).countP id = StahlFour.incidence fs s := by
  simp only [rowBits, StahlFour.incidence, List.countP_map, Function.comp_def, id_eq]

theorem trimmed_cover_exact (fs : List (StahlFour.Family n)) (s : StahlFour.FourSet n)
    (d : Nat) (h : d ≤ StahlFour.incidence fs s) :
    (trim d (rowBits fs s)).countP id = d := by
  rw [trim_count, rowBits_count, Nat.min_eq_left h]

/-- Conflict safety after independent row trimming. -/
theorem trimmed_conflict_safe (fs : List (StahlFour.Family n))
    (h : ∀ f ∈ fs, StahlFour.Intersecting f)
    (s t : StahlFour.FourSet n)
    (disjoint : ∀ i : Fin n, ¬(s.val i = true ∧ t.val i = true))
    (ds dt c : Nat) :
    ¬ ((trim ds (rowBits fs s))[c]? = some true ∧
       (trim dt (rowBits fs t))[c]? = some true) := by
  intro ⟨hs, ht⟩
  have hss := trim_true ds (rowBits fs s) c hs
  have htt := trim_true dt (rowBits fs t) c ht
  simp only [rowBits, List.getElem?_map] at hss htt
  cases hf : fs[c]? with
  | none => simp [hf] at hss
  | some f =>
    simp [hf] at hss htt
    obtain ⟨i, hi⟩ := h f (List.mem_of_getElem? hf) s t hss htt
    exact disjoint i hi

/-- DIMACS indices agree with the archived generator: b*i+c+1. -/
def var (b i c : Nat) : Nat := b*i+c+1

def valuation (b : Nat) (rows : List (List Bool)) : Valuation :=
  fun v => ((rows[(v-1)/b]?).getD [])[(v-1)%b]?.getD false

theorem valuation_var (b i c : Nat) (hb : 0 < b) (hc : c < b)
    (rows : List (List Bool)) (row : List Bool) (hr : rows[i]? = some row) :
    valuation b rows (var b i c) = row[c]?.getD false := by
  unfold valuation var
  have he : b*i+c+1-1 = c+b*i := by omega
  rw [he, Nat.add_mul_div_left c i hb, Nat.div_eq_of_lt hc, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, hr]
  rfl

def rowVars (b i : Nat) : List Nat := (List.range b).map (var b i)

theorem row_truth_count (b i : Nat) (hb : 0 < b)
    (rows : List (List Bool)) (row : List Bool) (hr : rows[i]? = some row)
    (hlen : row.length = b) :
    (rowVars b i).countP (valuation b rows) = row.countP id := by
  have hlist : (rowVars b i).map (valuation b rows) = row := by
    apply List.ext_getElem
    · simp [rowVars, hlen]
    · intro j hj hj'
      simp only [rowVars, List.getElem_map, List.getElem_range]
      have hlt : j < b := by simpa [hlen] using hj'
      rw [valuation_var b i j hb hlt rows row hr]
      rw [List.getElem?_eq_getElem hj']
      rfl
  have he := congrArg (List.countP id) hlist
  simpa [List.countP_map, Function.comp_def] using he

def conflictClause (b i j c : Nat) : Clause := [(var b i c,false),(var b j c,false)]

theorem conflictClause_sound (b i j c : Nat) (hb : 0 < b) (hc : c < b)
    (rows : List (List Bool)) (a d : List Bool)
    (ha : rows[i]? = some a) (hd : rows[j]? = some d)
    (h : ¬(a[c]? = some true ∧ d[c]? = some true)) :
    Satisfies (valuation b rows) (conflictClause b i j c) := by
  by_cases h1 : a[c]? = some true
  · have h2 : d[c]? ≠ some true := fun hh => h ⟨h1,hh⟩
    refine ⟨(var b j c,false), by simp [conflictClause], ?_⟩
    unfold Holds
    rw [valuation_var b j c hb hc rows d hd]
    cases he : d[c]? with
    | none => rfl
    | some x => cases x <;> simp_all
  · refine ⟨(var b i c,false), by simp [conflictClause], ?_⟩
    unfold Holds
    rw [valuation_var b i c hb hc rows a ha]
    cases he : a[c]? with
    | none => rfl
    | some x => cases x <;> simp_all

def trimmedRows (fs : List (StahlFour.Family n)) (vs : List (StahlFour.FourSet n))
    (dem : StahlFour.FourSet n → Nat) : List (List Bool) :=
  vs.map (fun s => trim (dem s) (rowBits fs s))

def Disjoint (s t : StahlFour.FourSet n) : Prop :=
  ∀ i : Fin n, ¬(s.val i = true ∧ t.val i = true)

/-- Structural description of the local-cardinality and disjointness CNF
    without symmetry-breaking anchor units. It constrains every clause. -/
def Encoded (f : Formula) (b : Nat) (vs : List (StahlFour.FourSet n))
    (dem : StahlFour.FourSet n → Nat) : Prop :=
  ∀ cl ∈ f,
    (∃ i s, vs[i]? = some s ∧ cl ∈ exactBlock (rowVars b i) (dem s)) ∨
    (∃ i j c s t, vs[i]? = some s ∧ vs[j]? = some t ∧ c < b ∧
      Disjoint s t ∧ cl = conflictClause b i j c)

/-- Genuine graph-cover-to-CNF bridge for all unanchored formulas having
    the precise shape above. Concrete enumeration and anchors are separate. -/
theorem cover_model (f : Formula) (fs : List (StahlFour.Family n))
    (vs : List (StahlFour.FourSet n)) (dem : StahlFour.FourSet n → Nat)
    (hb : 0 < fs.length)
    (hc : ∀ g ∈ fs, StahlFour.Intersecting g)
    (hd : ∀ s ∈ vs, dem s ≤ StahlFour.incidence fs s)
    (he : Encoded f fs.length vs dem) :
    Model (valuation fs.length (trimmedRows fs vs dem)) f := by
  intro cl hcl
  rcases he cl hcl with ⟨i,s,hi,hcl⟩ | ⟨i,j,c,s,t,hi,hj,hc',hdis,heq⟩
  · let row := trim (dem s) (rowBits fs s)
    have hr : (trimmedRows fs vs dem)[i]? = some row := by simp [trimmedRows,hi,row]
    have hlen : row.length = fs.length := by simp [row,trim_length,rowBits]
    have hcount := row_truth_count fs.length i hb _ row hr hlen
    -- the local clause theorem only needs the count identity.
    have hex := trimmed_cover_exact fs s (dem s) (hd s (List.mem_of_getElem? hi))
    have hh : (rowVars fs.length i).countP (valuation fs.length (trimmedRows fs vs dem)) = dem s := by
      rw [hcount]
      exact hex
    exact exactBlock_sound _ _ _ hh cl hcl
  · let a := trim (dem s) (rowBits fs s)
    let d := trim (dem t) (rowBits fs t)
    have ha : (trimmedRows fs vs dem)[i]? = some a := by simp [trimmedRows,hi,a]
    have hd' : (trimmedRows fs vs dem)[j]? = some d := by simp [trimmedRows,hj,d]
    subst cl
    exact conflictClause_sound fs.length i j c hb hc' _ a d ha hd'
      (trimmed_conflict_safe fs hc s t hdis (dem s) (dem t) c)

theorem no_cover_of_refutation (f : Formula) (proof : List Step)
    (fs : List (StahlFour.Family n)) (vs : List (StahlFour.FourSet n))
    (dem : StahlFour.FourSet n → Nat)
    (hb : 0 < fs.length)
    (hc : ∀ g ∈ fs, StahlFour.Intersecting g)
    (hd : ∀ s ∈ vs, dem s ≤ StahlFour.incidence fs s)
    (he : Encoded f fs.length vs dem)
    (hr : checkProof f proof = true) : False :=
  checkProof_sound f proof hr ⟨_, cover_model f fs vs dem hb hc hd he⟩

/-- Put two occurrences from a marked anchor at the front of a palette. -/
theorem two_front (p : α → Bool) (xs : List α) (h : 2 ≤ xs.countP p) :
    ∃ a b rest, List.Perm xs (a::b::rest) ∧ p a = true ∧ p b = true := by
  rw [List.countP_eq_length_filter] at h
  cases hf : xs.filter p with
  | nil => simp [hf] at h
  | cons a tail =>
    cases tail with
    | nil => simp [hf] at h
    | cons b tail =>
      have hs : List.Sublist [a,b] (xs.filter p) := by
        rw [hf]
        exact List.take_sublist 2 (a::b::tail)
      obtain ⟨rest, hp⟩ := (hs.trans List.filter_sublist).exists_perm_append
      have ha : a ∈ xs.filter p := by simp [hf]
      have hb : b ∈ xs.filter p := by simp [hf]
      exact ⟨a,b,rest,hp,(List.mem_filter.mp ha).2,(List.mem_filter.mp hb).2⟩

/-- Move two true occurrences from the first anchor and one true occurrence
    from a disjoint second anchor to positions 0, 1, 2. No family equality or
    distinctness assumption is needed: repeated occurrences are names. -/
theorem anchor_palette (fs : List (StahlFour.Family n))
    (s t : StahlFour.FourSet n)
    (hc : ∀ g ∈ fs, StahlFour.Intersecting g)
    (hdis : Disjoint s t)
    (hs : 2 ≤ StahlFour.incidence fs s) (ht : 1 ≤ StahlFour.incidence fs t) :
    ∃ a b c rest, List.Perm fs (a::b::c::rest) ∧
      a s = true ∧ b s = true ∧ a t = false ∧ b t = false ∧ c t = true := by
  obtain ⟨a,b,tail,hp,ha,hb⟩ := two_front (fun g : StahlFour.Family n => g s) fs hs
  have hma : a ∈ fs := hp.mem_iff.mpr (by simp)
  have hmb : b ∈ fs := hp.mem_iff.mpr (by simp)
  have hat : a t = false := by
    cases he : a t with
    | false => rfl
    | true =>
      obtain ⟨i,hi⟩ := hc a hma s t ha he
      exact False.elim (hdis i hi)
  have hbt : b t = false := by
    cases he : b t with
    | false => rfl
    | true =>
      obtain ⟨i,hi⟩ := hc b hmb s t hb he
      exact False.elim (hdis i hi)
  have hpcount := hp.countP_eq (fun g => g t)
  have htail : 1 ≤ tail.countP (fun g => g t) := by
    have hh : fs.countP (fun g => g t) ≥ 1 := ht
    simp [hat, hbt] at hpcount
    omega
  obtain ⟨c,hcm,hct⟩ := List.one_le_countP_iff.mp htail
  obtain ⟨rest,hp'⟩ := (List.singleton_sublist.mpr hcm).exists_perm_append
  exact ⟨a,b,c,rest,hp.trans ((hp'.cons b).cons a),ha,hb,hat,hbt,hct⟩

/-- Exact anchor truth values after the safe trimming procedure. -/
theorem anchor_rows (a b c : StahlFour.Family n) (rest : List (StahlFour.Family n))
    (s t : StahlFour.FourSet n)
    (ha : a s = true) (hb : b s = true) (hat : a t = false) (hbt : b t = false)
    (hct : c t = true) :
    (trim 2 (rowBits (a::b::c::rest) s))[0]? = some true ∧
    (trim 2 (rowBits (a::b::c::rest) s))[1]? = some true ∧
    (trim 1 (rowBits (a::b::c::rest) t))[2]? = some true := by
  simp [rowBits,ha,hb,hat,hbt,hct,trim]

/-- Full shape of the standard one-mark encoding, including three
    symmetry-breaking units at the chosen disjoint anchors. -/
def AnchoredEncoded (f : Formula) (b : Nat) (vs : List (StahlFour.FourSet n))
    (dem : StahlFour.FourSet n → Nat) (i j : Nat) : Prop :=
  ∀ cl ∈ f,
    (∃ k s, vs[k]? = some s ∧ cl ∈ exactBlock (rowVars b k) (dem s)) ∨
    (∃ k l c s t, vs[k]? = some s ∧ vs[l]? = some t ∧ c < b ∧
      Disjoint s t ∧ cl = conflictClause b k l c) ∨
    cl = [(var b i 0,true)] ∨ cl = [(var b i 1,true)] ∨ cl = [(var b j 2,true)]

theorem anchored_cover_model
    (f : Formula) (fs : List (StahlFour.Family n))
    (vs : List (StahlFour.FourSet n)) (dem : StahlFour.FourSet n → Nat)
    (i j : Nat) (s t : StahlFour.FourSet n)
    (hi : vs[i]? = some s) (hj : vs[j]? = some t)
    (hds : dem s = 2) (hdt : dem t = 1) (hdis : Disjoint s t)
    (hc : ∀ g ∈ fs, StahlFour.Intersecting g)
    (hd : ∀ z ∈ vs, dem z ≤ StahlFour.incidence fs z)
    (he : AnchoredEncoded f fs.length vs dem i j) :
    ∃ v, Model v f := by
  have hs := hd s (List.mem_of_getElem? hi)
  have ht := hd t (List.mem_of_getElem? hj)
  rw [hds] at hs
  rw [hdt] at ht
  obtain ⟨a,b,c,rest,hp,ha,hb,hat,hbt,hct⟩ := anchor_palette fs s t hc hdis hs ht
  let gs := a::b::c::rest
  have hl : fs.length = gs.length := hp.length_eq
  have hg : ∀ g ∈ gs, StahlFour.Intersecting g := fun g h => hc g (hp.mem_iff.mpr h)
  have hd' : ∀ z ∈ vs, dem z ≤ StahlFour.incidence gs z := by
    intro z hz
    have hh := hp.countP_eq (fun g => g z)
    change StahlFour.incidence fs z = StahlFour.incidence gs z at hh
    rw [← hh]
    exact hd z hz
  let rows := trimmedRows gs vs dem
  let val := valuation gs.length rows
  have len3 : 3 ≤ gs.length := by simp [gs]
  have hb' : 0 < gs.length := by omega
  refine ⟨val, ?_⟩
  intro cl hm
  have hh := he cl hm
  rw [hl] at hh
  rcases hh with ⟨k,z,hk,hcl⟩ | ⟨k,l,cc,z,w,hk,hl',hcc,hdi,heq⟩ | h0 | h1 | h2
  · let row := trim (dem z) (rowBits gs z)
    have hr : rows[k]? = some row := by simp [rows,trimmedRows,hk,row]
    have hlen : row.length = gs.length := by simp [row,trim_length,rowBits]
    have hcount := row_truth_count gs.length k hb' rows row hr hlen
    have hex := trimmed_cover_exact gs z (dem z) (hd' z (List.mem_of_getElem? hk))
    have hc' : (rowVars gs.length k).countP val = dem z := hcount.trans hex
    exact exactBlock_sound val _ _ hc' cl hcl
  · let rowA := trim (dem z) (rowBits gs z)
    let rowB := trim (dem w) (rowBits gs w)
    have hA : rows[k]? = some rowA := by simp [rows,trimmedRows,hk,rowA]
    have hB : rows[l]? = some rowB := by simp [rows,trimmedRows,hl',rowB]
    subst cl
    exact conflictClause_sound gs.length k l cc hb' hcc rows rowA rowB hA hB
      (trimmed_conflict_safe gs hg z w hdi (dem z) (dem w) cc)
  · subst cl
    refine ⟨(var gs.length i 0,true), by simp, ?_⟩
    have hr : rows[i]? = some (trim 2 (rowBits gs s)) := by simp [rows,trimmedRows,hi,hds]
    change val (var gs.length i 0) = true
    unfold val
    rw [valuation_var gs.length i 0 hb' (by omega) rows _ hr]
    rw [(anchor_rows a b c rest s t ha hb hat hbt hct).1]
    rfl
  · subst cl
    refine ⟨(var gs.length i 1,true), by simp, ?_⟩
    have hr : rows[i]? = some (trim 2 (rowBits gs s)) := by simp [rows,trimmedRows,hi,hds]
    change val (var gs.length i 1) = true
    unfold val
    rw [valuation_var gs.length i 1 hb' (by omega) rows _ hr]
    rw [(anchor_rows a b c rest s t ha hb hat hbt hct).2.1]
    rfl
  · subst cl
    refine ⟨(var gs.length j 2,true), by simp, ?_⟩
    have hr : rows[j]? = some (trim 1 (rowBits gs t)) := by simp [rows,trimmedRows,hj,hdt]
    change val (var gs.length j 2) = true
    unfold val
    rw [valuation_var gs.length j 2 hb' (by omega) rows _ hr]
    rw [(anchor_rows a b c rest s t ha hb hat hbt hct).2.2]
    rfl

theorem no_anchored_cover_of_refutation
    (f : Formula) (proof : List Step) (fs : List (StahlFour.Family n))
    (vs : List (StahlFour.FourSet n)) (dem : StahlFour.FourSet n → Nat)
    (i j : Nat) (s t : StahlFour.FourSet n)
    (hi : vs[i]? = some s) (hj : vs[j]? = some t)
    (hds : dem s = 2) (hdt : dem t = 1) (hdis : Disjoint s t)
    (hc : ∀ g ∈ fs, StahlFour.Intersecting g)
    (hd : ∀ z ∈ vs, dem z ≤ StahlFour.incidence fs z)
    (he : AnchoredEncoded f fs.length vs dem i j)
    (hr : checkProof f proof = true) : False :=
  checkProof_sound f proof hr
    (anchored_cover_model f fs vs dem i j s t hi hj hds hdt hdis hc hd he)

#print axioms exactBlock_sound
#print axioms trimmed_cover_exact
#print axioms trimmed_conflict_safe
#print axioms cover_model
#print axioms no_cover_of_refutation
#print axioms anchored_cover_model
#print axioms no_anchored_cover_of_refutation

end StahlCNF
