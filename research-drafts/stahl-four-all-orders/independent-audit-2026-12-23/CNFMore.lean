import OneMark

namespace StahlCNFMore
open StahlFour StahlCNF StahlRUP StahlOneMark

/-- Occurrences, not distinct family values, are the palette names. -/
theorem front (p : α → Bool) (xs : List α) (k : Nat)
    (h : k ≤ xs.countP p) :
    ∃ pre rest, xs.Perm (pre ++ rest) ∧ pre.length = k ∧
      ∀ x ∈ pre, p x = true := by
  rw [List.countP_eq_length_filter] at h
  let pre := (xs.filter p).take k
  have hs : pre.Sublist xs := (List.take_sublist _ _).trans List.filter_sublist
  obtain ⟨rest, hp⟩ := hs.exists_perm_append
  refine ⟨pre, rest, hp, ?_, ?_⟩
  · simp [pre, Nat.min_eq_left h]
  · intro x hx
    exact (List.mem_filter.mp (List.mem_of_mem_take hx)).2

theorem two_groups (fs : List (Family n)) (s t : FourSet n) (u v : Nat)
    (hc : ∀ f ∈ fs, Intersecting f) (hdis : Disjoint s t)
    (hs : u ≤ incidence fs s) (ht : v ≤ incidence fs t) :
    ∃ as bs rest, fs.Perm (as ++ (bs ++ rest)) ∧ as.length = u ∧ bs.length = v ∧
      (∀ f ∈ as, f s = true ∧ f t = false) ∧
      (∀ f ∈ bs, f t = true) := by
  obtain ⟨as, tail, hp, ha, hgood⟩ := front (fun f : Family n => f s) fs u hs
  have hf : ∀ f ∈ as, f s = true ∧ f t = false := by
    intro f hm
    refine ⟨hgood f hm, ?_⟩
    cases he : f t with
    | false => rfl
    | true =>
      have hmem : f ∈ fs := hp.mem_iff.mpr (List.mem_append_left _ hm)
      obtain ⟨i, hi⟩ := hc f hmem s t (hgood f hm) he
      exact False.elim (hdis i hi)
  have hzero : as.countP (fun f => f t) = 0 := by
    apply List.countP_eq_zero.mpr
    intro f hm
    simp [(hf f hm).2]
  have he := hp.countP_eq (fun f => f t)
  rw [List.countP_append, hzero, Nat.zero_add] at he
  have htail : v ≤ tail.countP (fun f => f t) := by
    rw [← he]
    exact ht
  obtain ⟨bs,rest,hp',hb,hbt⟩ := front (fun f : Family n => f t) tail v htail
  exact ⟨as,bs,rest,hp.trans (hp'.append_left as),ha,hb,hf,hbt⟩

theorem trim_true_prefix (a : Nat) (xs : List Bool) :
    trim a (List.replicate a true ++ xs) =
      List.replicate a true ++ trim 0 xs := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, trim, ih]

theorem trim_false_prefix (a d : Nat) (xs : List Bool) :
    trim d (List.replicate a false ++ xs) =
      List.replicate a false ++ trim d xs := by
  induction a generalizing d with
  | zero => rfl
  | succ a ih => cases d <;> simp [List.replicate_succ, trim, ih]

theorem first_group_row (as bs rest : List (Family n)) (s : FourSet n)
    (u c : Nat) (ha : as.length = u) (hc : c < u)
    (h : ∀ f ∈ as, f s = true) :
    (trim u (rowBits (as ++ (bs ++ rest)) s))[c]? = some true := by
  have hm : as.map (fun f => f s) = List.replicate u true := by
    rw [← ha]
    exact List.map_eq_replicate_iff.mpr h
  simp only [rowBits, List.map_append, hm, trim_true_prefix]
  rw [List.getElem?_append_left (by simpa using hc)]
  simp [hc]

theorem second_group_row (as bs rest : List (Family n)) (t : FourSet n)
    (u v c : Nat) (ha : as.length = u) (hb : bs.length = v) (hc : c < v)
    (hfalse : ∀ f ∈ as, f t = false) (htrue : ∀ f ∈ bs, f t = true) :
    (trim v (rowBits (as ++ (bs ++ rest)) t))[u+c]? = some true := by
  have hm0 : as.map (fun f => f t) = List.replicate u false := by
    rw [← ha]; exact List.map_eq_replicate_iff.mpr hfalse
  have hm1 : bs.map (fun f => f t) = List.replicate v true := by
    rw [← hb]; exact List.map_eq_replicate_iff.mpr htrue
  simp only [rowBits, List.map_append, hm0, hm1, trim_false_prefix, trim_true_prefix]
  rw [List.getElem?_append_right (by simp)]
  have hsub : u+c-u=c := by omega
  rw [List.length_replicate, hsub, List.getElem?_append_left (by simpa using hc)]
  simp [hc]

/-- Generate the local blocks in an arbitrary order. This matters for the
    exceptional-vertex archives, where the changed block follows the units. -/
def localAt (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat)
    (order : List Nat) : List Clause :=
  order.flatMap (fun i =>
    match vs[i]? with
    | some s => exactBlock (rowVars b i) (dem s)
    | none => [])

theorem localAt_shape (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat)
    (order : List Nat) (cl : Clause) (h : cl ∈ localAt b vs dem order) :
    ∃ i s, vs[i]? = some s ∧ cl ∈ exactBlock (rowVars b i) (dem s) := by
  simp only [localAt, List.mem_flatMap] at h
  obtain ⟨i, _, hi⟩ := h
  cases hs : vs[i]? with
  | none => simp [hs] at hi
  | some s => exact ⟨i,s,hs,by simpa [hs] using hi⟩

def anchorUnits (b i j u v : Nat) : List Clause :=
  (List.range u).map (fun c => [(var b i c,true)]) ++
  (List.range v).map (fun c => [(var b j (u+c),true)])

def initialOrder (m : Nat) (exception : Option Nat) : List Nat :=
  (List.range m).filter (fun i => some i != exception)

def endingOrder (exception : Option Nat) : List Nat :=
  exception.toList

def formula (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat)
    (i j u v : Nat) (exception : Option Nat) : Formula :=
  (localAt b vs dem (initialOrder vs.length exception) ++
    edgeClauses b vs ++ anchorUnits b i j u v ++
    localAt b vs dem (endingOrder exception)).toArray

def coreFormula (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat)
    (exception : Option Nat) : Formula :=
  (localAt b vs dem (initialOrder vs.length exception) ++
    edgeClauses b vs ++ localAt b vs dem (endingOrder exception)).toArray

theorem core_shape (b : Nat) (vs : List (FourSet n)) (dem : FourSet n → Nat)
    (exception : Option Nat) : Encoded (coreFormula b vs dem exception) b vs dem := by
  intro cl hc
  simp only [coreFormula, List.mem_toArray, List.mem_append] at hc
  rcases hc with (h | h) | h
  · exact Or.inl (localAt_shape _ _ _ _ _ h)
  · exact Or.inr (edge_shape _ _ _ h)
  · exact Or.inl (localAt_shape _ _ _ _ _ h)

theorem formula_cover_model (fs : List (Family n)) (vs : List (FourSet n))
    (dem : FourSet n → Nat) (i j u v : Nat) (exception : Option Nat)
    (s t : FourSet n) (hi : vs[i]? = some s) (hj : vs[j]? = some t)
    (hds : dem s = u) (hdt : dem t = v) (hdis : Disjoint s t)
    (hb : 0 < fs.length) (hc : ∀ g ∈ fs, Intersecting g)
    (hd : ∀ z ∈ vs, dem z ≤ incidence fs z) :
    ∃ val, Model val (formula fs.length vs dem i j u v exception) := by
  have hs := hd s (List.mem_of_getElem? hi)
  have ht := hd t (List.mem_of_getElem? hj)
  rw [hds] at hs
  rw [hdt] at ht
  obtain ⟨as,bs,rest,hp,ha,hbl,haf,hbt⟩ := two_groups fs s t u v hc hdis hs ht
  let gs := as ++ (bs ++ rest)
  have hl : fs.length = gs.length := hp.length_eq
  have hb' : 0 < gs.length := by omega
  have hsum : u+v ≤ gs.length := by simp [gs,ha,hbl]
  have hg : ∀ g ∈ gs, Intersecting g := fun g h => hc g (hp.mem_iff.mpr h)
  have hd' : ∀ z ∈ vs, dem z ≤ incidence gs z := by
    intro z hz
    have hh := hp.countP_eq (fun g => g z)
    change incidence fs z = incidence gs z at hh
    rw [← hh]
    exact hd z hz
  let rows := trimmedRows gs vs dem
  let val := valuation gs.length rows
  have hcore : Model val (coreFormula gs.length vs dem exception) :=
    cover_model _ gs vs dem hb' hg hd' (core_shape _ _ _ _)
  refine ⟨val, ?_⟩
  intro cl hm
  rw [hl] at hm
  simp only [formula, List.mem_toArray, List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · apply hcore
    simp only [coreFormula,List.mem_toArray,List.mem_append]
    exact Or.inl (Or.inl h)
  · apply hcore
    simp only [coreFormula,List.mem_toArray,List.mem_append]
    exact Or.inl (Or.inr h)
  · simp only [anchorUnits, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨c,hc',he⟩ | ⟨c,hc',he⟩
    · subst cl
      refine ⟨(var gs.length i c,true), by simp, ?_⟩
      have hrow : rows[i]? = some (trim u (rowBits gs s)) := by simp [rows,trimmedRows,hi,hds]
      change val (var gs.length i c) = true
      unfold val
      rw [valuation_var gs.length i c hb' (by omega) rows _ hrow]
      rw [first_group_row as bs rest s u c ha hc' (fun f hm => (haf f hm).1)]
      rfl
    · subst cl
      refine ⟨(var gs.length j (u+c),true), by simp, ?_⟩
      have hrow : rows[j]? = some (trim v (rowBits gs t)) := by simp [rows,trimmedRows,hj,hdt]
      change val (var gs.length j (u+c)) = true
      unfold val
      rw [valuation_var gs.length j (u+c) hb' (by omega) rows _ hrow]
      rw [second_group_row as bs rest t u v c ha hbl hc' (fun f hm => (haf f hm).2) hbt]
      rfl
  · apply hcore
    simp only [coreFormula,List.mem_toArray,List.mem_append]
    exact Or.inr h

theorem no_cover_of_formula
    (proof : List Step) (fs : List (Family n)) (vs : List (FourSet n))
    (dem : FourSet n → Nat) (i j u v : Nat) (exception : Option Nat)
    (s t : FourSet n) (hi : vs[i]? = some s) (hj : vs[j]? = some t)
    (hds : dem s = u) (hdt : dem t = v) (hdis : Disjoint s t)
    (hb : 0 < fs.length) (hc : ∀ g ∈ fs, Intersecting g)
    (hd : ∀ z ∈ vs, dem z ≤ incidence fs z)
    (hr : checkProof (formula fs.length vs dem i j u v exception) proof = true) : False :=
  checkProof_sound _ proof hr (formula_cover_model fs vs dem i j u v exception s t hi hj
    hds hdt hdis hb hc hd)

#print axioms front
#print axioms two_groups
#print axioms formula_cover_model
#print axioms no_cover_of_formula
end StahlCNFMore
