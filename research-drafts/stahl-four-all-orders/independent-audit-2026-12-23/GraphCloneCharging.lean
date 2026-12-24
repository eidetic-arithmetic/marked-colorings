import GraphCloneMasks

namespace StahlGraphClone
open StahlFour StahlStructure StahlPrices

/-- The recorded transversal data of a single actual intersecting family.
The budget parameters are not assumptions about the aggregate objective. -/
structure PairClass (n : Nat) where
  family : Family n
  edges : Fin n → Fin n → Bool
  t : Nat
  a : Nat

def unionEdges (cs : List (PairClass n)) (u v : Fin n) : Bool :=
  cs.any (fun c => c.edges u v)

theorem unionEdges_symm (cs : List (PairClass n))
    (h : ∀ c ∈ cs, ∀ u v, c.edges u v = c.edges v u) :
    ∀ u v, unionEdges cs u v = unionEdges cs v u := by
  intro u v
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [unionEdges,List.any_cons]
    rw [h c (by simp) u v]
    have hi := ih (fun c hc => h c (by simp [hc]))
    simp only [unionEdges] at hi
    rw [hi]

theorem unionEdges_loop (cs : List (PairClass n))
    (h : ∀ c ∈ cs, ∀ u, c.edges u u = false) :
    ∀ u, unionEdges cs u u = false := by
  intro u
  simp only [unionEdges,List.any_eq_false]
  intro c hc
  simp [h c hc u]

theorem union_pair_count_le (cs : List (PairClass n)) (xs : List (Fin n))
    (hn : xs.Nodup) :
    (cliqueLists (unionEdges cs) (fun _ => true) xs 2).length ≤
      (cs.map (fun c => (cliqueLists c.edges (fun _ => true) xs 2).length)).sum := by
  have hp := cliqueLists_nodup (unionEdges cs) (fun _ => true) xs 2 hn
  let ys := cs.flatMap (fun c => cliqueLists c.edges (fun _ => true) xs 2)
  have hsub : cliqueLists (unionEdges cs) (fun _ => true) xs 2 ⊆ ys := by
    intro l hl
    obtain ⟨hs,hlen,hpair,ha⟩ := (cliqueLists_spec _ _ _ _ _).mp hl
    obtain ⟨a,b,he⟩ : ∃ a b, l = [a,b] := by
      cases l with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlen
        | cons b tail =>
          have ht : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
          subst tail
          exact ⟨a,b,rfl⟩
    subst l
    have hab : unionEdges cs a b = true := by simpa using hpair
    obtain ⟨c,hc,he⟩ := List.any_eq_true.mp hab
    apply List.mem_flatMap.mpr
    refine ⟨c,hc, (cliqueLists_spec _ _ _ _ _).mpr ⟨hs,hlen,?_,ha⟩⟩
    simpa using he
  have h := hp.length_le_of_subset hsub
  simpa [ys,List.length_flatMap] using h

theorem countP_union_paid (cs : List (PairClass n)) (s : FourSet n) :
    cs.countP (fun c => c.family s) = incidence (cs.map PairClass.family) s := by
  simp only [incidence, List.countP_map,Function.comp_def]

def paid (cs : List (PairClass n)) (ss : List (FourSet n)) : Nat :=
  (cs.map (fun c => ss.countP c.family)).sum

theorem paid_transpose (cs : List (PairClass n)) (ss : List (FourSet n)) :
    paid cs ss = (ss.map (fun s => incidence (cs.map PairClass.family) s)).sum := by
  induction ss with
  | nil =>
    induction cs with
    | nil => rfl
    | cons c cs ih => simpa [paid] using ih
  | cons s ss ih =>
    have h : (fun c : PairClass n => (s::ss).countP c.family) =
        (fun c => (if c.family s then 1 else 0) + ss.countP c.family) := by
      funext c
      simp [List.countP_cons,Nat.add_comm]
    simp only [paid,h,StahlFour.sum_map_add,List.map_cons,List.sum_cons]
    rw [← ih]
    have h' := StahlFour.const_sum cs (fun c => c.family s) 1
    simp only [Nat.mul_one] at h'
    rw [h',countP_union_paid]
    rfl

theorem sum_map_mono_nat (xs : List α) (a b : α → Nat)
    (h : ∀ x ∈ xs, a x ≤ b x) : (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons]
    omega

theorem paid_cover_lower (cs : List (PairClass n)) (ss : List (FourSet n))
    (e : Fin n → Nat) (h : Covers (cs.map PairClass.family) 1 e) :
    (ss.map (fun s => 1 + marked e s)).sum ≤ paid cs ss := by
  rw [paid_transpose]
  exact sum_map_mono_nat _ _ _ (fun s _ => h.2 s)

/-- A class can charge at most its residual capacity at rate 100;
its other charged incidences are charged at the lower rate w. -/
theorem class_charge_bound (X Y R L M a w p : Nat) (hw : w ≤ 100)
    (hx : X ≤ R) (hxy : X+Y ≤ R+L-M) :
    100*X+w*Y+p*a ≤ 100*R+w*(L-M)+p*a := by
  have hxy' : X+Y ≤ R+(L-M) := by omega
  have h1 := Nat.mul_le_mul_left (100-w) hx
  have h2 := Nat.mul_le_mul_left w hxy'
  have hs : 100-w+w = 100 := by omega
  simp only [Nat.mul_add] at h2
  have hx' : (100-w)*X + w*X = 100*X := by rw [← Nat.add_mul,hs]
  have hr' : (100-w)*R + w*R = 100*R := by rw [← Nat.add_mul,hs]
  omega

theorem max_fold_seed (xs : List Nat) (seed : Nat) : seed ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max seed x))

theorem max_fold_ge (xs : List Nat) (seed v : Nat) (h : v ∈ xs) :
    v ≤ xs.foldl max seed := by
  induction xs generalizing seed with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with he | hm
    · subst v
      exact Nat.le_trans (Nat.le_max_right _ _) (max_fold_seed _ _)
    · exact ih (max seed x) hm

theorem class_bill_ge (n m w p t a : Nat) (h : a ≤ t) :
    100*extra n t+w*(leaves n t-leaves m a)+p*a ≤ bill n m w p t := by
  unfold bill
  apply max_fold_ge
  apply List.mem_map.mpr
  exact ⟨a,List.mem_range.mpr (by omega),rfl⟩

#print axioms unionEdges_symm
#print axioms unionEdges_loop
#print axioms union_pair_count_le
#print axioms countP_union_paid
#print axioms paid_transpose
#print axioms sum_map_mono_nat
#print axioms paid_cover_lower
#print axioms class_charge_bound
#print axioms max_fold_seed
#print axioms max_fold_ge
#print axioms class_bill_ge
end StahlGraphClone
