import GraphClonePrice
namespace StahlGraphClone
open StahlPrices
variable {α : Type}

/-- Give each actual enumerated vertex multiplicity one. -/
def singletons (xs : List α) : List (Vertex α) := xs.map (fun x => (x,1))

/-- Explicit enumeration of all ordered-by-ground-list clique subsets.
For a nodup ground list this lists every clique once. -/
def cliqueLists (adj : α → α → Bool) (allowed : α → Bool) : List α → Nat → List (List α)
  | [], k => if k = 0 then [[]] else []
  | _::_, 0 => [[]]
  | v::vs,k+1 =>
    cliqueLists adj allowed vs (k+1) ++
      (if allowed v then (cliqueLists adj (fun u => allowed u && adj v u) vs k).map (v::·) else [])

theorem cliqueList_count (adj : α → α → Bool) (allowed : α → Bool)
    (xs : List α) (k : Nat) :
    cliqueCount adj allowed (singletons xs) k = (cliqueLists adj allowed xs k).length := by
  induction xs generalizing allowed k with
  | nil =>
    cases k <;> rfl
  | cons v xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [singletons,List.map_cons,cliqueCount,cliqueLists,List.length_append,Nat.one_mul]
      change cliqueCount adj allowed (singletons xs) (k+1) + _ = _
      rw [ih allowed (k+1)]
      split
      · simp only [List.length_map]; exact congrArg (_ + ·) (ih (fun u => allowed u && adj v u) k)
      · rfl

/-- List enumeration is exactly the clique condition on k-element sublists. -/
theorem cliqueLists_spec (adj : α → α → Bool) (allowed : α → Bool)
    (xs ys : List α) (k : Nat) :
    ys ∈ cliqueLists adj allowed xs k ↔
      ys.Sublist xs ∧ ys.length = k ∧
      ys.Pairwise (fun u v => adj u v = true) ∧ ∀ u ∈ ys, allowed u = true := by
  induction xs generalizing allowed ys k with
  | nil =>
    cases ys <;> cases k <;> simp [cliqueLists]
  | cons v xs ih =>
    cases k with
    | zero =>
      constructor
      · intro h
        have he : ys = [] := by simpa [cliqueLists] using h
        subst ys
        simp
      · intro h
        have he := List.length_eq_zero_iff.mp h.2.1
        subst ys
        simp [cliqueLists]
    | succ k =>
      constructor
      · intro h
        simp only [cliqueLists,List.mem_append] at h
        rcases h with h | h
        · obtain ⟨hs,hl,hp,ha⟩ := (ih allowed ys (k+1)).mp h
          exact ⟨List.Sublist.cons v hs,hl,hp,ha⟩
        · cases hv : allowed v with
          | false => simp [hv] at h
          | true =>
            simp only [hv,ite_true,List.mem_map] at h
            obtain ⟨ts,ht,he⟩ := h
            subst ys
            obtain ⟨hs,hl,hp,ha⟩ := (ih _ ts k).mp ht
            refine ⟨List.Sublist.cons_cons v hs, by simp [hl],List.pairwise_cons.mpr ⟨?_,hp⟩,?_⟩
            · intro u hu
              exact (Bool.and_eq_true_iff.mp (ha u hu)).2
            · intro u hu
              rcases List.mem_cons.mp hu with he | hu
              · subst u; exact hv
              · exact (Bool.and_eq_true_iff.mp (ha u hu)).1
      · intro h
        obtain ⟨hs,hl,hp,ha⟩ := h
        cases hs with
        | cons _ hs =>
          exact List.mem_append.mpr (Or.inl ((ih allowed ys (k+1)).mpr ⟨hs,hl,hp,ha⟩))
        | cons_cons _ hs =>
          rename_i ts
          have hv := ha v (by simp)
          have hpair := List.pairwise_cons.mp hp
          have htail : ∀ u ∈ ts, (allowed u && adj v u) = true := by
            intro u hu
            exact Bool.and_eq_true_iff.mpr ⟨ha u (by simp [hu]),hpair.1 u hu⟩
          have ht : ts ∈ cliqueLists adj (fun u => allowed u && adj v u) xs k :=
            (ih _ ts k).mpr ⟨hs,by simp_all,hpair.2,htail⟩
          simp only [cliqueLists,List.mem_append,hv,ite_true,List.mem_map]
          exact Or.inr ⟨ts,ht,rfl⟩

theorem nodup_cons_map (v : α) (xs : List (List α)) (h : xs.Nodup) :
    (xs.map (v::·)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact h.1 ((List.cons.inj he).2 ▸ hy)

theorem cliqueLists_nodup (adj : α → α → Bool) (allowed : α → Bool)
    (xs : List α) (k : Nat) (h : xs.Nodup) : (cliqueLists adj allowed xs k).Nodup := by
  induction xs generalizing allowed k with
  | nil => cases k <;> simp [cliqueLists]
  | cons v xs ih =>
    obtain ⟨hv,ht⟩ := List.nodup_cons.mp h
    cases k with
    | zero => simp [cliqueLists]
    | succ k =>
      cases hallow : allowed v
      · simp [cliqueLists,hallow,ih _ _ ht]
      · simp only [cliqueLists,hallow,ite_true,List.nodup_append]
        refine ⟨ih _ _ ht,nodup_cons_map v _ (ih _ _ ht),?_⟩
        intro a ha b hb he
        obtain ⟨y,hy,hyb⟩ := List.mem_map.mp hb
        have hsub := ((cliqueLists_spec adj allowed xs a (k+1)).mp ha).1
        have hvm : v ∈ a := by rw [he,← hyb]; simp
        exact hv (hsub.subset hvm)

theorem singleton_mass (xs : List α) : mass (singletons xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [singletons,List.map_cons, mass_cons,List.length_cons]
    change 1 + mass (singletons xs) = xs.length+1
    omega

theorem cliqueCount_one_exact (adj : α → α → Bool) (allowed : α → Bool)
    (xs : List α) : cliqueCount adj allowed (singletons xs) 1 = xs.countP allowed := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [singletons,List.map_cons,cliqueCount,cliqueCount_zero,Nat.one_mul,List.countP_cons]
    change cliqueCount adj allowed (singletons xs) 1 + _ = _
    rw [ih]

/-- The complement adjacency counts precisely the nonedges, and the pair
counts of a graph and its negation partition the complete set of pairs. -/
theorem cliqueCount_two_complement (adj : α → α → Bool) (xs : List α) :
    cliqueCount adj (fun _ => true) (singletons xs) 2 +
    cliqueCount (fun u v => !(adj u v)) (fun _ => true) (singletons xs) 2 =
      c2 xs.length := by
  induction xs with
  | nil => simp [cliqueCount,singletons,c2]
  | cons v xs ih =>
    simp only [singletons,List.map_cons,cliqueCount,ite_true,Bool.true_and,Nat.one_mul,List.length_cons]
    change cliqueCount adj (fun _ => true) (singletons xs) 2 + cliqueCount adj (adj v) (singletons xs) 1 +
      (cliqueCount (fun u v => !(adj u v)) (fun _ => true) (singletons xs) 2 +
      cliqueCount (fun u v => !(adj u v)) (fun u => !(adj v u)) (singletons xs) 1) = _
    rw [cliqueCount_one_exact,cliqueCount_one_exact,c2_succ]
    have hsaux (ys : List α) : ys.countP (adj v) + ys.countP (fun u => !(adj v u)) = ys.length := by
      induction ys with
      | nil => rfl
      | cons u us ih' =>
        simp only [List.countP_cons,List.length_cons]
        cases adj v u <;> simp_all <;> omega
    have hs := hsaux xs
    omega

/-- Partition price directly for a finite simple pair graph. The independent
four-sets and edges are explicitly enumerated as actual clique lists in the
complement graph and pair graph respectively. -/
theorem graph_floorPrice_sets (adj : α → α → Bool)
    (symm : ∀ u v, adj u v = adj v u) (xs : List α) (p : Nat) :
    floorPrice xs.length p ≤
      100 * (cliqueLists (fun u v => !(adj u v)) (fun _ => true) xs 4).length +
      p * (cliqueLists adj (fun _ => true) xs 2).length := by
  let compl : α → α → Bool := fun u v => !(adj u v)
  have hsym : ∀ u v, compl u v = compl v u := by intro u v; simp [compl,symm u v]
  have hp : ∀ x ∈ singletons xs, 0 < x.2 := by
    intro x hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    subst x
    exact Nat.zero_lt_succ 0
  have h := graph_floorPrice compl hsym p (singletons xs) hp
  rw [singleton_mass] at h
  unfold graphPrice at h
  rw [singleton_mass] at h
  have hc := cliqueCount_two_complement adj xs
  change cliqueCount adj (fun _ => true) (singletons xs) 2 +
    cliqueCount compl (fun _ => true) (singletons xs) 2 = c2 xs.length at hc
  rw [← hc,Nat.add_sub_cancel,cliqueList_count,cliqueList_count] at h
  exact h

#print axioms cliqueList_count
#print axioms cliqueLists_spec
#print axioms nodup_cons_map
#print axioms cliqueLists_nodup
#print axioms singleton_mass
#print axioms cliqueCount_one_exact
#print axioms cliqueCount_two_complement
#print axioms graph_floorPrice_sets
end StahlGraphClone
