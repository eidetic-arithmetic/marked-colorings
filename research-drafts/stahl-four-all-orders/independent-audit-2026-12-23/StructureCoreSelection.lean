import StructureCoreThirtyFive

namespace StahlStructure
open StahlFour

theorem perm_sum_int {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem int_sum_nonpos (xs : List Int) (h : ∀ a ∈ xs, a ≤ 0) :
    xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons]; omega

theorem int_sum_pos (xs : List Int) (h : ∀ a ∈ xs, 1 ≤ a) :
    (xs.length : Int) ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons,List.length_cons]; omega

/-- The real combinatorial step of the signed-center argument:
    from total surplus at most n-8, pick eight distinct smallest
    integer coordinates with nonpositive sum. -/
theorem signed_eight_selection (n : Nat) (hn : 8 ≤ n) (d : Fin n → Int)
    (h : ((List.finRange n).map d).sum ≤ (n : Int)-8) :
    ∃ j : Fin 8 → Fin n, Function.Injective j ∧ ((List.finRange 8).map (d ∘ j)).sum ≤ 0 := by
  let xs := (List.finRange n).mergeSort (fun a b => decide (d a ≤ d b))
  have hp : xs.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hlen : xs.length = n := hp.length_eq.trans List.length_finRange
  have hnod : xs.Nodup := hp.nodup_iff.mpr (List.nodup_finRange n)
  have hsort : xs.Pairwise (fun a b => d a ≤ d b) := by
    have hs := List.pairwise_mergeSort
      (le := fun a b : Fin n => decide (d a ≤ d b))
      (fun a b c hab hbc => decide_eq_true (Int.le_trans
        (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases Int.le_total (d a) (d b) with h | h <;> simp [h])
      (List.finRange n)
    change xs.Pairwise (fun a b => decide (d a ≤ d b) = true) at hs
    exact hs.imp (fun hh => of_decide_eq_true hh)
  let j : Fin 8 → Fin n := fun i => xs[i.val]'(by omega)
  have hj : Function.Injective j := by
    intro a b he
    apply Fin.ext
    exact hnod.getElem_inj.mp he
  refine ⟨j,hj,?_⟩
  let ys := xs.take 8
  let zs := xs.drop 8
  have hyl : ys.length = 8 := by simp [ys,hlen,hn]
  have hzl : zs.length = n-8 := by simp [zs,hlen]
  have hyj : ys = (List.finRange 8).map j := by
    apply List.ext_getElem
    · simp [hyl]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_finRange]
      change (xs.take 8)[i] = xs[i]
      rw [List.getElem_take]
  have hy : (ys.map d).sum ≤ 0 := by
    apply Classical.byContradiction
    intro he
    have hb : 1 ≤ d (xs[7]'(by omega)) := by
      by_cases hpos : 1 ≤ d (xs[7]'(by omega))
      · exact hpos
      have hnpos : ∀ v ∈ ys.map d, v ≤ 0 := by
        intro v hv
        obtain ⟨a,ha,he⟩ := List.mem_map.mp hv
        obtain ⟨i,hi,eqa⟩ := List.mem_iff_getElem.mp ha
        have hi' : i < 8 := by omega
        have hle : d a ≤ d (xs[7]'(by omega)) := by
          rw [← eqa]
          change d (xs.take 8)[i] ≤ d xs[7]
          rw [List.getElem_take]
          by_cases eqi : i = 7
          · subst i; exact Int.le_refl _
          · exact List.pairwise_iff_getElem.mp hsort i 7 (by omega) (by omega) (by omega)
        omega
      exact False.elim (he (int_sum_nonpos _ hnpos))
    have htail : ∀ v ∈ zs.map d, 1 ≤ v := by
      intro v hv
      obtain ⟨a,ha,heq⟩ := List.mem_map.mp hv
      obtain ⟨i,hi,eqa⟩ := List.mem_iff_getElem.mp ha
      have hle : d (xs[7]'(by omega)) ≤ d a := by
        rw [← eqa]
        change d xs[7] ≤ d (xs.drop 8)[i]
        rw [List.getElem_drop]
        exact List.pairwise_iff_getElem.mp hsort 7 (8+i) (by omega) (by omega) (by omega)
      omega
    have hsum := int_sum_pos (zs.map d) htail
    rw [List.length_map,hzl] at hsum
    have hwhole := perm_sum_int (hp.map d)
    have hsplit : (ys.map d).sum + (zs.map d).sum = (xs.map d).sum := by
      rw [← List.sum_append,← List.map_append]
      rw [show ys ++ zs = xs from List.take_append_drop 8 xs]
    omega
  rw [hyj,List.map_map] at hy
  exact hy

#print axioms signed_eight_selection
end StahlStructure

