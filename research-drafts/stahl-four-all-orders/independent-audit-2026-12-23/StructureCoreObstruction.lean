import StructureCoreSelection
namespace StahlStructure
open StahlFour

def centerMultiplicity (cs : List (CenteredClass n)) (i : Fin n) : Nat :=
  cs.countP (fun c => c.center == i)

theorem perm_sum_nat {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b l => simp; omega
  | trans h k ih ih' => exact ih.trans ih'

theorem nat_sum_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem masked_sum_filter (xs : List α) (w : α → Bool) (e : α → Nat) :
    (xs.map (fun i => if w i then e i else 0)).sum = ((xs.filter w).map e).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : w a <;> simp [h,ih]

theorem nodeMask_weight (xs : List (Fin n)) (hn : xs.Nodup) (e : Fin n → Nat) :
    maskWeight (nodeMask xs) e = (xs.map e).sum := by
  unfold maskWeight
  rw [masked_sum_filter]
  have hp : ((List.finRange n).filter (nodeMask xs)).Perm xs := by
    apply List.perm_iff_count.mpr
    intro i
    have hf := (List.filter_sublist (p := nodeMask xs) (l := List.finRange n)).nodup (List.nodup_finRange n)
    rw [hf.count,hn.count]
    simp [List.mem_filter,List.mem_finRange,nodeMask]
  exact perm_sum_nat (hp.map e)

theorem sum_delta (xs : List (Fin n)) (hn : xs.Nodup) (w : Mask n) (a : Fin n) :
  (xs.map (fun i => if w i then (if a == i then 1 else 0) else 0)).sum =
    (if a ∈ xs ∧ w a = true then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons,List.sum_cons,ih hn.2,List.mem_cons]
    by_cases he : a = b
    · subst b; simp [hn.1]
    · simp [he]

theorem centerCount_weight (cs : List (CenteredClass n)) (w : Mask n) :
    centerCount cs w = maskWeight w (centerMultiplicity cs) := by
  induction cs with
  | nil =>
    simp [centerCount,maskWeight,centerMultiplicity]
    generalize List.finRange n = xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,Nat.zero_add]; exact ih
  | cons c cs ih =>
    rw [show centerCount (c::cs) w = centerCount cs w + if w c.center then 1 else 0 from List.countP_cons,ih]
    unfold maskWeight centerMultiplicity
    simp only [List.countP_cons]
    have hs : (fun i => if w i = true then cs.countP (fun c => c.center == i) +
      (if c.center == i then 1 else 0) else 0) =
      (fun i => (if w i then cs.countP (fun c => c.center == i) else 0) +
      (if w i then (if c.center == i then 1 else 0) else 0)) := by
      funext i
      cases w i <;> simp
    rw [hs,nat_sum_add,sum_delta _ (List.nodup_finRange n)]
    simp [List.mem_finRange]

theorem diff_sum (xs : List α) (f g : α → Nat) :
    (xs.map (fun i => (f i : Int) - (g i : Int))).sum =
      ((xs.map f).sum : Int) - ((xs.map g).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem all_centers (cs : List (CenteredClass n)) :
    weight (centerMultiplicity cs) = cs.length := by
  have h := centerCount_weight cs (fun _ => true)
  simpa [centerCount,maskWeight,weight,List.countP_true] using h.symm

/-- Actual marked covers on all 4-sets cannot consist of at most 34
    one-exception centered classes and one further intersecting class
    at the stated palette size. This is the manuscript's eight-point
    counting obstruction, without assuming the structural classification. -/
theorem eight_point_obstruction (hn : 8 ≤ n) (cs : List (CenteredClass n))
    (f : Family n) (e : Fin n → Nat)
    (hc : Covers (centralFamilies cs ++ [f]) 1 e)
    (ht : cs.length + 8 = n + weight e) (hsize : cs.length ≤ 34) : False := by
  let d : Fin n → Int := fun i => (centerMultiplicity cs i : Int) - (e i : Int)
  have htot : ((List.finRange n).map d).sum ≤ (n : Int) - 8 := by
    change ((List.finRange n).map (fun i => (centerMultiplicity cs i : Int) - (e i : Int))).sum ≤ _
    rw [diff_sum]
    change (weight (centerMultiplicity cs) : Int) - (weight e : Int) ≤ _
    rw [all_centers]
    omega
  obtain ⟨j,hj,hs⟩ := signed_eight_selection n hn d htot
  have hh : centerCount cs (eightMask j) ≤ maskWeight (eightMask j) e := by
    rw [centerCount_weight]
    have hnod := nodup_map_injective j hj (List.finRange 8) (List.nodup_finRange 8)
    unfold eightMask
    rw [nodeMask_weight _ hnod,nodeMask_weight _ hnod]
    have hx : ((((List.finRange 8).map j).map d).sum) ≤ 0 := by
      rw [List.map_map]; exact hs
    change (((List.finRange 8).map j).map
      (fun i => (centerMultiplicity cs i : Int) - (e i : Int))).sum ≤ 0 at hx
    rw [diff_sum] at hx
    omega
  have hdef : centerCount cs (eightMask j) + [f].length < 2 + maskWeight (eightMask j) e := by
    simp; omega
  have hcontr := thirtyfive_exceptions j hj cs [f] e hc hdef
  omega

#print axioms eight_point_obstruction
#print axioms centerCount_weight
#print axioms nodeMask_weight
end StahlStructure
