import HMCoreCapacity
namespace StahlStructure
open StahlFour

theorem mask_cons_eq_tail (a b : Bool) (s t : Mask n)
    (h : Fin.cases a s = (Fin.cases b t : Mask (n+1))) : s = t := by
  funext i
  have hh := congrFun h i.succ
  simpa using hh

theorem mask_cons_eq_head (a b : Bool) (s t : Mask n)
    (h : Fin.cases a s = (Fin.cases b t : Mask (n+1))) : a = b := by
  have hh := congrFun h 0
  simpa using hh

theorem masks_flat_nodup (xs : List (Mask n)) (h : xs.Nodup) :
    (xs.flatMap fun s => [Fin.cases false s,Fin.cases true s] : List (Mask (n+1))).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih h.2,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true,and_true]
      refine ⟨?_,trivial,by simp⟩
      intro he
      have hh := mask_cons_eq_head false true a a he
      contradiction
    · intro s hs t ht he
      obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs hh
      rcases hs with hs | hs <;> rcases hh with hh | hh <;>
        rw [hs,hh] at he <;>
        exact h.1 ((mask_cons_eq_tail _ _ _ _ he).symm ▸ hb)

theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih => exact masks_flat_nodup _ ih

theorem maybeFour_injective {s t : Mask n} {a b : FourSet n}
    (hs : maybeFour s = some a) (ht : maybeFour t = some b) (he : a = b) :
    s = t := by
  have h1 : s = a.val := by
    unfold maybeFour at hs
    split at hs
    · have hh := Option.some.inj hs; exact congrArg Subtype.val hh
    · contradiction
  have h2 : t = b.val := by
    unfold maybeFour at ht
    split at ht
    · have hh := Option.some.inj ht; exact congrArg Subtype.val hh
    · contradiction
  rw [h1,h2,he]

theorem allFour_nodup (n : Nat) : (allFour n).Nodup := by
  unfold allFour
  apply List.Pairwise.filterMap maybeFour _ (masks_nodup n)
  intro a b hab x hx y hy he
  exact hab (maybeFour_injective hx hy he)

theorem hmDistinct_eq_of_nodup [DecidableEq α] (xs : List α) (h : xs.Nodup) :
    hmDistinct xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    simp [hmDistinct,h.1,ih h.2]

theorem hmVertices_eq_allFour (n : Nat) : hmVertices n = allFour n := by
  classical
  exact hmDistinct_eq_of_nodup _ (allFour_nodup _)

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1,0 => 1
  | m+1,k+1 => binom m k + binom m (k+1)

/-- A mask is supported within the allowed ground points. -/
def supported (allowed s : Mask n) : Bool :=
  (List.finRange n).all (fun i => !s i || allowed i)

def maskSize (s : Mask n) : Nat := (List.finRange n).countP s

def countAllowed (allowed : Mask n) (k : Nat) : Nat :=
  (masks n).countP (fun s => decide (maskSize s = k) && supported allowed s)

theorem maskSize_cons (a : Bool) (s : Mask n) :
    maskSize (Fin.cases a s) = maskSize s + if a then 1 else 0 := by
  unfold maskSize
  rw [List.finRange_succ,List.countP_cons,List.countP_map]
  simp [Function.comp_def] <;> rfl

theorem supported_cons (a b : Bool) (w s : Mask n) :
    supported (Fin.cases a w) (Fin.cases b s) = ((!b || a) && supported w s) := by
  simp [supported,List.finRange_succ,Function.comp_def]

theorem sum_counts (xs : List α) (p q : α → Bool) :
    (xs.map (fun a => (if p a then 1 else 0) + (if q a then 1 else 0))).sum =
      xs.countP p + xs.countP q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    omega

theorem masks_count_restrict (p : Mask (n+1) → Bool) :
    (masks (n+1)).countP p =
      (masks n).countP (fun s => p (Fin.cases false s)) +
        (masks n).countP (fun s => p (Fin.cases true s)) := by
  rw [masks,List.countP_flatMap]
  have hh := sum_counts (masks n) (fun s => p (Fin.cases false s))
    (fun s => p (Fin.cases true s))
  simpa [Function.comp_def,List.countP_cons,Nat.add_comm,Nat.add_left_comm] using hh

/-- The exact elementary binomial count for any allowed mask, proved by
    induction rather than by assuming a combinatorial counting axiom. -/
theorem countAllowed_eq_binom (w : Mask n) (k : Nat) :
    countAllowed w k = binom (maskSize w) k := by
  induction n generalizing k with
  | zero =>
    have hw : maskSize w = 0 := rfl
    cases k <;> simp [countAllowed,masks,maskSize,supported,binom,hw]
  | succ n ih =>
    let v : Mask n := fun i => w i.succ
    have hw : w = Fin.cases (w 0) v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [v]
    rw [hw]
    unfold countAllowed
    rw [masks_count_restrict,maskSize_cons]
    cases ha : w 0 <;> cases k with
    | zero =>
      all_goals
        simp only [maskSize_cons,supported_cons,ha,Bool.not_false,Bool.not_true,
          Bool.false_or,Bool.true_or,Bool.true_and,Bool.false_and,Nat.add_zero,
          Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_false, List.countP_false,
          Bool.false_eq_true,↓reduceIte]
        first
        | exact ih v 0
        | have hh := ih v 0
          change (masks n).countP _ = _ at hh
          rw [hh]
          cases maskSize v <;> simp [binom]
    | succ k =>
      all_goals
        simp only [maskSize_cons,supported_cons,ha,Bool.not_false,Bool.not_true,
          Bool.false_or,Bool.true_or,Bool.true_and,Bool.false_and,Nat.add_zero,
          Nat.succ.injEq, Bool.false_eq_true,↓reduceIte,List.countP_false]
        first
        | exact ih v (k+1)
        | have h1 := ih v (k+1)
          have h2 := ih v k
          change (masks n).countP _ = _ at h1 h2
          rw [h1]
          first
          | simp [Bool.and_false,List.countP_false]
          | rw [h2]; simp [binom,Nat.add_comm]

#print axioms masks_nodup
#print axioms hmVertices_eq_allFour
#print axioms countAllowed_eq_binom
end StahlStructure
