import PriceKernelPairBalance
namespace StahlPrices

theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y z => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The numeric floor also bounds every partition given in arbitrary order,
    because sorting does not change its accumulated profile. -/
theorem floorPrice_le_unsorted_partition (n price : Nat) (xs : List Nat)
    (hs : xs.sum = n) (hp : ∀ x ∈ xs, 0 < x) :
    floorPrice n price ≤ profileValue price (xs.foldl Profile.add ({} : Profile)) := by
  let le : Nat → Nat → Bool := fun a b => decide (b ≤ a)
  let ys := xs.mergeSort le
  have hperm : ys.Perm xs := List.mergeSort_perm xs le
  have ht : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at *
    omega
  have htotal : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hd : ys.Pairwise (fun a b => b ≤ a) := by
    simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort ht htotal xs
  have hs' : ys.sum = n := (perm_sum hperm).trans hs
  have hp' : ∀ x ∈ ys, 0 < x := fun x hx => hp x (hperm.mem_iff.mp hx)
  have h := floorPrice_le_partition n price ys hs' hp' hd
  rw [profile_perm hperm _] at h
  exact h

#print axioms floorPrice_le_unsorted_partition
end StahlPrices
