import PairPrices
namespace StahlPrices

theorem foldMin_seed (ys : List Nat) (a b : Nat) :
    ys.foldl min (min a b) = min a (ys.foldl min b) := by
  induction ys generalizing a b with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [Nat.min_assoc, ih]

theorem foldMin_cap (ys : List Nat) (a b : Nat) (hab : a ≤ b) :
    ys.foldl min a = min a (ys.foldl min b) := by
  rw [← foldMin_seed, Nat.min_eq_left hab]

theorem foldMin_le_seed (ys : List Nat) (a : Nat) :
    ys.foldl min a ≤ a := by
  induction ys generalizing a with
  | nil => simp
  | cons y ys ih =>
    simpa only [List.foldl_cons] using Nat.le_trans (ih (min a y)) (Nat.min_le_left a y)

theorem foldMin_flatMap {α : Type} (xs : List α) (f : α → List Nat)
    (cap seed : Nat) (hsc : seed ≤ cap) :
    (xs.flatMap f).foldl min seed =
      (xs.map (fun x => (f x).foldl min cap)).foldl min seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.foldl_cons]
    have hle : (f x).foldl min seed ≤ cap :=
      Nat.le_trans (foldMin_le_seed (f x) seed) hsc
    rw [ih _ hle, foldMin_cap (f x) seed cap hsc]

def branchPrice (fuel left cap : Nat) (p : Profile) (price ceiling : Nat) : Nat :=
  ((partitions fuel left cap p).map (fun y => 100*y.e4 + price*y.edges)).foldl min ceiling

theorem branchPrice_split (fuel left cap : Nat) (p : Profile) (price ceiling : Nat)
    (hl : left ≠ 0) :
    branchPrice (fuel+1) left cap p price ceiling =
      (((List.range (min left cap)).map (·+1)).map
        (fun x => branchPrice fuel (left-x) x (p.add x) price ceiling)).foldl min ceiling := by
  simp only [branchPrice, partitions, beq_iff_eq, hl, ite_false, List.map_flatMap]
  exact foldMin_flatMap _ _ _ _ (Nat.le_refl _)

theorem floorPrice_split (n price : Nat) (hn : n ≠ 0) :
    floorPrice n price =
      (((List.range n).map (·+1)).map
        (fun x => branchPrice (n-1) (n-x) x (({} : Profile).add x) price (100*c4 n))).foldl min (100*c4 n) := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    simp only [floorPrice, profiles, Nat.succ_sub_one]
    rw [show (n+1) = n.succ from rfl]
    simpa only [branchPrice, Nat.min_self] using branchPrice_split n n.succ n.succ {} price (100*c4 n.succ) (Nat.succ_ne_zero _)

#print axioms foldMin_flatMap
#print axioms floorPrice_split
end StahlPrices
