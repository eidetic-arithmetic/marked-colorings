import GraphCloneReduction
import PriceKernelUnsorted

namespace StahlGraphClone
open StahlPrices

theorem cliqueCount_allowed_congr (adj : α → α → Bool) (a b : α → Bool)
    (xs : List (Vertex α)) (h : ∀ x ∈ xs, a x.1 = b x.1) (k : Nat) :
    cliqueCount adj a xs k = cliqueCount adj b xs k := by
  induction xs generalizing a b k with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v,w⟩
    cases k with
    | zero => rfl
    | succ k =>
      simp only [cliqueCount]
      have hv := h (v,w) (by simp)
      have hr : ∀ x ∈ xs, a x.1 = b x.1 := fun x hx => h x (by simp [hx])
      rw [hv, ih a b hr (k+1)]
      have hnext : ∀ x ∈ xs, (a x.1 && adj v x.1) = (b x.1 && adj v x.1) := by
        intro x hx
        rw [hr x hx]
      rw [ih (fun u => a u && adj v u) (fun u => b u && adj v u) hnext k]

theorem cliqueCount_complete_cons (adj : α → α → Bool) (v : α) (w : Nat)
    (xs : List (Vertex α)) (h : ∀ x ∈ xs, adj v x.1 = true) (k : Nat) :
    cliqueCount adj (fun _ => true) ((v,w)::xs) (k+1) =
      cliqueCount adj (fun _ => true) xs (k+1) +
        w * cliqueCount adj (fun _ => true) xs k := by
  simp only [cliqueCount, ite_true, Bool.true_and]
  rw [cliqueCount_allowed_congr adj (adj v) (fun _ => true) xs h k]

theorem fold_add_move (xs : List Nat) (p : Profile) (x : Nat) :
    xs.foldl Profile.add (p.add x) = (xs.foldl Profile.add p).add x := by
  induction xs generalizing p with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [add_swap p x y]
    exact ih (p.add y)

def graphProfile (xs : List (Vertex α)) : Profile :=
  (xs.map Prod.snd).foldl Profile.add {}

theorem graphProfile_cons (x : Vertex α) (xs : List (Vertex α)) :
    graphProfile (x::xs) = (graphProfile xs).add x.2 := by
  simp only [graphProfile,List.map_cons,List.foldl_cons,fold_add_move]

theorem graphProfile_mass (xs : List (Vertex α)) :
    (graphProfile xs).e1 = mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [graphProfile_cons,mass_cons]
    simp only [Profile.add]
    omega

theorem graphProfile_pairs (xs : List (Vertex α)) :
    c2 (mass xs) = (graphProfile xs).edges + (graphProfile xs).e2 := by
  induction xs with
  | nil => simp [c2,mass,graphProfile]
  | cons x xs ih =>
    rw [mass_cons,c2_add,graphProfile_cons]
    simp only [Profile.add, graphProfile_mass]
    omega

theorem complete_counts (adj : α → α → Bool) (xs : List (Vertex α))
    (h : xs.Pairwise (fun u v => adj u.1 v.1 = true)) :
    cliqueCount adj (fun _ => true) xs 1 = (graphProfile xs).e1 ∧
    cliqueCount adj (fun _ => true) xs 2 = (graphProfile xs).e2 ∧
    cliqueCount adj (fun _ => true) xs 3 = (graphProfile xs).e3 ∧
    cliqueCount adj (fun _ => true) xs 4 = (graphProfile xs).e4 := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    rcases x with ⟨v,w⟩
    obtain ⟨hfront,htail⟩ := List.pairwise_cons.mp h
    obtain ⟨h1,h2,h3,h4⟩ := ih htail
    simp only [graphProfile_cons, Profile.add]
    rw [cliqueCount_complete_cons adj v w xs hfront 0,
      cliqueCount_complete_cons adj v w xs hfront 1,
      cliqueCount_complete_cons adj v w xs hfront 2,
      cliqueCount_complete_cons adj v w xs hfront 3,
      cliqueCount_zero,h1,h2,h3,h4]
    simp

theorem cliqueCount_one_le_mass (adj : α → α → Bool) (allowed : α → Bool)
    (xs : List (Vertex α)) : cliqueCount adj allowed xs 1 ≤ mass xs := by
  induction xs with
  | nil => simp [cliqueCount,mass]
  | cons x xs ih =>
    rcases x with ⟨v,w⟩
    simp only [cliqueCount,mass_cons,cliqueCount_zero, Nat.mul_one,Nat.zero_add]
    split <;> omega

theorem cliqueCount_two_le_pairs (adj : α → α → Bool)
    (xs : List (Vertex α)) : cliqueCount adj (fun _ => true) xs 2 ≤ c2 (mass xs) := by
  induction xs with
  | nil => simp [cliqueCount,mass,c2]
  | cons x xs ih =>
    rcases x with ⟨v,w⟩
    simp only [cliqueCount,mass_cons,ite_true,Bool.true_and,c2_add]
    change cliqueCount adj (fun _ => true) xs 2 + w * cliqueCount adj (adj v) xs 1 ≤ c2 w + c2 (mass xs) + w * mass xs
    have h := Nat.mul_le_mul_left w (cliqueCount_one_le_mass adj (adj v) xs)
    omega

/-- Pair-price of the original graph given by the complement.
The edge count is the number of all unordered pairs minus complement edges. -/
def graphPrice (adj : α → α → Bool) (p : Nat) (xs : List (Vertex α)) : Nat :=
  100 * cliqueCount adj (fun _ => true) xs 4 +
    p * (c2 (mass xs) - cliqueCount adj (fun _ => true) xs 2)

theorem graphPrice_signed (adj : α → α → Bool) (p : Nat) (xs : List (Vertex α)) :
    (graphPrice adj p xs : Int) = objective adj p xs + (p : Int) * (c2 (mass xs) : Int) := by
  have h := cliqueCount_two_le_pairs adj xs
  simp only [graphPrice,objective,Int.natCast_add,Int.natCast_mul,Int.ofNat_sub h]
  grind

theorem graphPrice_complete (adj : α → α → Bool) (p : Nat) (xs : List (Vertex α))
    (h : xs.Pairwise (fun u v => adj u.1 v.1 = true)) :
    graphPrice adj p xs = profileValue p (graphProfile xs) := by
  obtain ⟨h1,h2,h3,h4⟩ := complete_counts adj xs h
  simp only [graphPrice,h2,h4,profileValue,graphProfile_pairs,Nat.add_sub_cancel]

/-- Full partition-price inequality for the actual weighted graph objective.
For an arbitrary simple graph use its complement and give each vertex a
singleton part. No premise assumes the symmetrization or the floor. -/
theorem graph_floorPrice (adj : α → α → Bool)
    (symm : ∀ u v, adj u v = adj v u) (p : Nat) (xs : List (Vertex α))
    (hpos : ∀ x ∈ xs, 0 < x.2) :
    floorPrice (mass xs) p ≤ graphPrice adj p xs := by
  obtain ⟨ys,hc,hm,hy,ho⟩ := reduce_to_complete adj symm p xs.length xs (by simp) hpos
  have hpart : ∀ w ∈ ys.map Prod.snd, 0 < w := by
    intro w hw
    obtain ⟨y,hy',hwy⟩ := List.mem_map.mp hw
    rw [← hwy]
    exact hy y hy'
  have hfloor := floorPrice_le_unsorted_partition (mass xs) p (ys.map Prod.snd) hm hpart
  change floorPrice (mass xs) p ≤ profileValue p (graphProfile ys) at hfloor
  rw [← graphPrice_complete adj p ys hc] at hfloor
  have hopt : graphPrice adj p ys ≤ graphPrice adj p xs := by
    have hsy := graphPrice_signed adj p ys
    have hsx := graphPrice_signed adj p xs
    rw [hm] at hsy
    omega
  omega

#print axioms cliqueCount_allowed_congr
#print axioms cliqueCount_complete_cons
#print axioms fold_add_move
#print axioms graphProfile_cons
#print axioms graphProfile_mass
#print axioms graphProfile_pairs
#print axioms complete_counts
#print axioms cliqueCount_one_le_mass
#print axioms cliqueCount_two_le_pairs
#print axioms graphPrice_signed
#print axioms graphPrice_complete
#print axioms graph_floorPrice
end StahlGraphClone
