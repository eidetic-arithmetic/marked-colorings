import Std
namespace StahlGraphClone

abbrev Vertex (α : Type) := α × Nat

/-- Weighted clique count of an independent blow-up of a labelled graph.
A clique chooses at most one vertex from each part, with multiplicity
equal to the size of the part. 'allowed' tracks adjacency to previously
chosen vertices. -/
def cliqueCount (adj : α → α → Bool) (allowed : α → Bool) :
    List (Vertex α) → Nat → Nat
  | [], k => if k = 0 then 1 else 0
  | (v,w)::vs, 0 => 1
  | (v,w)::vs, k+1 =>
      cliqueCount adj allowed vs (k+1) +
      (if allowed v then w * cliqueCount adj (fun u => allowed u && adj v u) vs k else 0)

theorem cliqueCount_zero (adj : α → α → Bool) (a : α → Bool) (xs : List (Vertex α)) :
    cliqueCount adj a xs 0 = 1 := by
  cases xs with
  | nil => rfl
  | cons x xs => cases x; rfl

theorem cliqueCount_congr (adj : α → α → Bool) (a b : α → Bool)
    (xs : List (Vertex α)) (h : ∀ x, a x = b x) (k : Nat) :
    cliqueCount adj a xs k = cliqueCount adj b xs k := by
  rw [show a = b from funext h]

theorem cliqueCount_swap (adj : α → α → Bool) (symm : ∀ u v, adj u v = adj v u)
    (a : α → Bool) (x y : Vertex α) (xs : List (Vertex α)) (k : Nat) :
    cliqueCount adj a (x::y::xs) k = cliqueCount adj a (y::x::xs) k := by
  rcases x with ⟨u,s⟩
  rcases y with ⟨v,t⟩
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      simp only [cliqueCount, cliqueCount_zero]
      omega
    | succ j =>
      simp only [cliqueCount]
      have hab : (fun z => (a z && adj u z) && adj v z) =
          (fun z => (a z && adj v z) && adj u z) := by
        funext z
        cases a z <;> cases adj u z <;> cases adj v z <;> rfl
      rw [hab, symm v u]
      cases ha : a u <;> cases hb : a v <;> cases hc : adj u v
      all_goals simp only [ha,hb,hc,Bool.false_and,Bool.true_and,if_false,if_true,
        Bool.false_eq_true, Bool.true_eq_false, Nat.add_zero, Nat.zero_add] <;>
        grind

theorem cliqueCount_perm (adj : α → α → Bool) (symm : ∀ u v, adj u v = adj v u)
    {xs ys : List (Vertex α)} (h : xs.Perm ys) (a : α → Bool) (k : Nat) :
    cliqueCount adj a xs k = cliqueCount adj a ys k := by
  induction h generalizing a k with
  | nil => rfl
  | cons x h ih =>
    rcases x with ⟨u,w⟩
    cases k with
    | zero => rfl
    | succ k => simp only [cliqueCount, ih]
  | swap x y xs => exact cliqueCount_swap adj symm a _ _ _ _
  | trans h1 h2 ih1 ih2 => exact (ih1 a k).trans (ih2 a k)

/-- Signed objective on the complement: the omitted constant is
p times the number of all unordered pairs in the original graph. -/
def objective (adj : α → α → Bool) (p : Nat) (xs : List (Vertex α)) : Int :=
  100 * (cliqueCount adj (fun _ => true) xs 4 : Int) -
  (p : Int) * (cliqueCount adj (fun _ => true) xs 2 : Int)

theorem objective_perm (adj : α → α → Bool) (symm : ∀ u v, adj u v = adj v u)
    (p : Nat) {xs ys : List (Vertex α)} (h : xs.Perm ys) :
    objective adj p xs = objective adj p ys := by
  simp only [objective, cliqueCount_perm adj symm h]

theorem cliqueCount_nonadjacent_front (adj : α → α → Bool) (u v : α)
    (s t : Nat) (xs : List (Vertex α)) (h : adj u v = false) (k : Nat) :
    cliqueCount adj (fun _ => true) ((u,s)::(v,t)::xs) (k+1) =
      cliqueCount adj (fun _ => true) xs (k+1) +
      t * cliqueCount adj (adj v) xs k + s * cliqueCount adj (adj u) xs k := by
  cases k with
  | zero => simp [cliqueCount, cliqueCount_zero]
  | succ k => simp [cliqueCount, h]

def marginal (adj : α → α → Bool) (p : Nat) (xs : List (Vertex α)) (v : α) : Int :=
  100 * (cliqueCount adj (adj v) xs 3 : Int) -
  (p : Int) * (cliqueCount adj (adj v) xs 1 : Int)

/-- Exact affine decomposition of the actual graph clique objective
when two independently blown-up nonadjacent labels are moved. -/
theorem objective_nonadjacent_front (adj : α → α → Bool) (p : Nat) (u v : α)
    (s t : Nat) (xs : List (Vertex α)) (h : adj u v = false) :
    objective adj p ((u,s)::(v,t)::xs) =
      objective adj p xs + (s : Int) * marginal adj p xs u + (t : Int) * marginal adj p xs v := by
  simp only [objective, cliqueCount_nonadjacent_front adj u v s t xs h, marginal,
    Int.natCast_add, Int.natCast_mul]
  grind

theorem objective_front_one (adj : α → α → Bool) (p : Nat) (u : α)
    (s : Nat) (xs : List (Vertex α)) :
    objective adj p ((u,s)::xs) = objective adj p xs + (s : Int) * marginal adj p xs u := by
  simp only [objective, cliqueCount, if_true, Bool.true_and, marginal, Int.natCast_add, Int.natCast_mul]
  grind

/-- The actual weighted graph may be replaced by one with fewer
positive parts, without changing total size or increasing objective. -/
theorem clone_front (adj : α → α → Bool) (p : Nat) (u v : α)
    (s t : Nat) (xs : List (Vertex α)) (h : adj u v = false) :
    objective adj p ((u,s+t)::xs) ≤ objective adj p ((u,s)::(v,t)::xs) ∨
    objective adj p ((v,s+t)::xs) ≤ objective adj p ((u,s)::(v,t)::xs) := by
  rw [objective_nonadjacent_front adj p u v s t xs h]
  rw [objective_front_one, objective_front_one]
  simp only [Int.natCast_add]
  by_cases hcost : marginal adj p xs u ≤ marginal adj p xs v
  · left
    rw [Int.add_mul]
    have hm := Int.mul_le_mul_of_nonneg_left hcost (Int.natCast_nonneg t)
    omega
  · right
    rw [Int.add_mul]
    have hh : marginal adj p xs v ≤ marginal adj p xs u := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg s)
    omega

#print axioms cliqueCount_zero
#print axioms cliqueCount_congr
#print axioms cliqueCount_swap
#print axioms cliqueCount_perm
#print axioms objective_perm
#print axioms cliqueCount_nonadjacent_front
#print axioms objective_nonadjacent_front
#print axioms objective_front_one
#print axioms clone_front
end StahlGraphClone
