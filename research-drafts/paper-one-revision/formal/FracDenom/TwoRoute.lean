/-
Signed routes and their lengths. Besides individual tests we allow
the elementary inequalities coming from the sizes alone.
-/
import FracDenom.TwoClosed

open Finset
namespace FracDenom.Two

abbrev Tests (V : Type) := V → V → Bool → ℕ → Prop

variable {V Ω : Type}

inductive Route (n : ℕ) (a : V → ℕ) (T : Tests V) : Tests V
  | stay (i : V) : Route n a T i i false 0
  | small (i j : V) : Route n a T i j false (a i+a j)
  | large (i j : V) : Route n a T i j false (2*n-(a i+a j))
  | gap (i j : V) : Route n a T i j true (n+a j-a i)
  | test {i j b w} : T i j b w → Route n a T i j b w
  | flip {i j b w} : Route n a T i j b w → Route n a T j i b w
  | join {i j k b c u v} : Route n a T i j b u → Route n a T j k c v →
      Route n a T i k (b ^^ c) (u+v)

def Consistent (n : ℕ) (a : V → ℕ) (T : Tests V) :=
  ∀ ⦃i w⦄, Route n a T i i true w → n ≤ w

def Parity (n : ℕ) (a : V → ℕ) (T : Tests V) :=
  ∀ ⦃i j b w⦄, T i j b w → w % 2 = (a i+a j+(if b then n else 0)) % 2

variable {n u v : ℕ} {a : V → ℕ} {T : Tests V} {i j k : V} {b c : Bool}

theorem parity (hr : ∀ i, a i ≤ n) (hp : Parity n a T) : Parity n a (Route n a T) := by
  intro i j b w p
  induction p with
  | stay i => simp; omega
  | small => simp
  | large i j => have := hr i; have := hr j; simp; omega
  | gap i j => have := hr i; simp; omega
  | test h => exact hp h
  | flip _ ih => omega
  | @join i j k b c u v _ _ hu hv =>
    cases b <;> cases c <;> simp at * <;> omega

variable [Fintype Ω] [DecidableEq Ω]

structure Solves (n : ℕ) (a : V → ℕ) (T : Tests V) (X : V → Finset Ω) : Prop where
  size : ∀ i, (X i).card = a i
  test : ∀ ⦃i j b w⦄, T i j b w → cost n (dist (X i) (X j)) b ≤ w

variable {X : V → Finset Ω}

theorem Solves.route (r : Solves n a T X) (hn : Fintype.card Ω = n)
    (p : Route n a T i j b u) : cost n (dist (X i) (X j)) b ≤ u := by
  have hf (i j) : Feasible n (a i) (a j) (dist (X i) (X j)) := by
    rw [← hn,← r.size i,← r.size j]; exact natural _ _
  induction p with
  | stay => simp [cost]
  | small i j => exact (hf i j).upper
  | large i j => have := (hf i j).space; simp [cost]; omega
  | gap i j => have := (hf i j).left; simp [cost]; omega
  | test h => exact r.test h
  | flip _ ih => rw [comm]; exact ih
  | @join i j k b c u v _ _ hu hv =>
    have hh := signed (X i) (X j) (X k) b c
    rw [hn] at hh
    exact hh.trans (Nat.add_le_add hu hv)

theorem Solves.consistent (r : Solves n a T X) (hn : Fintype.card Ω = n) : Consistent n a T :=
  fun _ _ p => by simpa [cost] using r.route hn p

theorem available (n : ℕ) (a : V → ℕ) (T : Tests V) (i j : V) (b : Bool) :
    ∃ w, Route n a T i j b w := by
  cases b
  · exact ⟨_,.small i j⟩
  · exact ⟨_,.gap i j⟩

open Classical in
noncomputable def shortest (n : ℕ) (a : V → ℕ) (T : Tests V) : Lengths V :=
  fun i j b => Nat.find (available n a T i j b)

theorem shortest_route (n : ℕ) (a : V → ℕ) (T : Tests V) (i j : V) (b : Bool) :
    Route n a T i j b (shortest n a T i j b) := by
  classical
  exact Nat.find_spec (available n a T i j b)

theorem Route.bound (p : Route n a T i j b u) : shortest n a T i j b ≤ u := by
  classical
  exact Nat.find_min' (available n a T i j b) p

theorem closed (hr : ∀ i, a i ≤ n) (hp : Parity n a T) (hc : Consistent n a T) :
    Closed n a (shortest n a T) := by
  have e := shortest_route n a T
  refine ⟨hr,?_,fun i j k b c => ((e i j b).join (e j k c)).bound,
    fun i j b => parity hr hp (e i j b), fun i => hc (e i i true),
    fun i j => (Route.small i j).bound,?_,?_⟩
  · intro i j b
    exact le_antisymm (e j i b).flip.bound (e i j b).flip.bound
  · intro i j
    have h := (Route.large (n := n) (T := T) (a := a) i j).bound
    have := hr i; have := hr j; omega
  · intro i j
    have h := (Route.gap (n := n) (T := T) (a := a) i j).bound
    have := hr i; omega

end FracDenom.Two
