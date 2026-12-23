/-
An irredundant generator pays for its own bit length on every
bounded-width realization, regardless of the fractional price.
-/
import FracDenom.RouteClassify
import FracDenom.TreeDelay

open SimpleGraph
namespace FracDenom.Exchange

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {w n q : ℕ} {S : AddSubmonoid ℕ}

def Essential (S : AddSubmonoid ℕ) (q : ℕ) :=
  0 < q ∧ q ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, q = a+b → a = 0 ∨ b = 0

theorem size_bound (w n : ℕ) : Tree.size w n ≤ 2^((5*2^w+1)*n) := by
  have h : Tree.height w n ≤ Tree.limit w n := Nat.sqrt_le_self _
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := (2^(w+1)+1)*n)).le
    (h.trans (Tree.limit_pow w n))).trans ?_
  rw [← pow_add,pow_succ]
  exact le_of_eq (congrArg ((2:ℕ) ^ ·) (by ring))

theorem piece_bound (h : TreewidthLE G w) (e : Essential (tightScales G) n) :
    n ≤ Tree.size w (Fintype.card V) := by
  obtain ⟨k,l,u,v⟩ := Tree.tree_pieces h n e.1
  obtain ⟨a,b⟩ := Tree.tight_slice e.2.1 l
  have r := e.2.2 k a (n-k) b (by omega)
  omega

theorem lower (h : TreewidthLE G w) (e : Essential S q)
    (d : ∀ s, TightFold G s ↔ ∃ m ∈ S, s = 3*m) :
    3*q ≤ 2^((5*2^w+1)*Fintype.card V) := by
  apply le_trans _ (size_bound w _)
  refine piece_bound h ⟨by have := e.1; omega,(d _).mpr ⟨_,e.2.1,rfl⟩,?_⟩
  intro a ha b hb g
  obtain ⟨x,hx,rfl⟩ := (d _).mp ha
  obtain ⟨y,hy,rfl⟩ := (d _).mp hb
  have := e.2.2 x hx y hy (by omega)
  omega

omit [Nonempty V] in
theorem fold_data {i j : V} {D : Rounded.Band} (p : Rounded.Shows G i j D) (s : ℕ) :
    TightFold G s ↔ ∃ m ∈ grades G, s = 3*m := by
  constructor
  · intro h
    obtain ⟨m,rfl⟩ := Petal.divides p.1 h
    exact ⟨m,h,rfl⟩
  rintro ⟨m,h,rfl⟩
  exact h

end FracDenom.Exchange
