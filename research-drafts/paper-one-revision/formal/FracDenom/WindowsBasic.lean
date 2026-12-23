/-
The four-window rule on several alphabets. A move exchanges
one letter in every coordinate, always in the same step.
-/
import FracDenom.FareyRepresentative

open Finset
namespace FracDenom.Windows
open Palettes

abbrev Letter {I : Type} (n : I → ℕ) := ∀ i, Fin (n i)
abbrev Row {I : Type} (n : I → ℕ) := ∀ i, Finset (Fin (n i))

variable {I W : Type} {n k : I → ℕ} {a b x y z w : Letter n}
    {R S T : Row n} {c : Row n → W}

def Wide (n k : I → ℕ) := ∀ i, Farey.Width (k i) (Fin (n i))
def Valid (k : I → ℕ) (R : Row n) := ∀ i, (R i).card = k i
def Sep (a b : Letter n) := ∀ i, a i ≠ b i
def Away (a : Letter n) (R : Row n) := ∀ i, a i ∉ R i
def In (a : Letter n) (R : Row n) := ∀ i, a i ∈ R i
def add (a : Letter n) (R : Row n) : Row n := fun i => insert (a i) (R i)
def Move (a b : Letter n) (R S : Row n) := ∀ i, Change (a i) (b i) (R i) (S i)
def Near (R S : Row n) := ∀ i, Farey.Nearby (R i) (S i)
def Ctx (k : I → ℕ) (a b : Letter n) (R : Row n) :=
  ∀ i, Farey.Context (k i) (a i) (b i) (R i)
def Diff (c : Row n → W) (a b : Letter n) (R : Row n) := c (add a R) ≠ c (add b R)
def Persistent (k : I → ℕ) (c : Row n → W) (a b : Letter n) :=
  Sep a b ∧ ∀ ⦃R⦄, Ctx k a b R → Diff c a b R
def Rule (k : I → ℕ) (c : Row n → W) :=
  ∀ ⦃a b x y z w : Letter n⦄ ⦃R S T : Row n⦄,
    (∀ i, Farey.Run (k i) (a i) (b i) (x i) (y i) (z i) (w i) (R i) (S i) (T i)) →
      Diff c a b R → c (add b S) = c (add b T)

theorem Wide.space (m : Wide n k) (i) : 2*k i+4 ≤ n i := by
  simpa using (m i).spare

theorem Sep.flip (e : Sep a b) : Sep b a := fun i => (e i).symm
theorem Near.flip (h : Near R S) : Near S R := fun i => (h i).flip
theorem Ctx.flip (h : Ctx k a b R) : Ctx k b a R := fun i => (h i).flip
theorem Diff.flip (h : Diff c a b R) : Diff c b a R := Ne.symm h
theorem Persistent.flip (h : Persistent k c a b) : Persistent k c b a :=
  ⟨h.1.flip,fun _ e => (h.2 e.flip).flip⟩

theorem Near.moves (h : Near R S) : ∃ x y, Move x y R S := by
  choose x y e using h
  exact ⟨x,y,e⟩

theorem Move.near (h : Move x y R S) : Near R S := fun i => ⟨_,_,h i⟩

theorem Move.sep (h : Move x y R S) : Sep x y := fun i => (h i).ne

theorem Move.step (h : Move x y R S) (r : Ctx k a b R) (ya : Sep y a) (yb : Sep y b) :
    Ctx k a b S := fun i => (r i).step (h i) (ya i) (yb i)

theorem Move.under (h : Move x y R S) (hr : Away a R) (hy : Sep y a) :
    Move x y (add a R) (add a S) := fun i => Farey.under (h i) (hr i) (hy i)

theorem move (hx : In x R) (hy : Away y R) : ∃ S, Move x y R S := by
  choose S he _ using fun i => change (hx i) (hy i)
  exact ⟨S,he⟩

end FracDenom.Windows
