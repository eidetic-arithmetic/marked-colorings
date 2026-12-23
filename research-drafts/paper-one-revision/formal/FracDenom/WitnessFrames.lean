/-
A maximum attained on two rows, tested by a common permutation on an arbitrary set of positions.
-/
import FracDenom.MajorityTable

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type}

abbrev Frame (X I : Type) := X → Equiv.Perm I

def row (f : Frame X I) (i : I) : X → I := fun x => f x i

noncomputable def mix (f : Frame X I) (S : Finset X) (i j : I) : X → I :=
  fun x => if x ∈ S then f x i else f x j

noncomputable def turn (f : Frame X I) (S : Finset X) (σ : Equiv.Perm I) : Frame X I :=
  fun x => if x ∈ S then σ.trans (f x) else f x

noncomputable def flip (f : Frame X I) (S : Finset X) (i j : I) :=
  turn f S (Equiv.swap i j)

def Hit (a : Option I) (i j : I) := a = some i ∨ a = some j

def Slice (v : Equiv.Perm I → ℕ) :=
  (∃ b, ∀ σ, v σ = b) ∨ (∃ (b : ℕ) (i j : I), ∀ σ, v σ = b + if σ i = j then 0 else 1)

variable [Fintype I] in
structure Rule (L : (X → I) → ℕ) (W : Frame X I → ℕ) (m : ℕ) : Prop where
  size : 3 ≤ Fintype.card I
  least : ∀ f, m ≤ W f
  bounded : ∀ f i, L (row f i) ≤ W f
  twice : ∀ f i, ∃ j, i ≠ j ∧ L (row f j) = W f
  slice : ∀ f S, Slice (fun σ => W (turn f S σ))

variable [Fintype I] in
structure Low (L : (X → I) → ℕ) (W : Frame X I → ℕ) (m : ℕ) (f : Frame X I)
    : Prop extends Rule L W m where
  eq : W f = m

def Shows (W : Frame X I → ℕ) (f : Frame X I) (S : Finset X) (a : Option I) :=
  ∀ i j : I, i ≠ j → W (flip f S i j) = W f + if Hit a i j then 1 else 0

noncomputable def tag (W : Frame X I → ℕ) (f : Frame X I) (S : Finset X) : Option I :=
  Classical.epsilon (Shows W f S)

theorem turn_apply (f : Frame X I) (S : Finset X) (σ : Equiv.Perm I) (i : I) (x : X) :
    turn f S σ x i = if x ∈ S then f x (σ i) else f x i := by
  by_cases h : x ∈ S <;> simp [turn,h]

theorem flip_row (f : Frame X I) (S : Finset X) (i j : I) :
    row (flip f S i j) j = mix f S i j := by
  funext
  simp [row,mix,flip,turn_apply]

theorem flip_fix (f : Frame X I) (S : Finset X) {i j r : I} (hr : r ≠ i) (hs : r ≠ j) :
    row (flip f S i j) r = row f r := by
  funext
  simp [row,flip,turn_apply,Equiv.swap_apply_of_ne_of_ne hr hs]

end FracDenom.Witness
