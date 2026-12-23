/-
Alternating sign sequences and a bound on the position of each entry.
-/
import FracDenom.FlagsParity

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}
variable {b e : Bool} {p q : ℕ → ℕ}

def dye (b : Bool) : ℕ → Bool
  | 0 => b
  | i+1 => !(dye b i)

theorem dye_flip (b : Bool) (i : ℕ) : dye (!b) i = !(dye b i) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [dye,ih]

theorem dye_even (b : Bool) (i : ℕ) : dye b (2*i) = b := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ,dye,dye,ih,Bool.not_not]

structure Run (X : Finset Letter) (b : Bool) (k : ℕ) (p : ℕ → ℕ) : Prop where
  hit : ∀ i < k, (p i,dye b i) ∈ X
  gap : ∀ i j, i ≤ j → j < k → p i+j ≤ p j+i

theorem Run.grow (h : Run X b k p) (e : X ⊆ Y) : Run Y b k p :=
  ⟨fun i hi => e (h.hit i hi),h.gap⟩

theorem Run.limit (h : Run X b k p) (hx : Face n X) {i : ℕ} (hi : i < k) :
    p i+k ≤ n+i := by
  have he : p (k-1) < n := hx.range _ (h.hit (k-1) (by omega))
  have := h.gap i (k-1) (by omega) (by omega)
  omega

theorem Run.bound (h : Run X b k p) (hx : Face n X) : k ≤ n := by
  by_cases hk : 0 < k
  · have := h.limit hx hk
    omega
  omega

theorem Run.reverse (h : Run X b k p) : Run (bar X) (!b) k p := by
  refine ⟨?_,h.gap⟩
  intro i hi
  simpa [flip,dye_flip] using h.hit i hi

theorem Run.prepend (h : Run X b k p) (he : (m,!b) ∈ X) (hl : m < p 0) :
    ∃ q, Run X (!b) (k+1) q := by
  let q (i : ℕ) := if i = 0 then m else p (i-1)
  have qt (i) : q (i+1) = p i := by simp [q]
  refine ⟨q,?_,?_⟩
  · rintro (_|i) hi
    · exact he
    rw [qt,dye,dye_flip,Bool.not_not]
    exact h.hit i (by omega)
  rintro (_|i) (_|j) hu hv
  · omega
  · rw [qt,show q 0 = m by rfl]
    have := h.gap 0 j (by omega) (by omega)
    omega
  · omega
  rw [qt,qt]
  have := h.gap i j (by omega) (by omega)
  omega

end FracDenom.Flags
