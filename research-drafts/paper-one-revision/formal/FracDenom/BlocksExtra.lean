/-
A column for a letter outside the selected blocks is compatible with every other new column.
-/
import FracDenom.BlocksEqual

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U E K : Type} [Fintype U] [DecidableEq U] [DecidableEq E]
    {g : U → K} {e : E → K}
variable {L : Finset (Names U I E) → Finset Ω} {r : Equiv.Perm U}

def extra (u : U) (a : E) (i : I) (z : U) : Names U I E :=
  if z = u then .inr a else .inl (z,i)

omit [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq E] in
theorem extra_valid {a : E} {u : U} (h : e a = g u) (i : I) :
    Valid g e (extra u a i) := by
  constructor
  · intro z w he
    unfold extra at he
    split_ifs at he <;> simp_all
  intro z
  simp only [extra]
  split <;> simp_all [owner]

omit [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq E] in
theorem extras {a b : E} {i j : I} (ha : a ≠ b) (hi : i ≠ j) (u v z w : U) :
    extra u a i z ≠ extra v b j w := by
  unfold extra
  split_ifs <;> simp [ha,hi]

omit [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq E] in
theorem extra_ordinary {i j : I} (hi : i ≠ j) (u : U) (a : E) (b : I) (z w : U) :
    extra u a i z ≠ base (selectBlock {u} j b) w := by
  unfold extra base
  split
  · simp
  next hz =>
    intro h
    obtain ⟨rfl,he⟩ := Prod.mk.inj (Sum.inl.inj h)
    exact hi (by simpa [selectBlock,hz] using he)

omit [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq E] in
theorem extra_constant {i j : I} (hi : i ≠ j) (u : U) (a : E) (z w : U) :
    extra u a i z ≠ base (fun _ => j) w := by
  unfold extra base
  split <;> simp [hi]

def feed (L : Finset (Names U I E) → Finset Ω) (u : U) (a : E) (i : I) :=
  L (univ.image (extra u a i))

def filled (L : Finset (Names U I E) → Finset Ω) (u : U) (a : E) (k i j : I) :=
  if j = k then feed L u a i else L (univ.image (base (selectBlock {u} i j)))

omit [DecidableEq Ω] in
theorem Law.inserted (p : Law t d g e L) {a : E} {u : U} (ha : e a = g u) (k : I) :
    Grid t (filled L u a k) := by
  constructor
  · intro i j
    unfold filled
    split
    · exact p.size (extra_valid ha i)
    exact p.size (valid _ _ _)
  intro i j x y h1 h2
  unfold filled
  split_ifs with hx hy hy
  · exact False.elim (h2 (hx.trans hy.symm))
  · exact p.apart (extra_valid ha i) (valid _ _ _) (extra_ordinary h1 u a y)
  · exact (p.apart (extra_valid ha j) (valid _ _ _) (extra_ordinary h1.symm u a x)).symm
  apply p.many.apart
  intro z
  unfold selectBlock
  split <;> assumption

end FracDenom.Blocks
