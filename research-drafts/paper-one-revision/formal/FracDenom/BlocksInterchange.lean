/-
Permuting blocks within their factors, one value of the letter at a time.
-/
import FracDenom.BlocksAlphabet

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U E K : Type} [Fintype U] [DecidableEq U] [DecidableEq E]
    {g : U → K} {e : E → K}
variable {L : Finset (Names U I E) → Finset Ω} {r : Equiv.Perm U}

def move (r : Equiv.Perm U) (S : Finset I) (x : U → I) (u : U) : Names U I E :=
  .inl (if x u ∈ S then r u else u,x u)

omit [Fintype I] [Fintype U] [DecidableEq U] [DecidableEq E] in
theorem same_move {u v : U} {S : Finset I} {x y : U → I}
    (he : move (E := E) r S x u = move r S y v) :
    u = v ∧ x u = y v := by
  have h := Prod.mk.inj (Sum.inl.inj he)
  refine ⟨?_,h.2⟩
  have hu := h.1
  simp only [h.2] at hu
  split at hu
  · exact r.injective hu
  exact hu

omit [Fintype I] [Fintype U] [DecidableEq U] [DecidableEq E] in
theorem valid_move (hr : ∀ u, g (r u) = g u) (e : E → K) (S : Finset I) (x : U → I) :
    Valid g e (move r S x) where
  inj _ _ he := (same_move he).1
  group u := by simp only [move,owner]; split <;> simp [hr]

omit [DecidableEq Ω] in
theorem Law.shift (p : Law t d g e L) (hr : ∀ u, g (r u) = g u) (S : Finset I) :
    Many t d (fun x => L (univ.image (move r S x))) where
  room := p.room
  size _ := p.size (valid_move hr e S _)
  apart h := p.apart (valid_move hr e S _) (valid_move hr e S _) fun u v he => by
    obtain ⟨rfl,hc⟩ := same_move he
    exact h _ hc

theorem Law.fixed (p : Law t d g e L) (hr : ∀ u, g (r u) = g u) (S : Finset I)
    (A : Finset U) : (p.shift hr S).weight A = p.many.weight A := by
  induction S using Finset.induction with
  | empty =>
    apply Square.same _ (p.many.panel A)
    intro i j
    apply congrArg L
    apply congrArg (fun f => univ.image f)
    funext u
    simp [move,base]
  | @insert k S _ ih =>
    refine Eq.trans ?_ ih
    apply Square.agree _ _ (D := {k}) (J := {k}) (by simp) (by simp)
    intro i hi j hj
    apply congrArg L
    apply congrArg (fun f => univ.image f)
    funext u
    have hu : selectBlock A i j u ≠ k := by
      simp only [mem_singleton] at hi hj
      unfold selectBlock
      split <;> assumption
    simp [move,hu]

end FracDenom.Blocks
