/-
Input alphabets are grouped by factor. Each factor has a block for each chosen letter and may have extra letters.
-/
import FracDenom.BlocksSum

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U E K : Type} [Fintype U] [DecidableEq U] [DecidableEq E]
    {g : U → K} {e : E → K}

abbrev Names (U I E : Type) := (U × I) ⊕ E

def owner (g : U → K) (e : E → K) : Names U I E → K
  | .inl (u,_) => g u
  | .inr a => e a

structure Valid (g : U → K) (e : E → K) (v : U → Names U I E) : Prop where
  inj : Function.Injective v
  group : ∀ u, owner g e (v u) = g u

structure Law (t d : ℕ) (g : U → K) (e : E → K) (L : Finset (Names U I E) → Finset Ω) : Prop where
  room : Room I Ω t d
  size : ∀ {v}, Valid g e v → (L (univ.image v)).card = t
  apart : ∀ {v w}, Valid g e v → Valid g e w → (∀ u z, v u ≠ w z) →
    Disjoint (L (univ.image v)) (L (univ.image w))

variable {L : Finset (Names U I E) → Finset Ω}

def base (x : U → I) (u : U) : Names U I E := .inl (u,x u)

omit [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq U] [DecidableEq E] in
theorem valid (g : U → K) (e : E → K) (x : U → I) :
    Valid g e (base x) := by
  refine ⟨fun _ _ h => ?_,fun _ => rfl⟩
  exact congrArg Prod.fst (Sum.inl.inj h)

omit [DecidableEq Ω] in
theorem Law.many (p : Law t d g e L) :
    Many t d (fun x => L (univ.image (base x))) where
  room := p.room
  size _ := p.size (valid _ _ _)
  apart h := p.apart (valid _ _ _) (valid _ _ _) fun u z k => by
    have hu : u = z := congrArg Prod.fst (Sum.inl.inj k)
    subst z
    exact h u (congrArg Prod.snd (Sum.inl.inj k))

noncomputable def Law.value (p : Law t d g e L) (u : U) : ℕ :=
  p.many.weight {u}

theorem Law.sum (p : Law t d g e L) :
    ∑ u, p.value u = t := p.many.total

end FracDenom.Blocks
