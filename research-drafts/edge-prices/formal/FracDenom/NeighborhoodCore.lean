/-
A template for a pair that can have the same color. Its common neighborhood is prescribed.
-/
import FracDenom.PairSets
import FracDenom.FoldPrice

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}

inductive Node (I W : Type)
  | a | b | c
  | left (i : I)
  | right (i : I)
  | key (v : W)
  deriving DecidableEq, Fintype

open Node



def relation (K : SimpleGraph W) (ρ : W → I) : Node I W → Node I W → Prop
  | a, .left _ | .left _, a | b, .right _ | .right _, b => True
  | c, .left _ | .left _, c | c, .right _ | .right _, c => True
  | a, .key _ | .key _, a | b, .key _ | .key _, b | c, .key _ | .key _, c => True
  | .left i, .left j | .left i, .right j | .right i, .left j | .right i, .right j => i ≠ j
  | .left i, .key v | .right i, .key v => i ≠ ρ v
  | .key v, .left i | .key v, .right i => ρ v ≠ i
  | .key u, .key v => K.Adj u v
  | _, _ => False

def graph (K : SimpleGraph W) (ρ : W → I) : SimpleGraph (Node I W) where
  Adj := relation K ρ
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp [relation,adj_comm] <;> exact Ne.symm
  loopless := by
    constructor
    intro x
    cases x <;> simp [relation]

lemma adj (x y) : (graph K ρ).Adj x y ↔ relation K ρ x y := Iff.rfl

theorem missing (K : SimpleGraph W) (ρ : W → I) : ¬ (graph K ρ).Adj a b := by
  simp [adj,relation]

theorem common (K : SimpleGraph W) (ρ : W → I) (x : Node I W) :
    (graph K ρ).Adj a x ∧ (graph K ρ).Adj b x ↔ ∃ w, x = key w := by
  cases x <;> simp [adj,relation]

def Proper (K : SimpleGraph W) (ρ : W → I) :=
  ∀ ⦃x y⦄, K.Adj x y → ρ x ≠ ρ y

def row (ρ : W → I) : Node I W → Option I
  | .left i | .right i => some i
  | .key v => some (ρ v)
  | _ => none

theorem colored (p : Proper K ρ) : Proper (graph K ρ) (row ρ) := by
  intro x y
  cases x <;> cases y <;> simp [adj,relation,row]
  exact fun h => p h

def code : Node I W ≃ Option (Option (Option (I ⊕ I ⊕ W))) where
  toFun
    | a => none
    | b => some none
    | c => some (some none)
    | .left i => some (some (some (.inl i)))
    | .right i => some (some (some (.inr (.inl i))))
    | .key v => some (some (some (.inr (.inr v))))
  invFun
    | none => a
    | some none => b
    | some (some none) => c
    | some (some (some (.inl i))) => .left i
    | some (some (some (.inr (.inl i)))) => .right i
    | some (some (some (.inr (.inr v)))) => .key v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|(_|(_|(_|_)))) <;> rfl

theorem order (I W : Type) [Fintype I] [Fintype W] :
    Fintype.card (Node I W) = 3+2*Fintype.card I + Fintype.card W := by
  rw [Fintype.card_congr code]
  simp only [Fintype.card_option,Fintype.card_sum]
  omega

end FracDenom.Neighborhood
