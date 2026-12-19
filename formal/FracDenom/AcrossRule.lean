/-
Conditional tests on arbitrary words. At equality, identifying
two lists enforces the entire rule. Making them disjoint permits
all the other lists to be prescribed even above equality.
-/
import FracDenom.AcrossSupport

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Rings

variable {M V : Type} [Fintype V] [DecidableEq V] {p k : ℕ}

structure Rule (p k : ℕ) (x y : M) (S : Word M → Prop) (G : SimpleGraph V) (a : M → V) :
    Prop where
  connected : G.Connected
  marks : Function.Injective a
  independent : ∀ i j, ¬G.Adj (a i) (a j)
  extend : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, p*s ≤ k*Fintype.card Ω →
    ∀ X : M → Finset Ω, (∀ i, (X i).card = s) →
    ((∀ o, S (membership X o)) ∨ Disjoint (X x) (X y)) →
    ∃ f : Fold G Ω s, ∀ i, f.colors (a i) = X i
  check : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, p*s = k*Fintype.card Ω →
    ∀ f : Fold G Ω s, f.colors (a x) = f.colors (a y) →
    ∀ o, S (membership (f.colors ∘ a) o)

theorem rule [Fintype M] [DecidableEq M] (h : Ratio p k) (x y : M)
    (S : Word M → Prop) (hb : S (fun _ => false)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (a : M → V), Rule p k x y S G a := by
  let T (w : Word M) := w x → ¬w y
  obtain ⟨V,r,t,G,a,e,hd⟩ := (merge p k S T).exact h
  refine ⟨V,r,t,G,a,e.connected,e.marks,hd,?_,?_⟩
  · intro Ω i j s hn X hx hh
    apply (named X).mp
    apply e.accepts
    rcases hh with hr|hr
    · exact (show rows p k S ≤ rows p k S ⊔ rows p k T from le_sup_left) (offer X hx hn hr)
    · have ht (o) : T (membership X o) := by
        simp only [T,membership,decide_eq_true_eq]
        exact fun ho hu => Finset.disjoint_left.mp hr ho hu
      exact (show rows p k T ≤ rows p k S ⊔ rows p k T from le_sup_right) (offer X hx hn ht)
  · intro Ω i j s hn f hx o
    let X := f.colors ∘ a
    have he := e.exact (s,data X) ((named X).mpr ⟨f,fun _ => rfl⟩)
      (by rw [show size (s,data X) = Fintype.card Ω from data_total X]; exact hn)
    apply lock he _ hb _ (present X o)
    intro w hw
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
    rw [← (mem_filter.mp hu).2]
    simp [X,membership,hx]

end FracDenom.Tables.Across
