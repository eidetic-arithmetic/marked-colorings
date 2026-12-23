/-
Each vertex carries a central Kneser copy and one further copy for each triple.
-/
import FracDenom.DoublingRead
import FracDenom.FoldPrice

open Finset SimpleGraph
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t d : ℕ} {Ω V : Type} {G : SimpleGraph V} {x y : V}
variable {Z e f : Finset (Letters c)} {a b i : Letters c} {o : Ω}
variable {l : Ω → Label c}

abbrev Part (c n : ℕ) := {e : Finset (Letters c) // e.card = n}
abbrev Pair (c : ℕ) := Part c 2
abbrev Tri (c : ℕ) := Part c 3
abbrev Place (c : ℕ) := Option (Tri c) × Pair c
abbrev Nodes (c : ℕ) (V : Type) := V × Place c

theorem third (hc : 3 ≤ c) (z : Tri c) : ∃ i, i ∉ z.val := by
  by_contra! u
  have v := card_le_card (show univ ⊆ z.val from fun x _ => u x)
  rw [card_univ,Fintype.card_fin,z.property] at v
  omega

noncomputable def extra (hc : 3 ≤ c) (z : Tri c) : Letters c := (third hc z).choose

theorem extra_out (hc : 3 ≤ c) (z : Tri c) : extra hc z ∉ z.val := (third hc z).choose_spec

def Inside (u v : Place c) : Prop :=
  Disjoint u.2.val v.2.val ∧ (u.1 = v.1 ∨
    (∃ z, u.1 = some z ∧ u.2.val ⊆ z.val ∧ v.1 = none) ∨
    (∃ z, v.1 = some z ∧ v.2.val ⊆ z.val ∧ u.1 = none))

def Across (hc : 3 ≤ c) (u v : Place c) : Prop :=
  (u.1 = none ∧ v.1 = none ∧ Disjoint u.2.val v.2.val) ∨
  ∃ z : Tri c, u.1 = some z ∧ v.1 = some z ∧
    ∃ a ∈ z.val, ∃ b ∈ z.val, a ≠ b ∧ u.2.val = {a,extra hc z} ∧ v.2.val = {b,extra hc z}

def graph (hc : 3 ≤ c) (G : SimpleGraph V) : SimpleGraph (Nodes c V) where
  Adj u v := (u.1 = v.1 ∧ Inside u.2 v.2) ∨ (G.Adj u.1 v.1 ∧ Across hc u.2 v.2)
  symm := by
    constructor
    rintro u v (⟨e,h,d⟩|⟨e,h⟩)
    · refine .inl ⟨e.symm,h.symm,?_⟩
      rcases d with a|a|a
      · exact .inl a.symm
      · exact .inr (.inr a)
      exact .inr (.inl a)
    refine .inr ⟨e.symm,?_⟩
    rcases h with ⟨a,b,d⟩|⟨z,a,b,i,u,j,v,n,w,t⟩
    · exact .inl ⟨b,a,d.symm⟩
    exact .inr ⟨z,b,a,j,v,i,u,n.symm,t,w⟩
  loopless := by
    constructor
    rintro u (⟨-,h,-⟩|⟨e,-⟩)
    · have w := u.2.2.property
      rw [disjoint_self.mp h,Finset.bot_eq_empty,card_empty] at w
      omega
    exact e.ne rfl

end FracDenom.Doubling
