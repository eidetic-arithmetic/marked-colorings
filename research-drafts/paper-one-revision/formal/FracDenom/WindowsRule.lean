/-
The four-window rule survives adjoining a product of palettes
if each separately offers all triples of exchanges.
-/
import FracDenom.WindowsSum

open SimpleGraph Finset
namespace FracDenom.Windows
open Rings Splice

variable {p k n t : ℕ} {V Ω I : Type} {N K : I → ℕ}
    {G : SimpleGraph V} [Nonempty I]

def product (m : Wide N K) : SimpleGraph {X : Row N // Valid K X} where
  Adj R S := ∀ i, Disjoint (R.val i) (S.val i)
  symm.symm _ _ h := fun i => (h i).symm
  loopless.irrefl R := fun h => by
    obtain ⟨i⟩ := ‹Nonempty I›
    have he : R.val i = ∅ := disjoint_self.mp (h i)
    have hh := R.property i
    have hd := (m i).depth
    rw [he,card_empty] at hh
    omega

theorem cheaper (m : Wide N K) (G : SimpleGraph V) (i : I) :
    HasFold (tensor G (product m)) (K i) (N i) := by
  apply Splice.snd
  exact ⟨Fin (N i),inferInstance,Fintype.card_fin _,⟨⟨fun R => R.val i,
    fun R => R.property i,fun _ _ e => e i⟩⟩⟩

variable {m : Wide N K}

open scoped Classical in
noncomputable def listAt (f : Fold (tensor G (product m)) Ω t) (u : V) (R : Row N) :
    Finset Ω := if h : Valid K R then f.colors (u,⟨R,h⟩) else ∅

theorem rule [NeZero n] [NeZero p] [Fintype Ω] [DecidableEq Ω]
    (d : Farey.Neighbors p k n t) (o : ∀ i, Offers p k (N i) (K i))
    (r : circle n t →g G) (hc : Fintype.card Ω = n)
    (f : Fold (tensor G (product m)) Ω t) : Rule K (listAt f (r 0)) := by
  classical
  intro a b x y z w R S T e
  choose g h₀ h₁ h₂ h₃ using fun i => o i (e i)
  let X (i : ZMod p) : Row N := fun j => (g j).colors i
  have hX (i) : Valid K (X i) := fun j => (g j).size i
  have hn := d.gap
  let u := Farey.descend d.large d.small (by omega)
  let v (i : ZMod p) := (r (u i),(⟨X i,hX i⟩ : {R : Row N // Valid K R}))
  have hv : ∀ ⦃i j⦄, (circle p k).Adj i j →
      (tensor G (product m)).Adj (v i) (v j) := by
    intro i j e
    exact ⟨r.map_adj (u.map_adj e),fun l => (g l).separate e⟩
  have hs := Farey.sparse d.large (by have := d.spare; omega) d.gap d.length hc (f.pull v hv)
  have he (i : ZMod p) (hi : u i = 0) :
      (f.pull v hv).colors i = listAt f (r 0) (X i) := by
    rw [listAt,dite_eq_left (hX i)]
    change f.colors (r (u i),⟨X i,hX i⟩) = _
    rw [hi]
  have hh (j : ℕ) (hj : j ≤ 3) : u (j:ZMod p) = 0 := Farey.idle _ _ _ d.length j hj
  rw [he 0 (by simpa using hh 0 (by decide)),he 1 (by simpa using hh 1 (by decide)),
    he 2 (by simpa using hh 2 (by decide)),he 3 (by simpa using hh 3 le_rfl),
    show X 0 = add a R from funext h₀,show X 1 = add b R from funext h₁,
    show X 2 = add b S from funext h₂,show X 3 = add b T from funext h₃] at hs
  exact hs.resolve_left

end FracDenom.Windows
