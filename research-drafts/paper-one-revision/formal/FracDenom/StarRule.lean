/-
A name at a fixed vertex defines a stable family on the other
factors. Each of those factors needs to supply just three lists.
-/
import FracDenom.StarSum

open SimpleGraph Finset
namespace FracDenom.Stars
open Rings Splice Windows

variable {p k n t : ℕ} {V Ω I : Type} {N K : I → ℕ}
    {G : SimpleGraph V} [Nonempty I]

def product (m : Room N K) : SimpleGraph {X : Row N // Valid K X} where
  Adj R S := ∀ i, Disjoint (R.val i) (S.val i)
  symm.symm _ _ h := fun i => (h i).symm
  loopless.irrefl R := fun h => by
    obtain ⟨i⟩ := ‹Nonempty I›
    have he : R.val i = ∅ := disjoint_self.mp (h i)
    have hh := R.property i
    have hd := (m i).1
    rw [he,card_empty] at hh
    omega

theorem cheaper (m : Room N K) (G : SimpleGraph V) (i : I) :
    HasFold (tensor G (product m)) (K i) (N i) := by
  apply Splice.snd
  exact ⟨Fin (N i),inferInstance,Fintype.card_fin _,⟨⟨fun R => R.val i,
    fun R => R.property i,fun _ _ e => e i⟩⟩⟩

variable {m : Room N K}

open scoped Classical in
noncomputable def listAt (f : Fold (tensor G (product m)) Ω t) (u : V) (R : Row N) :
    Finset Ω := if h : Valid K R then f.colors (u,⟨R,h⟩) else ∅

theorem rule [NeZero n] [NeZero p] [Fintype Ω] [DecidableEq Ω]
    (d : Pair p k n t) (o : ∀ i, Offers p k (N i) (K i))
    (r : circle n t →g G) (hc : Fintype.card Ω = n)
    (f : Fold (tensor G (product m)) Ω t) (z : Ω) : Stable K (Uses (listAt f) (r 0) z) := by
  classical
  intro X Y Z a b x y u hz e w ha hb
  choose g h₀ h₁ h₂ using fun i => o i (u i) (e i) (w i) (ha i) (hb i)
  let R (i : ZMod p) : Row N := fun j => (g j).colors i
  have hR (i) : Valid K (R i) := fun j => (g j).size i
  let v (i : ZMod p) := (r (d.slow i),(⟨R i,hR i⟩ : {T : Row N // Valid K T}))
  have hv : ∀ ⦃i j⦄, (circle p k).Adj i j →
      (tensor G (product m)).Adj (v i) (v j) := fun _ _ h =>
    ⟨r.map_adj (d.slow.map_adj h),fun l => (g l).separate h⟩
  have he (i : ZMod p) (hi : d.slow i = 0) :
      (f.pull v hv).colors i = listAt f (r 0) (R i) := by
    rw [listAt,dite_eq_left (hR i)]
    change f.colors (r (d.slow i),⟨R i,hR i⟩) = _
    rw [hi]
  have hs := adjacent d hc (f.pull v hv) z
  rw [he 0 d.idle.1,he 1 d.idle.2.1,he 2 d.idle.2.2,
    show R 0 = Y from funext h₀,show R 1 = X from funext h₁,show R 2 = Z from funext h₂] at hs
  exact hs hz

end FracDenom.Stars
