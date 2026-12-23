/-
At Farey neighbors, adjoining a strictly cheaper Kneser factor
preserves the target test on any graph covered by images of the
target circle. This includes all its higher-ratio palette products.
-/
import FracDenom.FareyRepresentative

open Finset SimpleGraph
namespace FracDenom.Farey
open Rings Splice Interpolation

variable {p k n t : ℕ} {V : Type} {G : SimpleGraph V}

theorem project [NeZero n] (d : Neighbors p k n t)
    (h : ∀ u, ∃ r : circle n t →g G, r 0 = u) :
    HasFold (tensor G (kg p k d.large.den)) t n ↔ HasFold G t n := by
  classical
  have : NeZero p := ⟨(d.large.den.trans d.large.lt).ne'⟩
  have m : Width k (Fin p) := ⟨d.depth,(Fintype.card_fin p).symm ▸ d.spare⟩
  refine ⟨?_,Splice.fst _⟩
  rintro ⟨Ω,i,hc,⟨f⟩⟩
  have he (u) : Rule k (listAt f u) := by
    obtain ⟨r,rfl⟩ := h u
    exact rule d r hc f
  choose v hv using fun u => select (he u) m
  refine ⟨Ω,i,hc,⟨⟨v,?_,?_⟩⟩⟩
  · intro u
    obtain ⟨R,_,hr,_,_,hw,_⟩ := (hv u).pair (hv u) m
    rw [← hw,listAt,dite_eq_left hr]
    exact f.size _
  intro u w e
  obtain ⟨R,S,hr,hs,hd,hx,hy⟩ := (hv u).pair (hv w) m
  rw [← hx,← hy,listAt,listAt,dite_eq_left hr,dite_eq_left hs]
  exact f.separate (show (tensor G (kg p k d.large.den)).Adj (u,⟨R,hr⟩) (w,⟨S,hs⟩)
    from ⟨e,hd⟩)

theorem cheaper (d : Neighbors p k n t) (G : SimpleGraph V) :
    HasFold (tensor G (kg p k d.large.den)) k p := by
  apply Splice.snd
  exact ⟨Fin p,inferInstance,Fintype.card_fin _,⟨⟨Subtype.val,fun x => x.property,
    fun _ _ e => e⟩⟩⟩

theorem products [NeZero n] (d : Neighbors p k n t)
    {I : Type} [Nonempty I] (P : I → Palettes.Layer n t) :
    HasFold (tensor (Palettes.graph P) (kg p k d.large.den)) t n ↔
      HasFold (Palettes.graph P) t n :=
  project d fun u => by
    obtain ⟨r,hr⟩ := Palettes.through d.small u
    exact ⟨Palettes.diagonal r,hr⟩

end FracDenom.Farey
