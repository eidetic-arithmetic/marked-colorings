/-
Recover one list at each vertex while preserving disjointness
over every edge.
-/
import FracDenom.WindowsRule

open SimpleGraph Finset
namespace FracDenom.Windows
open Rings Splice

variable {p k n t : ℕ} {V Ω I : Type} {N K : I → ℕ}
    {G : SimpleGraph V} [Nonempty I]

variable [Fintype I]

theorem project [NeZero n] [NeZero p] (d : Farey.Neighbors p k n t)
    (m : Wide N K) (o : ∀ i, Offers p k (N i) (K i))
    (h : ∀ u, ∃ r : circle n t →g G, r 0 = u) :
    HasFold (tensor G (product m)) t n ↔ HasFold G t n := by
  classical
  refine ⟨?_,Splice.fst _⟩
  rintro ⟨Ω,i,hc,⟨f⟩⟩
  have he (u) : Rule K (listAt f u) := by
    obtain ⟨r,rfl⟩ := h u
    exact rule d o r hc f
  choose v hv using fun u => select (he u) m
  refine ⟨Ω,i,hc,⟨⟨v,?_,?_⟩⟩⟩
  · intro u
    obtain ⟨R,_,hr,_,_,hw,_⟩ := (hv u).pair (hv u) m
    rw [← hw,listAt,dite_eq_left hr]
    exact f.size _
  intro u w e
  obtain ⟨R,S,hr,hs,hd,hx,hy⟩ := (hv u).pair (hv w) m
  rw [← hx,← hy,listAt,listAt,dite_eq_left hr,dite_eq_left hs]
  exact f.separate (show (tensor G (product m)).Adj (u,⟨R,hr⟩) (w,⟨S,hs⟩)
    from ⟨e,hd⟩)

theorem products [NeZero n] [NeZero p] (d : Farey.Neighbors p k n t)
    (m : Wide N K) (o : ∀ i, Offers p k (N i) (K i))
    {J : Type} [Nonempty J] (P : J → Palettes.Layer n t) :
    HasFold (tensor (Palettes.graph P) (product m)) t n ↔
      HasFold (Palettes.graph P) t n :=
  project d m o fun u => by
    obtain ⟨r,hr⟩ := Palettes.through d.small u
    exact ⟨Palettes.diagonal r,hr⟩

end FracDenom.Windows
