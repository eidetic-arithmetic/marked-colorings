/-
Projection using common stars. It suffices that each factor
has space to avoid one letter per output name.
-/
import FracDenom.StarRule

open SimpleGraph Finset
namespace FracDenom.Stars
open Rings Splice Windows

variable {p k n t : ℕ} {V Ω I : Type} {N K : I → ℕ}
    {G : SimpleGraph V} [Nonempty I]

theorem meets {m : Room N K} (f : Fold (tensor G (product m)) Ω t)
    {u v : V} (e : G.Adj u v) (z : Ω) : Cross K (Uses (listAt f) u z) (Uses (listAt f) v z) := by
  classical
  intro X Y hx hy hu hv
  rw [Uses,listAt,dite_eq_left hx] at hu
  rw [Uses,listAt,dite_eq_left hy] at hv
  by_contra h
  have he : (tensor G (product m)).Adj (u,⟨X,hx⟩) (v,⟨Y,hy⟩) :=
    ⟨e,fun i => disjoint_left.mpr fun a ha hb => h ⟨⟨i,a⟩,ha,hb⟩⟩
  exact disjoint_left.mp (f.separate he) hu hv

variable [Fintype I] [NeZero n] [NeZero p]

theorem project (d : Pair p k n t) (m : Room N K) (l : ∀ i, K i + n ≤ N i)
    (o : ∀ i, Offers p k (N i) (K i)) (h : ∀ u, ∃ r : circle n t →g G, r 0 = u) :
    HasFold (tensor G (product m)) t n ↔ HasFold G t n := by
  classical
  refine ⟨?_,Splice.fst _⟩
  rintro ⟨Ω,i,hc,⟨f⟩⟩
  have he (u z) : Stable K (Uses (listAt f) u z) := by
    obtain ⟨r,rfl⟩ := h u
    exact rule d o r hc f z
  choose X hx hw using fun u =>
    read m (fun j => by rw [hc]; exact l j) he (fun _ _ e => meets f (G := G) e) u
  refine ⟨Ω,i,hc,⟨⟨fun u => listAt f u (X u),?_,fun u v e => hw u e _ (hx v)⟩⟩⟩
  intro u
  rw [listAt,dite_eq_left (hx u)]
  exact f.size _

theorem products (d : Pair p k n t)
    (m : Room N K) (l : ∀ i, K i + n ≤ N i) (o : ∀ i, Offers p k (N i) (K i))
    {J : Type} [Nonempty J] (P : J → Palettes.Layer n t) :
    HasFold (tensor (Palettes.graph P) (product m)) t n ↔
      HasFold (Palettes.graph P) t n :=
  project d m l o fun u => by
    obtain ⟨r,hr⟩ := Palettes.through d.small u
    exact ⟨Palettes.diagonal r,hr⟩

end FracDenom.Stars
