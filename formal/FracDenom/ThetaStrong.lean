/-
At every sufficiently large order the old and switched graphs
are both two-connected, subcubic and planar of girth at least eight.
-/
import FracDenom.EarOutput

open SimpleGraph
namespace FracDenom.Theta
open PlanarEmbed PlanarTileGrid

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}

theorem TwoConnected.map (h : TwoConnected G) (e : V ≃ W) :
    TwoConnected (G.map e.toEmbedding) := by
  have ha {x y} (a : G.Adj x y) : (G.map e.toEmbedding).Adj (e x) (e y) :=
    (map_adj ..).mpr ⟨x,y,a,rfl,rfl⟩
  refine ⟨h.order.trans_eq (Fintype.card_congr e),Connected.map ⟨e,fun a => ha a⟩
    e.surjective h.connected,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective z
  let f : (G.induce {y | y ≠ x}) →g (G.map e.toEmbedding).induce {w | w ≠ e x} :=
    ⟨fun y => ⟨e y.val,e.injective.ne y.2⟩,fun a => ha a⟩
  refine Connected.map f ?_ (h.delete x)
  rintro ⟨w,hw⟩
  obtain ⟨y,rfl⟩ := e.surjective w
  exact ⟨⟨y,fun h => hw (congrArg e h)⟩,rfl⟩

theorem two_connected_orders (N : ℕ) (hN : onset ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N),
      Output G a b (rate N) ∧ TwoConnected G ∧ TwoConnected (G ⊔ edge a b) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge a b) = p/q →
        rate N ≤ Real.log q := by
  obtain ⟨m,G,a,b,hm,h⟩ := source hN
  obtain ⟨U,u,d,K,x,y,hU,hk,hc⟩ := h.core
  rw [Fintype.card_fin] at hU
  let n := N-12*Fintype.card U
  obtain ⟨H,i,j,he,h₁,h₂⟩ := hk.path hc (n := n) (by unfold n; omega)
  have hord : Fintype.card (Ear.Vertex (Site U) n) = N := by
    rw [Fintype.card_sum,order,Fintype.card_fin]; unfold n; omega
  let e := Fintype.equivFinOfCardEq hord
  have h' := he.map e.toEmbedding
  refine ⟨_,_,_,h',h₁.map e,?_,h'.denom⟩
  rw [← map_sup_edge _ _ he.ne]
  exact h₂.map e

theorem subcubic (N : ℕ) (hN : onset ≤ N) :
    ∃ (H : SimpleGraph (Fin N)) (a b : Fin N),
      a ≠ b ∧ ¬ H.Adj a b ∧
      IsPlanar H ∧ IsPlanar (H ⊔ edge a b) ∧
      DegLE H 3 ∧ DegLE (H ⊔ edge a b) 3 ∧
      8 ≤ H.egirth ∧ 8 ≤ (H ⊔ edge a b).egirth ∧
      TwoConnected H ∧ TwoConnected (H ⊔ edge a b) ∧
      fracChromaticNumber H = 9/4 ∧
      0 < fracChromaticNumber (H ⊔ edge a b) - 9/4 ∧
      fracChromaticNumber (H ⊔ edge a b) - 9/4 ≤ Real.exp (-(rate N))/4 ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (H ⊔ edge a b) = p/q →
        rate N ≤ Real.log q := by
  obtain ⟨H,a,b,h,h₁,h₂,hq⟩ := two_connected_orders N hN
  refine ⟨H,a,b,h.ne,h.missing,isPlanar_mono le_sup_left h.plane,h.plane,
    DegLE.mono le_sup_left h.degree,h.degree,?_,h.wide,h₁,h₂,h.before,h.rises,
    by linarith [h.small],hq⟩
  apply le_egirth.mpr
  intro v w hw
  have := le_egirth.mp h.wide v _ (hw.mapLe (le_sup_left (b := edge a b)))
  simpa using this

end FracDenom.Theta
