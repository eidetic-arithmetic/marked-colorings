/-
For arbitrary prescribed girth, the logarithm of the denominator
and the negative logarithm of the rise both attain order N log N on
two-connected subcubic plane graphs. The same inequalities quantify
the cost when the girth is a function of N.
-/
import FracDenom.LadderRate
import FracDenom.LadderPadded

open SimpleGraph
namespace FracDenom.Ladder
open PlanarEmbed PlanarTileGrid PlanarSuperexpEndToEnd
open Theta (Input TwoConnected)

variable {D N : ℕ}

theorem source (hN : onset D ≤ N) :
    ∃ (G : SimpleGraph (Fin (initial D N))) (a b : Fin (initial D N)),
      Input G a b (rate D N) := by
  obtain ⟨G,a,b,e,hn,hp,hd,hc,hg,he,_⟩ :=
    planar_superexp_deg4_end_to_end _ (dimensions hN).1
  refine ⟨G,a,b,e,hn,hp,?_,hc.le,hg,he⟩
  intro x
  obtain ⟨S,hs,h⟩ := hd x
  rw [← Girth.card_nbr]
  exact (Finset.card_le_card (show Girth.nbr _ x ⊆ S from fun _ k => h _ (Girth.mem_nbr.mp k))).trans hs

theorem all_orders (hd : 0 < D) (hN : onset D ≤ N) :
    ∃ (H : SimpleGraph (Fin N)) (a b : Fin N),
      Output D H a b (rate D N) ∧ TwoConnected H ∧ TwoConnected (H ⊔ edge a b) := by
  obtain ⟨G,a,b,h⟩ := source hN
  obtain ⟨U,u,d,K,x,y,hU,hk,hc⟩ := h.core
  rw [Fintype.card_fin] at hU
  let n := N-order D*Fintype.card U
  have hm := (Nat.mul_le_mul_left (order D) (Nat.succ_le_succ hU)).trans (dimensions hN).2.1
  rw [Nat.mul_succ] at hm
  have he : 6*D+2 ≤ order D := by unfold order; nlinarith
  obtain ⟨H,i,j,hout,h₁,h₂⟩ := path hd hk hc (n := n) (by unfold n; omega)
  have hord : Fintype.card (Ear.Vertex (Site D U) n) = N := by
    rw [Fintype.card_sum,size,Fintype.card_fin]; unfold n; omega
  let e := Fintype.equivFinOfCardEq hord
  refine ⟨_,_,_,hout.map e,h₁.map e,?_⟩
  change TwoConnected (H.map e.toEmbedding ⊔ edge (e.toEmbedding i) (e.toEmbedding j))
  rw [← map_sup_edge _ _ hout.ne]
  exact h₂.map e

theorem arbitrary_girth (D N : ℕ) (hd : 0 < D) (hN : onset D ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N),
      a ≠ b ∧ ¬ G.Adj a b ∧
      IsPlanar G ∧ IsPlanar (G ⊔ edge a b) ∧
      DegLE G 3 ∧ DegLE (G ⊔ edge a b) 3 ∧
      ((4*D+4:ℕ) : ℕ∞) ≤ G.egirth ∧ ((4*D+4:ℕ) : ℕ∞) ≤ (G ⊔ edge a b).egirth ∧
      Two.First G (3*D+1) ∧ Two.First (G ⊔ edge a b) (3*D+1) ∧
      TwoConnected G ∧ TwoConnected (G ⊔ edge a b) ∧
      fracChromaticNumber G = 2+1/(3*D+1) ∧
      0 < fracChromaticNumber (G ⊔ edge a b) - base D ∧
      fracChromaticNumber (G ⊔ edge a b) - base D ≤ Real.exp (-(rate D N))/(3*D+1) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge a b) = p/q →
        rate D N ≤ Real.log q := by
  obtain ⟨G,a,b,h,h₁,h₂⟩ := all_orders hd hN
  refine ⟨G,a,b,h.ne,h.missing,isPlanar_mono le_sup_left h.plane,h.plane,
    DegLE.mono le_sup_left h.degree,h.degree,?_,h.wide,h.odd,h.extra,h₁,h₂,h.before,h.rises,
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h.small),
    denominator D h.rises h.small⟩
  apply le_egirth.mpr
  intro v w hw
  have := le_egirth.mp h.wide v _ (hw.mapLe (le_sup_left (b := edge a b)))
  simpa using this

end FracDenom.Ladder
