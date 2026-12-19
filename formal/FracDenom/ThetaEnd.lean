/-
Planar subcubic graphs of girth at least eight, at every sufficiently
large order. One edge switches on the denominator lower bound.
-/
import FracDenom.ThetaPlane
import FracDenom.ThetaGirth
import FracDenom.ThetaRate
import FracDenom.PasteWalk

open SimpleGraph
namespace FracDenom.Theta
open PlanarEmbed PlanarTileGrid PlanarSuperexpEndToEnd

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {r : ℝ} {N : ℕ}

structure Input (G : SimpleGraph V) (a b : V) (r : ℝ) : Prop where
  ne : a ≠ b
  missing : ¬ G.Adj a b
  plane : IsPlanar (G ⊔ edge a b)
  degree : DegLE (G ⊔ edge a b) 4
  before : fracChromaticNumber G ≤ 3
  rises : 0 < fracChromaticNumber (G ⊔ edge a b) - 3
  small : fracChromaticNumber (G ⊔ edge a b) - 3 ≤ Real.exp (-r)

structure Output (G : SimpleGraph V) (a b : V) (r : ℝ) : Prop where
  ne : a ≠ b
  missing : ¬ G.Adj a b
  plane : IsPlanar (G ⊔ edge a b)
  degree : DegLE (G ⊔ edge a b) 3
  wide : 8 ≤ (G ⊔ edge a b).egirth
  before : fracChromaticNumber G = 9/4
  rises : 0 < fracChromaticNumber (G ⊔ edge a b) - 9/4
  small : 4*(fracChromaticNumber (G ⊔ edge a b) - 9/4) ≤ Real.exp (-r)

theorem source (hN : onset ≤ N) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (a b : Fin m),
      12*m+12 ≤ N ∧ Input G a b (rate N) := by
  obtain ⟨m,hm,hu,hl⟩ := dimensions hN
  obtain ⟨G,a,b,e,hn,hp,hd,hc,hg,he,_⟩ := planar_superexp_deg4_end_to_end m hm
  refine ⟨m,G,a,b,hu,e,hn,hp,?_,hc.le,hg,he.trans (Real.exp_le_exp.mpr (neg_le_neg hl))⟩
  intro x
  obtain ⟨S,hs,h⟩ := hd x
  rw [← Girth.card_nbr]
  exact (Finset.card_le_card (show Girth.nbr _ x ⊆ S from fun _ k => h _ (Girth.mem_nbr.mp k))).trans hs

theorem Input.replace (h : Input G a b r) :
    ∃ t : Slots V, Assigned (G ⊔ edge a b) t ∧ Output (net G t) (point t a b) (point t b a) r := by
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨t,ht,hp⟩ := planar h.plane h.degree
  obtain ⟨hl,hu⟩ := transfer ht h.rises h.small
  refine ⟨t,ht,fun e => h.ne (congrArg Prod.fst e),fun e => h.missing (point_iff.mp e),?_,?_,?_,
    (threshold (ht.mono le_sup_left)).mpr h.before,?_,?_⟩ <;> rw [← net_join]
  · exact hp
  · exact Theta.degree ht
  · exact girth ht
  · exact hl
  · exact hu

theorem Output.denom (h : Output G a b r) (p : ℤ) (q : ℕ)
    (hq : 0 < q) (he : fracChromaticNumber (G ⊔ edge a b) = p/q) : r ≤ Real.log q :=
  denominator h.rises h.small p q hq he

theorem Output.map {W : Type} [Fintype W] [DecidableEq W] (h : Output G a b r) (e : V ↪ W) :
    Output (G.map e) (e a) (e b) r := by
  let _ : Nonempty V := ⟨a⟩
  have hm := map_sup_edge G e h.ne
  have hf := h.before
  have hr := h.rises
  have he : fracChromaticNumber (G.map e ⊔ edge (e a) (e b)) = fracChromaticNumber (G ⊔ edge a b) :=
    hm ▸ fracChromaticNumber_map _ e (by linarith)
  refine ⟨e.injective.ne h.ne,?_,?_,?_,?_,?_,he.symm ▸ hr,he.symm ▸ h.small⟩
  · intro ha
    obtain ⟨u,v,hg,h₁,h₂⟩ := (SimpleGraph.map_adj _ _ _ _).mp ha
    exact h.missing ((e.injective h₁) ▸ (e.injective h₂) ▸ hg)
  · rw [← hm]; exact isPlanar_map _ e h.plane
  · rw [← hm]; exact DegLE.map e h.degree
  · rw [← hm]
    have h' := Paste.wide_map (g := 8) (G := G ⊔ edge a b) (by simpa using h.wide) e
    simpa using h'
  · rw [fracChromaticNumber_map _ e (by linarith),hf]

theorem all_orders (N : ℕ) (hN : onset ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Output G a b (rate N) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge a b) = p/q →
        rate N ≤ Real.log q := by
  obtain ⟨m,G,a,b,hm,h⟩ := source hN
  obtain ⟨t,_,he⟩ := h.replace
  have hV : Fintype.card (Site (Fin m)) ≤ N := by rw [order,Fintype.card_fin]; omega
  let i := (Fintype.equivFin (Site (Fin m))).toEmbedding.trans (Fin.castLEEmb hV)
  exact ⟨_,_,_,he.map i,(he.map i).denom⟩

end FracDenom.Theta
