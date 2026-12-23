/-
Represent a polytope by one graph with singleton marks, simultaneously on the
optimal face and at every integral scale. An equality of counts has no separate
vertex cost. The program bound keeps additions, pins, and variables separate.
-/
import FracDenom.Connectivity
import FracDenom.CarrySavePolytope
import FracDenom.SparseDegree

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Base3 Lin
variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The marked representation including the degree of every marked vertex. -/
structure Model (A : R → Fin m → ℤ) (c : R → ℤ) {U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) (a : U) (b : Fin m → U) : Prop where
  exact : Exact A c G {a} (fun i => {b i})
  degree : DegLE G 4
  connected : G.Connected
  triangles : ∀ v, TriangleAt G v
  left : (G.neighborSet a).ncard = 2
  right : ∀ i, (G.neighborSet (b i)).ncard = 2
  joined : ∀ i, DegLE (joinAB G {a} {b i}) 4

/-- The transfer theorem applied to an arbitrary trial-system description. -/
theorem exact_of_sys4 {A : R → Fin m → ℤ} {c : R → ℤ}
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E]
    [DecidableEq E] (Y : Sectors.Sys W C E) (v : Fin m → W)
    (hs : ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (σ : Ω → W → Bool), Y.Meets p σ →
      Poly.Mem A c (fun i => ∑ o ∈ univ.filter (fun o => σ o (v i) = true), p o))
    (hc : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) → ∃ σ : Fin s → W → Bool, (∀ k, Y.Ok (σ k)) ∧
        (∀ e, (univ.filter fun k => σ k (Y.eqn e).1 = true).card =
          (univ.filter fun k => σ k (Y.eqn e).2 = true).card) ∧
        ∀ i, (univ.filter fun k => σ k (v i) = true).card = z i) :
    Model A c (graph4 Y) (a4 Y) (fun i => b4 Y (v i)) := by
  obtain ⟨hdeg,ha,hb⟩ := graph4_degrees Y
  refine ⟨?_,hdeg,graph4_connected Y,graph4_triangles Y,ha,fun i => (hb (v i)).2.1,fun i => (hb (v i)).2.2⟩
  refine exact_of hne hbox (fun i => by simp [(hb (v i)).1])
    (PortChain.chi_ge _ alpha (has_neighbor Y _)) ?_ ?_
  · intro f hf
    obtain ⟨Ω, _, p, σ, hm, hx⟩ := (transfer_real4 Y
      (fun w => eventMass f.w {a4 Y} {b4 Y w})).1 ⟨f,hf,fun _ => rfl⟩
    simpa only [hx] using hs Ω p σ hm
  · intro s h1 z hz hA
    obtain ⟨σ, hok, heq, hcount⟩ := hc s h1 z hz hA
    obtain ⟨lam, hlam⟩ := transfer_int4 Y σ hok heq
    exact ⟨lam, fun i => by rw [hlam, hcount]⟩

/-- Exact number of vertices before spreading. -/
theorem core_size {W : Type} [Fintype W] [DecidableEq W] (P : Count.Prog W) :
    Fintype.card (V (SectorProg.PW P) (SectorProg.PC P)) =
    12 + 6 * Fintype.card W + 21 * P.adds.length + 3 * (P.fulls.length + P.zeros.length) := by
  rw [card_vertices]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

def programCost {V : Type} [Fintype V] (P : Count.Prog V) :=
  268 + 142 * Fintype.card V + 525 * P.adds.length + 99 * (P.fulls.length + P.zeros.length)

theorem programCost_le {V : Type} [Fintype V] (P : Count.Prog V) :
    programCost P ≤ 33 * cost P := by unfold programCost cost; omega

/-- The specified graph of a program, retaining access to its original wires. -/
theorem model_of_prog4 {A : R → Fin m → ℤ} {c : R → ℤ}
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {V : Type} [Fintype V] [DecidableEq V] (P : Count.Prog V) (v : Fin m → V)
    (hs : ∀ u : V → ℝ, P.Sol 1 u → Poly.Mem A c (fun i => u (v i)))
    (hc : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) →
       ∃ u : V → ℕ, P.Sol s u ∧ ∀ i, u (v i) = z i) :
    Model A c (graph4 (SectorProg.sys P)) (a4 (SectorProg.sys P))
      (fun i => b4 (SectorProg.sys P) (SectorProg.wv (v i))) ∧
      Fintype.card (PortChain.Vertex (graph (SectorProg.sys P))) ≤ programCost P := by
  have hm := exact_of_sys4 hne hbox (SectorProg.sys P) (fun i => SectorProg.wv (v i))
    (fun Ω _ p σ h => hs _ (SectorProg.sound P h))
    (fun s h1 z hz hA => by
      obtain ⟨u, hu, huz⟩ := hc s h1 z hz hA
      obtain ⟨hok, heq, hcount⟩ := SectorProg.complete P hu
      exact ⟨fun t => SectorProg.trial P u t, hok, heq, fun i => by rw [hcount, huz]⟩)
  refine ⟨hm,(card_chain_le _).trans ?_⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, programCost]
  omega

/-- Price of an exact description by count variables, additions, and pins. -/
theorem exact_of_prog4 {A : R → Fin m → ℤ} {c : R → ℤ}
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {V : Type} [Fintype V] [DecidableEq V] (P : Count.Prog V) (v : Fin m → V)
    (hs : ∀ u : V → ℝ, P.Sol 1 u → Poly.Mem A c (fun i => u (v i)))
    (hc : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) →
       ∃ u : V → ℕ, P.Sol s u ∧ ∀ i, u (v i) = z i) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (a : U)
      (b : Fin m → U), Model A c G a b ∧ Fintype.card U ≤ programCost P := by
  obtain ⟨h,k⟩ := model_of_prog4 hne hbox P v hs hc
  exact ⟨_,_,_,_,_,_,h,k⟩

/-- **Theorem C.** One singleton pair per coordinate, with the carry-save bound. -/
theorem polytope3_carrySave4 (A : R → Fin m → ℤ) (c : R → ℤ)
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (a : U)
      (b : Fin m → U), Model A c G a b ∧
      Fintype.card U ≤ 33 * (12 + 6 * m + 5421 *
        ∑ r, (CarrySave.rowOnes A c r + rowLength A c r)) := by
  obtain ⟨V, i1, i2, P, v, -, hs, hc, hcost⟩ := CarrySave.polytopeProgram A c
  obtain ⟨U, j1, j2, G, a, b, h, hN⟩ := exact_of_prog4 hne hbox P v
    (fun u hu r => by simpa [Poly.val] using hs 1 u hu r) (fun s _ z hz hA => hc s z hz hA)
  exact ⟨U,j1,j2,G,a,b,h,hN.trans ((programCost_le P).trans (Nat.mul_le_mul_left _ hcost))⟩

theorem polytope3_sparse4 (A : R → Fin m → ℤ) (c : R → ℤ)
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (a : U)
      (b : Fin m → U), Model A c G a b ∧
      Fintype.card U ≤ 33 * (12 + 6 * m + 20151 *
        ∑ r, (supportSize A r + 1) * rowLength A c r) := by
  classical
  obtain ⟨U, j1, j2, G, a, b, h, hN⟩ := exact_of_prog4 hne hbox (sparseProg A c)
    Sum.inl (fun u hu r => by simpa [Poly.val] using sparseProg_sound A c hu r)
    (fun s _ z hz hA => sparseProg_complete A c z hz hA)
  exact ⟨U,j1,j2,G,a,b,h,hN.trans ((programCost_le _).trans
    (Nat.mul_le_mul_left _ (sparseProg_cost A c)))⟩

end FracDenom.Direct
