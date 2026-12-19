/-
Planar polytope realization. The input to the array can be the unspread
table graph, so the square of the cost of degree reduction never appears.
-/
import FracDenom.BoardMargin
import FracDenom.DirectPolytope

open Finset SimpleGraph
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 1200000
namespace FracDenom.Board
open Base3 PlanarEmbed

variable {m : ℕ} {R U : Type} [Fintype U] [DecidableEq U]
    {A : R → Fin m → ℤ} {c : R → ℤ}

/-- Each event is read at two singleton marks. All tests work in the original drawing. -/
structure Model (A : R → Fin m → ℤ) (c : R → ℤ)
    (H : SimpleGraph U) (a : U) (b : Fin m → U) (p : U → Point) : Prop where
  exact : Exact A c H {a} (fun i => {b i})
  distinct : Function.Injective b
  plane : IsStraightLineEmbedding H p
  degree : DegLE H 4
  joins : ∀ i, ¬ H.Adj a (b i) ∧ IsStraightLineEmbedding (H ⊔ edge a (b i)) p ∧
    DegLE (H ⊔ edge a (b i)) 4

namespace Numbering

theorem realize (N : Numbering U) {G : SimpleGraph U} {b : Fin m → U}
    (ht : ∀ x, TriangleAt G x) (hb : Function.Injective b)
    (h : Exact A c G {N.first} (fun i => {b i})) :
    Model A c (N.tracks.network G) (N.tracks.tip N.first)
      (N.tracks.tip ∘ b) N.layout.position := by
  let L := N.tracks
  have hn (i) : b i ≠ N.first := (disjoint_singleton.mp (h.disj i)).symm
  refine ⟨?_,L.tip_injective.comp hb,N.all_planar G,L.degree G,fun i => N.spoke G (hn i)⟩
  refine ⟨L.chi N.first ht h.chi,fun i =>
      disjoint_singleton.mpr (L.tip_injective.ne (hn i).symm),?_,?_⟩
  · intro s hs z
    rw [← h.int s hs z]
    constructor
    · rintro ⟨l,hl⟩
      obtain ⟨t,he⟩ := L.integral_from (N.covers G) hs l
      exact ⟨t,fun i => (congrArg Nat.cast (fullLaw_count hs he N.first (b i))).symm.trans (hl i)⟩
    · rintro ⟨l,hl⟩
      obtain ⟨t,he⟩ := L.integral_to hs l (fun x => (ht x).noSlack.integral hs l)
      exact ⟨t,fun i => (congrArg Nat.cast (fullLaw_count hs he N.first (b i))).symm.trans (hl i)⟩
  · intro x
    rw [← h.real x]
    constructor
    · rintro ⟨f,hf,hx⟩
      obtain ⟨g,hg,-,he⟩ := L.from_array (N.covers G) f hf
      exact ⟨g,hg,fun i => (fullLaw_pair he N.first (b i)).symm.trans (hx i)⟩
    · rintro ⟨f,hf,hx⟩
      obtain ⟨g,hg,he⟩ := L.to_array f hf
        (fun x => NoSlack.real (b := 2) (ht x).noSlack f (by norm_num [hf]))
      exact ⟨g,hg,fun i => (fullLaw_pair he N.first (b i)).symm.trans (hx i)⟩

end Numbering

theorem Model.minimum [Fintype R] [DecidableEq R]
    {G : SimpleGraph U} {a : U} {b : Fin m → U} {p : U → Point}
    (h : Model A c G a b p) (hr : Margin G a b)
    {x : Fin m → ℝ} (hx : Poly.Mem A c x) {s : ℕ} (hs : 1 ≤ s)
    {z : Fin m → ℕ} (hz : ∀ i, Near (s * x i) (z i)) :
    LeastPalette G a b s z
      (if ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s then 3*s else 3*s+1) := by
  obtain ⟨f,hf,he⟩ := (h.exact.real x).mpr hx
  apply hr.minimum f hf (fun i => by rw [he]; exact hz i)
  rw [hr.tight,← h.exact.int s hs (fun i => (z i : ℤ))]
  simp only [Nat.cast_inj]

end FracDenom.Board

namespace FracDenom.Direct
open Base3 Lin Sectors

variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
  [Fintype E] [DecidableEq E] (Y : Sys W C E)

theorem core_triangles (v : V W C) : TriangleAt (graph Y) v := by
  exact ⟨tri v 1,tri v 2,by simpa only [tri_zero] using tri_adj Y v 0 1 (by decide),
    by simpa only [tri_zero] using tri_adj Y v 0 2 (by decide),tri_adj Y v 1 2 (by decide)⟩

omit [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] in
lemma beta_inj : Function.Injective (beta (W := W) (C := C)) := by
  intro x y h
  simpa [beta,row] using h

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] {A : R → Fin m → ℤ} {c : R → ℤ}

/-- Any exact count program can be applied before taking the planar host. -/
theorem core_exact
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {U : Type} [Fintype U] [DecidableEq U] (P : Count.Prog U) (v : Fin m → U)
    (hs : ∀ u : U → ℝ, P.Sol 1 u → Poly.Mem A c (fun i => u (v i)))
    (hc : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) →
       ∃ u : U → ℕ, P.Sol s u ∧ ∀ i, u (v i) = z i) :
    Exact A c (graph (SectorProg.sys P)) {alpha} (fun i => {beta (SectorProg.wv (v i))}) := by
  let Z := SectorProg.sys P
  refine exact_of hne hbox (fun i => by simp [alpha,beta]) (core_triangles Z alpha).chi ?_ ?_
  · intro f hf
    obtain ⟨Ω, _, p, σ, hm, hx⟩ := (transfer_real Z
      (fun w => eventMass f.w markA (markB w))).1 ⟨f,hf,fun _ => rfl⟩
    simpa only [hx,markA,markB,TableSystem.mark,image_singleton,alpha,beta] using
      hs _ (SectorProg.sound P hm)
  · intro s h1 z hz hA
    obtain ⟨u, hu, huz⟩ := hc s h1 z hz hA
    obtain ⟨hok, heq, hcount⟩ := SectorProg.complete P hu
    obtain ⟨l,hl⟩ := transfer_int Z _ hok heq
    refine ⟨l,fun i => ?_⟩
    simpa [markA,markB,TableSystem.mark,alpha,beta] using
      (hl (SectorProg.wv (v i))).trans ((hcount _).trans (huz i))

/-- Exact real and integral images, distinct marks and degree-preserving straight test edges. -/
theorem planar_polytope (A : R → Fin m → ℤ) (c : R → ℤ)
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (a : U)
      (b : Fin m → U) (p : U → Board.Point), Board.Model A c H a b p ∧ Board.Margin H a b ∧
      Fintype.card U ≤ 164 * (12 + 6 * m + 5421 *
        ∑ r, (CarrySave.rowOnes A c r + rowLength A c r) + 1).choose 2 := by
  obtain ⟨U, i1, i2, P, v, hv, hs, hc, hcost⟩ := CarrySave.polytopeProgram A c
  have h := core_exact hne hbox P v (fun u hu r => by simpa [Poly.val] using hs 1 u hu r)
    (fun s _ z hz hA => hc s z hz hA)
  obtain ⟨N,hN⟩ := Board.Numbering.exists_first
    (alpha (W := SectorProg.PW P) (C := SectorProg.PC P))
  have hr := Rounding.core_spare P hv
  rw [← hN] at h hr
  have hi : Function.Injective (fun i => beta (C := SectorProg.PC P)
      (SectorProg.wv (P := P) (v i))) :=
    beta_inj.comp (Sum.inl_injective.comp hv)
  refine ⟨_,_,_,_,_,_,_,N.realize (core_triangles _) hi h,N.tracks.margin (N.covers _) hr,?_⟩
  rw [N.vertex_card, core_size]
  apply Nat.mul_le_mul_left
  apply Nat.choose_le_choose
  unfold cost at hcost
  omega

end FracDenom.Direct
