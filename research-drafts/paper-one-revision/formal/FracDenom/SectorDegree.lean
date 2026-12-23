/- Edge count and degree-four exact representation for the triangle compiler. -/
import FracDenom.PortChain
import FracDenom.Base3

open Finset SimpleGraph
namespace FracDenom.Sectors

variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sys W C E)

abbrev EdgeCode (W C E : Type) :=
  (Tab W C E × Fin 3) ⊕ (Wire W E × Bool × Fin 3) ⊕ (Wire W E × Fin 3) ⊕
    (C × Fin 3 × Fin 2) ⊕ (C × Fin 3) ⊕ (E × Bool) ⊕ (E × Bool)

abbrev Vert (W C E : Type) := Tab W C E × Fin 3

/-- Enumerate the three edges per triangle and each of the conflict families.
Repeated or diagonal entries in this list are harmless. -/
def edgeCode : EdgeCode W C E → Sym2 (Vert W C E)
  | Sum.inl (t,i) => s((t,i), (t,i+1))
  | Sum.inr (Sum.inl (x,a,r)) => s((anchor,r), (row x a,r+2))
  | Sum.inr (Sum.inr (Sum.inl (x,r))) => s((row x false,r),(row x true,r))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c,i,d)))) =>
    let j := i + if d = 0 then 1 else 2
    s((row (Sum.inl (Y.lit c i).1) (Y.lit c i).2,0),
      (row (Sum.inl (Y.lit c j).1) (!(Y.lit c j).2),1))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c,j))))) =>
    s((sel c,j),(row (Sum.inl (Y.lit c j).1) (!(Y.lit c j).2),0))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e,a)))))) =>
    s((row (Sum.inl (Y.eqn e).1) a,1),(row (Sum.inr e) a,2))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e,a)))))) =>
    s((row (Sum.inr e) a,2),(row (Sum.inl (Y.eqn e).2) a,0))

omit [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] in
private lemma conf_in_range {u v : Vert W C E} (h : Conf Y u v) :
    s(u,v) ∈ Set.range (edgeCode Y) := by
  rcases h with ⟨x,a,r,rfl,rfl⟩ | ⟨x,r,rfl,rfl⟩ | ⟨c,i,j,hij,hu,hv⟩ |
    ⟨c,j,rfl,rfl⟩ | ⟨e,a,hu,hv⟩ | ⟨e,a,hu,hv⟩
  · exact ⟨Sum.inr (Sum.inl (x,a,r)),rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl (x,r))),rfl⟩
  · obtain ⟨d,hd⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ d : Fin 2, j = i + if d = 0 then 1 else 2) i j hij
    rw [hu,hv,hd]
    exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (c,i,d)))),rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c,j))))),rfl⟩
  · rw [hu,hv]
    exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e,a)))))),by simp [edgeCode]⟩
  · rw [hu,hv]
    exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e,a)))))),by simp [edgeCode]⟩

omit [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] in
lemma edge_in_range {u v : Vert W C E} (h : (graph Y).Adj u v) :
    s(u,v) ∈ Set.range (edgeCode Y) := by
  rcases u with ⟨t,i⟩
  rcases v with ⟨z,j⟩
  obtain ⟨hne,h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  · rcases h with h | h
    · change t = z at h
      subst z
      have hij : i ≠ j := fun h => hne (by rw [h])
      rcases (by decide : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1) i j hij with h | h
      · exact ⟨Sum.inl (t,i),by simp [edgeCode,h]⟩
      · exact ⟨Sum.inl (t,j),by rw [Sym2.eq_swap]; simp [edgeCode,h]⟩
    · exact conf_in_range Y h
  · rcases h with h | h
    · change z = t at h
      subst z
      have hij : i ≠ j := fun h => hne (by rw [h])
      rcases (by decide : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1) i j hij with h | h
      · exact ⟨Sum.inl (t,i),by simp [edgeCode,h]⟩
      · exact ⟨Sum.inl (t,j),by rw [Sym2.eq_swap]; simp [edgeCode,h]⟩
    · rw [Sym2.eq_swap]
      exact conf_in_range Y h

noncomputable local instance : DecidableRel (graph Y).Adj := Classical.decRel _

omit [DecidableEq W] [DecidableEq C] [DecidableEq E] in
theorem card_edges_le : (graph Y).edgeFinset.card ≤
    3 + 15 * Fintype.card W + 19 * Fintype.card E + 12 * Fintype.card C := by
  classical
  have hs : (graph Y).edgeFinset ⊆ univ.image (edgeCode Y) := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      obtain ⟨x,hx⟩ := edge_in_range Y ((SimpleGraph.mem_edgeFinset.1 he) : (graph Y).Adj u v)
      exact Finset.mem_image.2 ⟨x,Finset.mem_univ _,hx⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit]
  omega

omit [DecidableEq W] [DecidableEq C] [DecidableEq E] in
theorem card_chain_le : Fintype.card (PortChain.Vertex (graph Y)) ≤
    33 * Fintype.card (Vert W C E) := by
  rw [PortChain.card_vertices]
  have hs : ∑ v, PortChain.slots (graph Y) v = 2 * (graph Y).edgeFinset.card := by
    calc
      ∑ v, PortChain.slots (graph Y) v = ∑ v, (graph Y).degree v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← SimpleGraph.card_neighborSet_eq_degree]
        unfold PortChain.slots
        congr 1
        exact Subsingleton.elim _ _
      _ = _ := (graph Y).sum_degrees_eq_twice_card_edges
  rw [hs]
  have h := card_edges_le Y
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit] at *
  omega

def tri (v : Vert W C E) (a : Fin 3) : Vert W C E := (v.1,v.2+a)
omit [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] in
lemma tri_zero (v : Vert W C E) : tri v 0 = v := by simp [tri]
omit [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E] in
lemma tri_adj (v : Vert W C E) (a b : Fin 3) (h : a ≠ b) :
    (graph Y).Adj (tri v a) (tri v b) := by
  apply (SimpleGraph.fromRel_adj _ _ _).2
  refine ⟨?_,Or.inl (Or.inl rfl)⟩
  intro he
  exact h (add_left_cancel (congrArg Prod.snd he))

noncomputable local instance : DecidableEq (PortChain.Vertex (graph Y)) := fun a b => Sigma.instDecidableEqSigma a b

noncomputable abbrev graph4 := PortChain.graph (graph Y)
noncomputable abbrev markA4 := PortChain.mark (graph Y) (anchor,0)
noncomputable abbrev markB4 (w : W) := PortChain.mark (graph Y) (row (Sum.inl w) false,1)

theorem graph4_degree : DegLE (graph4 Y) 4 := PortChain.degree _
theorem graph4_degree_join (w : W) : DegLE (joinAB (graph4 Y) (markA4 Y) (markB4 Y w)) 4 :=
  PortChain.degree_join _ (by simp)

theorem graph4_marks : (markA4 Y).card = 2 ∧ ∀ w : W,
    (markB4 Y w).card = 2 ∧ Disjoint (markA4 Y) (markB4 Y w) := by
  have hn (u : Vert W C E) : ∃ w, (graph Y).Adj u w :=
    ⟨tri u 1, by simpa only [tri_zero] using tri_adj Y u 0 1 (by decide)⟩
  exact ⟨PortChain.mark_card _ _ (hn _),fun w =>
    ⟨PortChain.mark_card _ _ (hn _),PortChain.mark_disjoint _ (by simp)⟩⟩

theorem graph4_chi {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → W → Bool}
    (hm : Y.Meets p σ) : fracChromaticNumber (graph4 Y) = 3 :=
  PortChain.chi_eq _ tri tri_zero (tri_adj Y) (anchor,0) (chi_eq Y hm)

theorem transfer_real4 (x : W → ℝ) :
    (∃ f : FracColoring (graph4 Y), f.weight = 3 ∧ ∀ w, eventMass f.w (markA4 Y) (markB4 Y w) = x w) ↔
      ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → W → Bool), Y.Meets p σ ∧
        ∀ w, ∑ o ∈ univ.filter (fun o => σ o w = true), p o = x w := by
  rw [← transfer_real Y x]
  constructor
  · rintro ⟨f,hf,hx⟩
    refine ⟨PortChain.projectFrac _ f hf, PortChain.projectFrac_weight _ f hf, fun w => ?_⟩
    simpa [TableSystem.mark] using (PortChain.projectFrac_event _ f hf (anchor,0)
      (row (Sum.inl w) false,1)).trans (hx w)
  · rintro ⟨f,hf,hx⟩
    refine ⟨PortChain.liftFrac _ tri tri_zero (tri_adj Y) f,
      (PortChain.liftFrac_weight _ tri tri_zero (tri_adj Y) f).trans hf, fun w => ?_⟩
    rw [PortChain.liftFrac_event]
    simpa [TableSystem.mark] using hx w

theorem transfer_int4 {s : ℕ} (σ : Fin s → W → Bool) (hok : ∀ k, Y.Ok (σ k))
    (hc : ∀ e, (univ.filter fun k => σ k (Y.eqn e).1 = true).card =
      (univ.filter fun k => σ k (Y.eqn e).2 = true).card) :
    ∃ l : IntColoring (graph4 Y) 3 s, ∀ w,
      intEvent l.w (markA4 Y) (markB4 Y w) = (univ.filter fun k => σ k w = true).card := by
  obtain ⟨l,hl⟩ := transfer_int Y σ hok hc
  refine ⟨PortChain.liftInt _ tri tri_zero (tri_adj Y) l, fun w => ?_⟩
  rw [PortChain.liftInt_event]
  simpa [TableSystem.mark] using hl w

end FracDenom.Sectors

namespace FracDenom.Base3

open PortChain
variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
/-- The chain preserves an exact representation with singleton marks. -/
theorem Exact.chain {A : R → Fin m → ℤ} {c : R → ℤ}
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} {w : Fin m → V}
    (h : Exact A c G {v} (fun i => {w i}))
    (tri : V → Fin 3 → V) (hzero : ∀ v, tri v 0 = v)
    (htri : ∀ v a b, a ≠ b → G.Adj (tri v a) (tri v b)) :
    Exact A c (PortChain.graph G) (mark G v) (fun i => mark G (w i)) := by
  classical
  refine ⟨chi_eq G tri hzero htri v h.chi, ?_, ?_, ?_⟩
  · intro i
    apply PortChain.mark_disjoint G
    simpa using h.disj i
  · intro s hs z
    rw [← h.int s hs z]
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨projectInt G hs f, fun i => by rw [projectInt_event]; exact hf i⟩
    · rintro ⟨f,hf⟩
      exact ⟨liftInt G tri hzero htri f, fun i => by rw [liftInt_event]; exact hf i⟩
  · intro x
    rw [← h.real x]
    constructor
    · rintro ⟨f,hf,hfx⟩
      exact ⟨projectFrac G f hf, projectFrac_weight G f hf, fun i => by rw [projectFrac_event]; exact hfx i⟩
    · rintro ⟨f,hf,hfx⟩
      exact ⟨liftFrac G tri hzero htri f, (liftFrac_weight G tri hzero htri f).trans hf,
        fun i => by rw [liftFrac_event]; exact hfx i⟩

/-- The bounded-degree interface of the trial-system compiler. -/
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
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (A₀ : Finset U)
      (B : Fin m → Finset U), Exact A c H A₀ B ∧ DegLE H 4 ∧ A₀.card = 2 ∧
      (∀ i, (B i).card = 2 ∧ DegLE (joinAB H A₀ (B i)) 4) ∧
      Fintype.card U ≤ 33 * Fintype.card (Sectors.Vert W C E) := by
  let a : Sectors.Vert W C E := (Sectors.anchor,0)
  let b : Fin m → Sectors.Vert W C E := fun i => (Sectors.row (Sum.inl (v i)) false,1)
  have he := exact_of_sys hne hbox Y v hs hc
  have he' : Exact A c (Sectors.graph Y) {a} (fun i => {b i}) := by
    simpa [a,b,TableSystem.mark] using he
  let G := Sectors.graph Y
  have ht0 : ∀ u : Sectors.Vert W C E, Sectors.tri u 0 = u := Sectors.tri_zero
  have ht : ∀ u x y, x ≠ y → G.Adj (Sectors.tri u x) (Sectors.tri u y) := Sectors.tri_adj Y
  have hn (u) : ∃ w, G.Adj u w := ⟨Sectors.tri u 1, by simpa only [ht0] using ht u 0 1 (by decide)⟩
  refine ⟨Vertex G, inferInstance, (fun a b => Sigma.instDecidableEqSigma a b), PortChain.graph G, mark G a,
    fun i => mark G (b i), he'.chain Sectors.tri ht0 ht, PortChain.degree G, mark_card G a (hn a),
    fun i => ⟨mark_card G _ (hn _), degree_join G (by simp [a,b])⟩, Sectors.card_chain_le Y⟩

/-- Programs give degree-four graphs with mark joins also of degree four. -/
theorem exact_of_prog4 {A : R → Fin m → ℤ} {c : R → ℤ}
    (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {V : Type} [Fintype V] [DecidableEq V] (P : Count.Prog V) (v : Fin m → V)
    (hs : ∀ u : V → ℝ, P.Sol 1 u → Poly.Mem A c (fun i => u (v i)))
    (hc : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) →
       ∃ u : V → ℕ, P.Sol s u ∧ ∀ i, u (v i) = z i) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (A₀ : Finset W)
      (B : Fin m → Finset W), Exact A c G A₀ B ∧ DegLE G 4 ∧ A₀.card = 2 ∧
      (∀ i, (B i).card = 2 ∧ DegLE (joinAB G A₀ (B i)) 4) ∧
      Fintype.card W ≤ 33 * cost P := by
  obtain ⟨U,i1,i2,H,A₀,B,h,hd,ha,hb,hN⟩ := exact_of_sys4 hne hbox (SectorProg.sys P)
    (fun i => SectorProg.wv (v i))
    (fun Ω _ p σ hm => hs _ (SectorProg.sound P hm))
    (fun s h1 z hz hA => by
      obtain ⟨u, hu, huz⟩ := hc s h1 z hz hA
      obtain ⟨hok, heq, hcount⟩ := SectorProg.complete P hu
      exact ⟨fun t => SectorProg.trial P u t, hok, heq, fun i => by rw [hcount, huz]⟩)
  refine ⟨U,i1,i2,H,A₀,B,h,hd,ha,hb,hN.trans ?_⟩
  have hcard : Fintype.card (Sectors.Vert (SectorProg.PW P) (SectorProg.PC P) (SectorProg.PE P)) = cost P := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Fintype.card_bool, cost]
    ring
  rw [hcard]

end FracDenom.Base3
