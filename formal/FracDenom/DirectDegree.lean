/-
Singleton ports, direct equality, and simultaneous real and integral transfer.
-/
import FracDenom.TrialLists
import FracDenom.SectorDegree

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.PortChain
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
noncomputable section

abbrev first (v : V) := root G v 0

lemma first_ne {v w : V} (h : v ≠ w) : first G v ≠ first G w :=
  fun he => h (congrArg Sigma.fst he)

lemma first_degree (v : V) (hn : ∃ w, G.Adj v w) :
    ((graph G).neighborSet (first G v)).ncard = 2 := by
  refine le_antisymm (mark_degree G v _ (by simp [first,mark])) ?_
  let i : Fin (slots G v) := ⟨0, slots_pos G v hn⟩
  have sub : (↑(core G v i) : Set (Vertex G)) ⊆ (graph G).neighborSet (first G v) := by
    intro y hy
    simp only [Finset.mem_coe,core,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact root_adj_cell G v i 1 (by decide) 0 (Or.inl rfl)
    · exact root_adj_cell G v i 2 (by decide) 0 (Or.inl rfl)
  simpa only [Set.ncard_coe_finset,core_card] using Set.ncard_le_ncard sub (Set.toFinite _)

lemma first_join {v w : V} (h : v ≠ w) :
    DegLE (joinAB (graph G) {first G v} {first G w}) 4 := by
  refine (degree_join G h).mono ?_
  intro a b ha
  rw [joinAB_adj] at ha ⊢
  have sub (u : V) : ({first G u} : Finset (Vertex G)) ⊆ mark G u := by simp [first,mark]
  rcases ha with ha | ⟨hne,⟨ha,hb⟩ | ⟨ha,hb⟩⟩
  · exact Or.inl ha
  · exact Or.inr ⟨hne,Or.inl ⟨sub v ha,sub w hb⟩⟩
  · exact Or.inr ⟨hne,Or.inr ⟨sub v ha,sub w hb⟩⟩

theorem project_first (f : FracColoring (graph G)) (hf : f.weight = 3) (v w : V) :
    eventMass (projectFrac G f hf).w {v} {w} = eventMass f.w {first G v} {first G w} := by
  apply ColoringTransport.event_push
  intro I _
  simp [MeetsBoth, Finset.Nonempty, project, first]

theorem project_first_int {s : ℕ} (hs : 1 ≤ s) (f : IntColoring (graph G) 3 s) (v w : V) :
    intEvent (projectInt G hs f).w {v} {w} = intEvent f.w {first G v} {first G w} := by
  apply ColoringTransport.intEvent_push
  intro I _
  simp [MeetsBoth, Finset.Nonempty, project, first]

variable (tri : V → Fin 3 → V) (hzero : ∀ v, tri v 0 = v)
  (htri : ∀ v a b, a ≠ b → G.Adj (tri v a) (tri v b))

include hzero htri in
theorem lift_first (f : FracColoring G) (v w : V) :
    eventMass (liftFrac G tri hzero htri f).w {first G v} {first G w} =
      eventMass f.w {v} {w} := by
  apply ColoringTransport.event_push
  intro I _
  simp [MeetsBoth, Finset.Nonempty, first]

include hzero htri in
theorem lift_first_int {b s : ℕ} (f : IntColoring G b s) (v w : V) :
    intEvent (liftInt G tri hzero htri f).w {first G v} {first G w} =
      intEvent f.w {v} {w} := by
  apply ColoringTransport.intEvent_push
  intro I _
  simp [MeetsBoth, Finset.Nonempty, first]

end
end FracDenom.PortChain

namespace FracDenom.Direct
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sectors.Sys W C E)
noncomputable section

def extraCode (p : W × Bool) : Sym2 (V W C) :=
  s((Sectors.row (.inl p.1) p.2,1), (Sectors.row (.inl (rep Y p.1)) p.2,2))

lemma extra_mem {u v : V W C} (h : extra Y u v) : s(u,v) ∈ Set.range (extraCode Y) := by
  obtain ⟨w,a,hu,hv⟩ := h
  rw [hu,hv]
  exact ⟨(w,a),by simp [extraCode]⟩

lemma edge_cover {u v : V W C} (h : (graph Y).Adj u v) :
    s(u,v) ∈ Set.range (Sectors.edgeCode (base Y)) ∨ s(u,v) ∈ Set.range (extraCode Y) := by
  by_cases h0 : (Sectors.graph (base Y)).Adj u v
  · exact Or.inl (Sectors.edge_in_range _ h0)
  right
  obtain ⟨hne,h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  replace h0 := fun h => h0 ((SimpleGraph.fromRel_adj _ _ _).2 h)
  rcases h with (h | h | h) | (h | h | h)
  · exact (h0 ⟨hne,Or.inl (Or.inl h)⟩).elim
  · exact (h0 ⟨hne,Or.inl (Or.inr h)⟩).elim
  · exact extra_mem Y h
  · exact (h0 ⟨hne,Or.inr (Or.inl h)⟩).elim
  · exact (h0 ⟨hne,Or.inr (Or.inr h)⟩).elim
  · rw [Sym2.eq_swap]; exact extra_mem Y h

local instance : DecidableRel (graph Y).Adj := Classical.decRel _

theorem card_edges_le : (graph Y).edgeFinset.card ≤
    3 + 17 * Fintype.card W + 12 * Fintype.card C := by
  classical
  let code := Sum.elim (Sectors.edgeCode (base Y)) (extraCode Y)
  have hs : (graph Y).edgeFinset ⊆ univ.image code := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      rcases edge_cover Y (SimpleGraph.mem_edgeFinset.1 he : (graph Y).Adj u v) with
        ⟨x,hx⟩ | ⟨x,hx⟩
      · exact Finset.mem_image.2 ⟨Sum.inl x,Finset.mem_univ _,hx⟩
      · exact Finset.mem_image.2 ⟨Sum.inr x,Finset.mem_univ _,hx⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_empty]
  omega

theorem card_chain : Fintype.card (PortChain.Vertex (graph Y)) =
    Fintype.card (V W C) + 8 * (graph Y).edgeFinset.card := by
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
  ring

/-- Expanded constants retain the separate prices of wires and selectors. -/
theorem card_chain_le : Fintype.card (PortChain.Vertex (graph Y)) ≤
    27 + 142 * Fintype.card W + 99 * Fintype.card C := by
  rw [card_chain,card_vertices]
  have := card_edges_le Y
  omega

theorem card_factor : Fintype.card (PortChain.Vertex (graph Y)) ≤
    33 * Fintype.card (V W C) := by
  have := card_chain_le Y
  rw [card_vertices]
  omega

lemma tri_adj (v : V W C) (a b : Fin 3) (h : a ≠ b) :
    (graph Y).Adj (Sectors.tri v a) (Sectors.tri v b) := by
  apply (SimpleGraph.fromRel_adj _ _ _).2
  refine ⟨?_,Or.inl (Or.inl rfl)⟩
  exact fun he => h (add_left_cancel (congrArg Prod.snd he))

lemma has_neighbor (v : V W C) : ∃ w, (graph Y).Adj v w :=
  ⟨Sectors.tri v 1, by simpa only [Sectors.tri_zero] using tri_adj Y v 0 1 (by decide)⟩

scoped instance : DecidableEq (PortChain.Vertex (graph Y)) := fun a b => Sigma.instDecidableEqSigma a b

abbrev graph4 := PortChain.graph (graph Y)
abbrev a4 := PortChain.first (graph Y) alpha
abbrev b4 (w : W) := PortChain.first (graph Y) (beta w)

theorem graph4_degrees : DegLE (graph4 Y) 4 ∧
    ((graph4 Y).neighborSet (a4 Y)).ncard = 2 ∧ ∀ w : W,
    a4 Y ≠ b4 Y w ∧ ((graph4 Y).neighborSet (b4 Y w)).ncard = 2 ∧
    DegLE (joinAB (graph4 Y) {a4 Y} {b4 Y w}) 4 :=
  ⟨PortChain.degree _, PortChain.first_degree _ _ (has_neighbor Y _), fun w =>
    ⟨PortChain.first_ne _ (by simp [alpha,beta]), PortChain.first_degree _ _ (has_neighbor Y _),
     PortChain.first_join _ (by simp [alpha,beta])⟩⟩

theorem graph4_chi {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → W → Bool}
    (hm : Y.Meets p σ) : fracChromaticNumber (graph4 Y) = 3 :=
  PortChain.chi_eq _ Sectors.tri Sectors.tri_zero (tri_adj Y) alpha (chi_eq Y hm)

theorem transfer_real4 (x : W → ℝ) :
    (∃ f : FracColoring (graph4 Y), f.weight = 3 ∧ ∀ w, eventMass f.w {a4 Y} {b4 Y w} = x w) ↔
      ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → W → Bool), Y.Meets p σ ∧
        ∀ w, ∑ o ∈ univ.filter (fun o => σ o w = true), p o = x w := by
  rw [← transfer_real Y x]
  constructor
  · rintro ⟨f,hf,hx⟩
    refine ⟨PortChain.projectFrac _ f hf, PortChain.projectFrac_weight _ f hf, fun w => ?_⟩
    simpa [TableSystem.mark] using (PortChain.project_first _ f hf alpha (beta w)).trans (hx w)
  · rintro ⟨f,hf,hx⟩
    refine ⟨PortChain.liftFrac _ Sectors.tri Sectors.tri_zero (tri_adj Y) f,
      (PortChain.liftFrac_weight _ Sectors.tri Sectors.tri_zero (tri_adj Y) f).trans hf, fun w => ?_⟩
    rw [PortChain.lift_first]
    simpa [TableSystem.mark] using hx w

theorem transfer_int4 {s : ℕ} (σ : Fin s → W → Bool) (hok : ∀ k, Y.Ok (σ k))
    (hc : ∀ e, (univ.filter fun k => σ k (Y.eqn e).1 = true).card =
      (univ.filter fun k => σ k (Y.eqn e).2 = true).card) :
    ∃ l : IntColoring (graph4 Y) 3 s, ∀ w,
      intEvent l.w {a4 Y} {b4 Y w} = (univ.filter fun k => σ k w = true).card := by
  obtain ⟨l,hl⟩ := transfer_int Y σ hok hc
  refine ⟨PortChain.liftInt _ Sectors.tri Sectors.tri_zero (tri_adj Y) l, fun w => ?_⟩
  rw [PortChain.lift_first_int]
  simpa [TableSystem.mark] using hl w

/-- The singleton construction realizes the entire integer count set,
including all of its gaps, simultaneously at all positive scales. -/
theorem transfer_int4_iff {s : ℕ} (hs : 1 ≤ s) (x : W → ℕ) :
    (∃ l : IntColoring (graph4 Y) 3 s, ∀ w, intEvent l.w {a4 Y} {b4 Y w} = x w) ↔
    ∃ σ : Fin s → W → Bool, ListCounts Y x σ := by
  constructor
  · rintro ⟨l,hx⟩
    apply (transfer_int_iff Y hs x).mp
    refine ⟨PortChain.projectInt _ hs l, fun w => ?_⟩
    simpa [TableSystem.mark] using (PortChain.project_first_int _ hs l alpha (beta w)).trans (hx w)
  · rintro ⟨σ,hok,hc,ht⟩
    obtain ⟨l,hl⟩ := transfer_int4 Y σ hok (fun e => by rw [ht,ht,hc])
    exact ⟨l,fun w => (hl w).trans (ht w)⟩

end
end FracDenom.Direct
