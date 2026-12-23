/-
The complexity consequence: one-in-three satisfiability as a three-color threshold.

An instance is a trial system with no frequency equalities: a list of triples of literals, of
which exactly one must be true.  Its graph has maximum degree four and linear size, and

* if the instance is satisfiable, the graph has a proper three-coloring;
* if it is not, the graph has `χ_f > 3`.

So `χ_f ≤ 3`, `χ_f = 3`, three-colorability and satisfiability are equivalent on these graphs.
The degree bound and the transfer of trials are cited from `SectorDegree.lean`.

Not formalized: that the reduction runs in polynomial time, that one-in-three satisfiability is
NP-complete (Schaefer), and membership in NP.  Mathlib has no theory of NP.
-/
import FracDenom.Connectivity
import FracDenom.Brooks

open Finset

namespace FracDenom

section General

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- An integral coloring of total `b` at scale one is a proper coloring with `b` colors. -/
theorem IntColoring.colorable {b : ℕ} (l : IntColoring G b 1) : G.Colorable b := by
  classical
  have hcard : Fintype.card (Σ I : Finset V, Fin (l.w I)) = b := by
    rw [Fintype.card_sigma]; simpa using l.total
  have hex : ∀ v, ∃ I : Finset V, v ∈ I ∧ 0 < l.w I := by
    intro v
    by_contra! h
    have h1 := l.cover v
    rw [Finset.sum_eq_zero fun I hI => Nat.le_zero.1 (h I (Finset.mem_filter.1 hI).2)] at h1
    omega
  choose I hI hpos using hex
  let c : V → Σ I : Finset V, Fin (l.w I) := fun v => ⟨I v, ⟨0, hpos v⟩⟩
  have hc : ∀ {u v}, G.Adj u v → c u ≠ c v := by
    intro u v huv h
    have hs : I u = I v := congrArg Sigma.fst h
    exact l.indep (I u) (hpos u).ne' (hI u) (hs ▸ hI v) huv.ne huv
  rw [← hcard]
  exact (SimpleGraph.Coloring.mk c hc).colorable

/-- A coloring may be padded with the empty set to any larger weight. -/
theorem exists_weight_eq (f : FracColoring G) {x : ℝ} (hx : f.weight ≤ x) :
    ∃ g : FracColoring G, g.weight = x := by
  classical
  refine ⟨⟨fun I => f.w I + if I = ∅ then x - f.weight else 0, fun I => ?_, fun I hI => ?_,
    fun v => (f.cover v).trans (Finset.sum_le_sum fun I _ => ?_)⟩, ?_⟩
  · have := f.nonneg I; split_ifs <;> linarith
  · have : I ≠ ∅ := by rintro rfl; exact hI (by simp)
    rw [f.indep I hI, ite_eq_right this, add_zero]
  · split_ifs <;> linarith
  · show ∑ I, (f.w I + if I = ∅ then x - f.weight else 0) = x
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ]
    simp [FracColoring.weight]

end General

namespace OneInThree

open Sectors

variable {W C : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]

/-- A one-in-three instance: triples of literals over the variables `W`. -/
abbrev Instance (W C : Type) := C → Fin 3 → W × Bool

/-- Some assignment makes exactly one literal of every triple true. -/
def Satisfiable (φ : Instance W C) : Prop :=
  ∃ τ : W → Bool, ∀ c, ∃! j, τ (φ c j).1 = (φ c j).2

/-- The instance as a trial system without equalities. -/
def sys (φ : Instance W C) : Sys W C Empty := ⟨φ, Empty.elim⟩

noncomputable local instance (φ : Instance W C) :
    DecidableEq (PortChain.Vertex (Sectors.graph (sys φ))) :=
  fun a b => Sigma.instDecidableEqSigma a b

/-- The graph of an instance. -/
noncomputable abbrev graph (φ : Instance W C) := graph4 (sys φ)

variable (φ : Instance W C)

theorem colorable_of_satisfiable (h : Satisfiable φ) : (graph φ).Colorable 3 := by
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨l, -⟩ := transfer_int4 (sys φ) (s := 1) (fun _ => τ) (fun _ => hτ) (fun e => e.elim)
  exact l.colorable

theorem satisfiable_of_chi_le (h : fracChromaticNumber (graph φ) ≤ 3) : Satisfiable φ := by
  obtain ⟨f, hf⟩ := exists_optimal (graph φ)
  obtain ⟨g, hg⟩ := exists_weight_eq f (hf.trans_le h)
  obtain ⟨Ω, _, p, σ, hm, -⟩ := (transfer_real4 (sys φ) _).1 ⟨g, hg, fun _ => rfl⟩
  obtain ⟨o, -, ho⟩ : ∃ o ∈ (univ : Finset Ω), p o ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hm.total]; exact one_ne_zero)
  exact ⟨σ o, hm.ok o ho⟩

theorem chi_eq_of_satisfiable (h : Satisfiable φ) : fracChromaticNumber (graph φ) = 3 := by
  obtain ⟨τ, hτ⟩ := h
  exact graph4_chi (sys φ) (p := fun _ : Unit => (1 : ℝ)) (σ := fun _ => τ)
    ⟨fun _ => zero_le_one, by simp, fun _ _ => hτ, fun e => e.elim⟩

theorem geometry : (graph φ).Connected ∧ ∀ v, TriangleAt (graph φ) v :=
  ⟨graph4_connected (sys φ),graph4_triangles (sys φ)⟩

/-- **The promise form.**  Satisfiable instances give three-colorable graphs, and unsatisfiable
ones graphs with `χ_f > 3`. -/
theorem gap : (Satisfiable φ → (graph φ).Colorable 3) ∧
    (¬ Satisfiable φ → 3 < fracChromaticNumber (graph φ)) :=
  ⟨colorable_of_satisfiable φ, fun h => not_le.1 fun h' => h (satisfiable_of_chi_le φ h')⟩

theorem chi_le_iff : fracChromaticNumber (graph φ) ≤ 3 ↔ Satisfiable φ :=
  ⟨satisfiable_of_chi_le φ, fun h => (chi_eq_of_satisfiable φ h).le⟩

theorem chi_eq_iff : fracChromaticNumber (graph φ) = 3 ↔ Satisfiable φ :=
  ⟨fun h => satisfiable_of_chi_le φ h.le, chi_eq_of_satisfiable φ⟩

theorem colorable_iff : (graph φ).Colorable 3 ↔ Satisfiable φ := by
  refine ⟨fun ⟨c⟩ => satisfiable_of_chi_le φ ?_, colorable_of_satisfiable φ⟩
  have := fracChromaticNumber_le_of_coloring (graph φ) c fun u v h => c.valid h
  exact_mod_cast this

/-- The size is linear in the numbers of variables and triples. -/
theorem card_le : Fintype.card (PortChain.Vertex (Sectors.graph (sys φ))) ≤
    99 + 198 * Fintype.card W + 99 * Fintype.card C := by
  refine (card_chain_le (sys φ)).trans ?_
  rw [card_vertices]
  simp only [Fintype.card_empty]
  omega

/-- **The reduction**, for the graph constructed from the instance.  It has maximum degree at most
four and linear size, and satisfiability, three-colorability, `χ_f = 3` and `χ_f ≤ 3` agree on it.
(The mere existence of such a graph would be trivial: take `K₃` or `K₄`.) -/
theorem reduction : DegLE (graph φ) 4 ∧
    Fintype.card (PortChain.Vertex (Sectors.graph (sys φ))) ≤
      99 + 198 * Fintype.card W + 99 * Fintype.card C ∧
    ((graph φ).Colorable 3 ↔ Satisfiable φ) ∧ (fracChromaticNumber (graph φ) = 3 ↔ Satisfiable φ) ∧
    (fracChromaticNumber (graph φ) ≤ 3 ↔ Satisfiable φ) :=
  ⟨graph4_degree (sys φ), card_le φ, colorable_iff φ, chi_eq_iff φ, chi_le_iff φ⟩

end OneInThree

end FracDenom
