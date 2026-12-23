/-
Real optimal-face and multiset semantics of the planar array. Projection
to the exposed terminals is onto all weight-three colorings of the input
with vertex coverages exactly one.
-/
import FracDenom.MarkedImages
import FracDenom.BoardFan

open Finset SimpleGraph
namespace FracDenom
variable {U W V I : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph U} {H : SimpleGraph V} {b s : ℕ}

lemma fullLaw_tight {f : FracColoring G} {g : FracColoring H} {a : I → U} {d : I → V}
    (h : fullLaw f a = fullLaw g d) (i : I) : f.TightAt (a i) ↔ g.TightAt (d i) := by
  have he := congrFun (fullLaw_anchor h i id) (fun _ => 1)
  rw [anchor_total,anchor_total] at he
  unfold FracColoring.TightAt
  rw [he]

lemma fullLaw_count {l : IntColoring G b s} {m : IntColoring H b s} {a : I → U} {d : I → V}
    (hs : 0 < s) (h : fullLaw (l.toFrac hs) a = fullLaw (m.toFrac hs) d) (i j : I) :
    intEvent l.w {a i} {a j} = intEvent m.w {d i} {d j} := by
  have he := fullLaw_pair h i j
  rw [IntColoring.toFrac_event,IntColoring.toFrac_event,
    div_left_inj₀ (by positivity : (s : ℝ) ≠ 0)] at he
  exact_mod_cast he

lemma TriangleAt.chi {u : U} (h : TriangleAt G u) : 3 ≤ fracChromaticNumber G := by
  obtain ⟨v,w,a,c,e⟩ := h
  have hk : G.IsClique ({u,v,w} : Finset U) := by
    intro x hx y hy hne
    simp only [mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | contradiction | assumption | exact a.symm | exact c.symm | exact e.symm
  simpa [a.ne,c.ne,e.ne] using card_le_fracChromaticNumber_of_isClique hk

namespace Board.Tracks
variable {S Ω : Type} {A : Layout S} (L : Tracks A U)

omit [Fintype U] [DecidableEq U] in
theorem forward [Fintype Ω] [DecidableEq Ω] (n : Fintype.card Ω = 3*s) (G : SimpleGraph U) :
    LiftAt G id (L.network G) L.tip Ω s := by
  intro f
  obtain ⟨g,hg⟩ := L.extend n f
  exact ⟨g,fun x => ((L.tip_eq n g x).trans (hg x)).symm⟩

omit [Fintype U] [DecidableEq U] in
theorem backward [Fintype Ω] [DecidableEq Ω] (n : Fintype.card Ω = 3*s) (h : L.Covers G) :
    LiftAt (L.network G) L.tip G id Ω s := by
  intro f
  obtain ⟨g,hg⟩ := L.restrict n h f
  exact ⟨g,fun x => (L.tip_eq n f x).trans (hg x).symm⟩

omit [Fintype U] [DecidableEq U] in
theorem no_slack (G : SimpleGraph U) (x : U) : NoSlack (L.network G) 3 (L.tip x) :=
  noSlack_of_copy (L.tip_ne_mark x x) fun _ _ f => L.tip_eq (Fintype.card_fin _) f x

variable [Fintype S] [DecidableEq S]

theorem from_array (h : L.Covers G) (f : FracColoring (L.network G)) (hf : f.weight = 3) :
    ∃ g : FracColoring G, g.weight = 3 ∧ (∀ v, g.TightAt v) ∧ fullLaw f L.tip = fullLaw g id := by
  have hw : f.weight = ((2+1 : ℕ) : ℝ) := by norm_num [hf]
  obtain ⟨g,hg,he⟩ := lift_real (b := 2) (a := L.tip) (d := id) (H := G) f hw
    (fun i => Or.inl (L.no_slack G i))
    (fun _ _ _ => L.backward (Fintype.card_fin _) h)
  refine ⟨g,by simpa using hg,fun x => ?_,he⟩
  exact (fullLaw_tight he x).mp (NoSlack.real (b := 2) (L.no_slack G x) f hw)

theorem to_array (f : FracColoring G) (hf : f.weight = 3) (ht : ∀ x, f.TightAt x) :
    ∃ g : FracColoring (L.network G), g.weight = 3 ∧ fullLaw f id = fullLaw g L.tip := by
  obtain ⟨g,hg,he⟩ := lift_real (b := 2) (a := id) (d := L.tip) (H := L.network G) f
    (by norm_num [hf]) (fun i => Or.inr (ht i))
    (fun _ _ _ => L.forward (Fintype.card_fin _) G)
  exact ⟨g,by simpa using hg,he⟩

theorem real_iff (h : L.Covers G) (μ : ((U → Bool) → ℝ) → ℝ) :
    (∃ f : FracColoring (L.network G), f.weight = 3 ∧ fullLaw f L.tip = μ) ↔
      ∃ g : FracColoring G, g.weight = 3 ∧ (∀ v, g.TightAt v) ∧ fullLaw g id = μ := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨g,hg,ht,e⟩ := L.from_array h f hf
    exact ⟨g,hg,ht,e.symm⟩
  · rintro ⟨g,hg,ht,rfl⟩
    obtain ⟨f,hf,e⟩ := L.to_array g hg ht
    exact ⟨f,hf,e.symm⟩

theorem integral_from (h : L.Covers G) (hs : 0 < s) (l : IntColoring (L.network G) 3 s) :
    ∃ m : IntColoring G 3 s, fullLaw (l.toFrac hs) L.tip = fullLaw (m.toFrac hs) id :=
  (L.backward (Fintype.card_fin _) h).integral l hs fun i => (L.no_slack G i).integral hs l

theorem integral_to (hs : 0 < s) (l : IntColoring G 3 s) (ht : ∀ x, l.TightAt x) :
    ∃ m : IntColoring (L.network G) 3 s, fullLaw (l.toFrac hs) id = fullLaw (m.toFrac hs) L.tip :=
  (L.forward (Fintype.card_fin _) G).integral l hs ht

theorem chi (x : U) (ht : ∀ v, TriangleAt G v) (hc : fracChromaticNumber G = 3) :
    fracChromaticNumber (L.network G) = 3 := by
  obtain ⟨f,hf⟩ := exists_optimal G
  have hw := hf.trans hc
  have h (v) := NoSlack.real (b := 2) (ht v).noSlack f (by norm_num [hw])
  obtain ⟨g,hg,-⟩ := L.to_array f hw h
  exact le_antisymm ((fracChromaticNumber_le g).trans_eq hg) (L.triangular G x).chi

end Board.Tracks
end FracDenom
