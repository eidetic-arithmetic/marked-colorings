/-
Specialize the cut count to the paper's straight-line drawings.
The argument allows bridges and isolated vertices.
-/
import FracDenom.SweepLabels
import FracDenom.SweepShear

open SimpleGraph
namespace FracDenom.Sweep
open PlanarEmbed
noncomputable section

variable {V E : Type} {G : SimpleGraph V} {p : V → Point}

theorem orient (x : V → ℝ) (hx : Function.Injective x) (G : SimpleGraph V) :
    ∃ A : Arrows V G.edgeSet, Listed G A ∧ ∀ e, x (A.l e) < x (A.r e) := by
  have hh (e : G.edgeSet) : ∃ i j, s(i,j) = e.val ∧ x i < x j := by
    obtain ⟨z,hz⟩ := e
    change ∃ i j, s(i,j) = z ∧ x i < x j
    induction z using Sym2.inductionOn with
    | _ a b =>
      have he : G.Adj a b := hz
      rcases lt_or_gt_of_ne (hx.ne he.ne) with h|h
      · exact ⟨a,b,rfl,h⟩
      exact ⟨b,a,Sym2.eq_swap,h⟩
  choose i j hi hj using hh
  refine ⟨⟨i,j⟩,⟨?_,?_⟩,hj⟩
  · intro e
    change s(i e,j e) ∈ G.edgeSet
    rw [hi]; exact e.property
  intro e f h
  exact Subtype.ext ((hi e).symm.trans (h.trans (hi f)))

def height (p q : Point) (x : ℝ) :=
  (segPoint p q ((x-p.1)/(q.1-p.1))).2

theorem interval {p q : Point} {x : ℝ} (hp : p.1 < q.1) (hl : p.1 ≤ x) (hr : x ≤ q.1) :
    (x,height p q x) ∈ ClosedSeg p q := by
  have hd := sub_pos.mpr hp
  refine ⟨(x-p.1)/(q.1-p.1),div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (by linarith),Prod.ext ?_ rfl⟩
  simp only [segPoint]
  field_simp
  ring

theorem plot (hp : IsStraightLineEmbedding G p) (hx : Function.Injective (fun i => (p i).1))
    {A : Arrows V E} (ha : Listed G A) (hr : ∀ e, (p (A.l e)).1 < (p (A.r e)).1) :
    Nonempty (Plot A) := by
  refine ⟨⟨fun i => (p i).1,fun i => (p i).2,hx,hr,
    fun e => height (p (A.l e)) (p (A.r e)),?_,?_,?_,?_⟩⟩
  · intro e
    unfold height segPoint
    dsimp
    fun_prop
  · intro e
    simp [height,Theta.start]
  · intro e
    simp [height,div_self (sub_pos.mpr (hr e)).ne',Theta.finish]
  intro e f he t hl hu hl' hu' hh
  have h := interval (hr e) hl.le hu.le
  have h' := interval (hr f) hl' hu'
  rw [hh] at h'
  apply he
  apply ha.unique
  exact unique hp (ha.adj _) (ha.adj _) h h'
    (fun eq => hl.ne' (congrArg Prod.fst eq)) (fun eq => hu.ne (congrArg Prod.fst eq))

variable [Fintype V] [Fintype G.edgeSet] {g : ℕ}

/-- Girth times the number of independent cycles plus one.
It suffices to assume the edge count is at least the order. -/
theorem plane (hp : IsPlanar G) (o : V) (hg : (g : ℕ∞) ≤ G.egirth)
    (he : Fintype.card V ≤ G.edgeFinset.card) :
    g * (G.edgeFinset.card + 2 - Fintype.card V) ≤ 2 * G.edgeFinset.card := by
  obtain ⟨p,hd,hx⟩ := generic hp
  obtain ⟨A,ha,hr⟩ := orient _ hx G
  obtain ⟨D⟩ := plot hd hx ha hr
  rw [edgeFinset_card] at he ⊢
  exact D.bound ha o hg he

theorem rank (hp : IsPlanar G) (o : V) (hg : (g : ℕ∞) ≤ G.egirth) (hg' : 2 < g)
    (he : Fintype.card V ≤ G.edgeFinset.card) :
    (g-2) * (G.edgeFinset.card + 1 - Fintype.card V) + g + 2 ≤ 2 * Fintype.card V := by
  have ht := plane hp o hg he
  let r := G.edgeFinset.card + 1 - Fintype.card V
  change (g-2)*r+g+2 ≤ _
  rw [show G.edgeFinset.card + 2 - Fintype.card V = r+1 by unfold r; omega,
    Nat.mul_succ] at ht
  rw [Nat.sub_mul]
  have : G.edgeFinset.card+1 = r+Fintype.card V := by unfold r; omega
  have hh := Nat.mul_le_mul_right r hg'.le
  omega

theorem budget (hp : IsPlanar G) (o : V) (hg : (g : ℕ∞) ≤ G.egirth) (hg' : 2 < g) :
    G.edgeFinset.card + 1 ≤ Fintype.card V + (2 * Fintype.card V - (g+2))/(g-2) := by
  by_cases he : Fintype.card V ≤ G.edgeFinset.card
  · have h := rank hp o hg hg' he
    have hu : G.edgeFinset.card + 1 - Fintype.card V ≤
        (2 * Fintype.card V - (g+2))/(g-2) := by
      rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
      omega
    omega
  exact (Nat.succ_le_of_lt (lt_of_not_ge he)).trans (Nat.le_add_right _ _)

end
end FracDenom.Sweep
