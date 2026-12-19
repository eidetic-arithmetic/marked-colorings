/-
After a shear, no two vertices have the same abscissa. Open
segments remain disjoint, including for edges with an endpoint
in common.
-/
import FracDenom.ThetaSegments

open SimpleGraph Finset
namespace FracDenom.Sweep
open PlanarEmbed

abbrev Point := ℝ × ℝ

noncomputable def shear (c : ℝ) (q : Point) : Point := (q.1 + c*q.2,q.2)

theorem into (c : ℝ) : Function.Injective (shear c) := by
  intro a b h
  have he := congrArg Prod.snd h
  change a.2 = b.2 at he
  have hf : a.1+c*a.2 = b.1+c*b.2 := congrArg Prod.fst h
  rw [he] at hf
  exact Prod.ext (add_right_cancel hf) he

theorem linear (c : ℝ) (a b : Point) (t : ℝ) :
    shear c (segPoint a b t) = segPoint (shear c a) (shear c b) t := by
  ext <;> unfold segPoint shear <;> dsimp
  ring

theorem preimage (c : ℝ) {a b q : Point}
    (h : q ∈ ClosedSeg (shear c a) (shear c b)) :
    ∃ u ∈ ClosedSeg a b, shear c u = q := by
  obtain ⟨t,ht,hu,rfl⟩ := h
  exact ⟨_,⟨t,ht,hu,rfl⟩,linear ..⟩

variable {V : Type} {G : SimpleGraph V} {p : V → Point}

theorem change (hp : IsStraightLineEmbedding G p) (c : ℝ) :
    IsStraightLineEmbedding G (shear c ∘ p) := by
  refine ⟨(into c).comp hp.1,?_,?_⟩
  · intro i j k he hi hj h
    obtain ⟨u,hu,heq⟩ := preimage c h
    exact hp.2.1 _ _ _ he hi hj ((into c heq) ▸ hu)
  intro i j k l he he' hi hj hk hl
  apply Set.disjoint_left.mpr
  intro u h h'
  obtain ⟨v,hv,h₁⟩ := preimage c h
  obtain ⟨w,hw,h₂⟩ := preimage c h'
  obtain rfl := into c (h₁.trans h₂.symm)
  exact Set.disjoint_left.mp (hp.2.2 _ _ _ _ he he' hi hj hk hl) hv hw

theorem generic [Fintype V] (hg : IsPlanar G) :
    ∃ p, IsStraightLineEmbedding G p ∧ Function.Injective (fun i => (p i).1) := by
  classical
  obtain ⟨p,hp⟩ := hg
  let slope (ij : V × V) := ((p ij.2).1 - (p ij.1).1) / ((p ij.1).2 - (p ij.2).2)
  obtain ⟨c,hc⟩ := exists_notMem (univ.image slope)
  refine ⟨_,change hp c,?_⟩
  intro i j he
  change (p i).1 + c*(p i).2 = (p j).1 + c*(p j).2 at he
  by_cases hy : (p i).2 = (p j).2
  · rw [hy] at he
    exact hp.1 (Prod.ext (add_right_cancel he) hy)
  exact (hc (mem_image.mpr ⟨(i,j),mem_univ _,(div_eq_iff (sub_ne_zero.mpr hy)).mpr
    (by dsimp; linarith)⟩)).elim

theorem unique (hp : IsStraightLineEmbedding G p)
    {a b u v : V} (h : G.Adj a b) (h' : G.Adj u v)
    {q : Point} (ha : q ∈ ClosedSeg (p a) (p b)) (hb : q ∈ ClosedSeg (p u) (p v))
    (hn : q ≠ p a) (hm : q ≠ p b) : s(a,b) = s(u,v) := by
  by_cases hau : a = u
  · subst u
    rw [Theta.rays hp h h' ha hb hn]
  by_cases hav : a = v
  · subst v
    rw [closedSeg_symm] at hb
    rw [Theta.rays hp h h'.symm ha hb hn,Sym2.eq_swap]
  by_cases hbu : b = u
  · subst u
    rw [closedSeg_symm] at ha
    rw [Theta.rays hp h.symm h' ha hb hm,Sym2.eq_swap]
  by_cases hbv : b = v
  · subst v
    rw [closedSeg_symm] at ha hb
    rw [Theta.rays hp h.symm h'.symm ha hb hm]
  exact (Set.disjoint_left.mp (hp.2.2 _ _ _ _ h h' hau hav hbu hbv) ha hb).elim

end FracDenom.Sweep
