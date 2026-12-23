/-
A circle can discard excess symbols independently at its vertices,
as long as it protects its designated t-set. Conflicts between two
circles see only the two designated subsets of P.
-/
import FracDenom.CircleStock

open Finset
namespace FracDenom.Rings

variable {p k s t n d : ℕ} [NeZero p] {m : ZMod p → ℕ}
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] {c : Ω → ZMod p}
    {P C W C' W' T T' : Finset Ω}

structure Trim (c : Ω → ZMod p) (P C W T : Finset Ω) (t : ℕ) (f : Fold (circle p k) Ω s) :
    Prop where
  parts : Parts P C W t
  below : ∀ {o x}, o ∈ f.colors x → paint c P C W o ∈ arc k x
  keep : ∀ {o x}, o ∈ T → paint c P C W o ∈ arc k x → o ∈ f.colors x

variable (h : Ratio p k) (q : Stock m c P t d)
    {f g : Fold (circle p k) Ω s}

include h q in
theorem trim (b : Balanced p k s t n d m) (u : Parts P C W t) (ht : T.card ≤ s) :
    ∃ f : Fold (circle p k) Ω s, Trim c P C W T t f := by
  let X (i : ZMod p) := bins (paint c P C W) (arc k i)
  have hl (i) : s ≤ (X i).card := by
    unfold X
    rw [bin_sum,sum_congr rfl (fun j _ => q.size_paint h u b j)]
    exact b.enough _
  choose D hk hs hc using fun i => exists_subsuperset_card_eq
    (inter_subset_right : T ∩ X i ⊆ X i)
    ((card_le_card inter_subset_left).trans ht) (hl i)
  have hd {i j} (a : (circle p k).Adj i j) : Disjoint (D i) (D j) := by
    refine disjoint_left.mpr fun o ho ho' => disjoint_left.mp (disjoint_of_adj a)
      (mem_bins.mp (hs i ho)) (mem_bins.mp (hs j ho'))
  exact ⟨⟨D,hc,fun _ _ a => hd a⟩,u,fun {_ i} ho => mem_bins.mp (hs i ho),
    fun {_ i} ho hv => hk i (mem_inter.mpr ⟨ho,mem_bins.mpr hv⟩)⟩

namespace Trim

variable (hf : Trim c P C W T t f) (hg : Trim c P C' W' T' t g)

include h hf hg

omit [Fintype Ω] in
theorem outer_link {i : ℕ} (hi : outer p k i) {y} (a : (circle p k).Adj i y) :
    Disjoint (f.colors i) (g.colors y) := by
  apply disjoint_left.mpr
  intro o ho ho'
  have he : o ∉ P := fun hu => (outer_iff h).mpr ⟨i,hi,hf.below ho⟩ (Stock.on hu)
  have h1 := hf.below ho
  have h2 := hg.below ho'
  rw [Stock.outside he] at h1 h2
  exact disjoint_left.mp (disjoint_of_adj a) h1 h2

include q

theorem across : signal f g ⊆ C ∩ W' := by
  intro o ho
  obtain ⟨h1,h2⟩ := mem_inter.mp ho
  have hl := hf.below h1
  have hr := hg.below h2
  have hp : o ∈ P := by
    by_contra he
    rw [Stock.outside he] at hl hr
    exact disjoint_left.mp (disjoint_of_adj (apart h)) hl hr
  have ha : o ∈ bins (paint c P C W) {0} :=
    mem_bins.mpr (by rw [← left_inside h]; exact mem_inter.mpr ⟨hl,Stock.on hp⟩)
  have hb : o ∈ bins (paint c P C' W') {2} :=
    mem_bins.mpr (by rw [← right_inside h]; exact mem_inter.mpr ⟨hr,Stock.on hp⟩)
  rw [q.first h hf.parts] at ha
  rw [q.third h hg.parts] at hb
  exact mem_inter.mpr ⟨ha,(mem_union.mp hb).resolve_right (fun e => (mem_sdiff.mp e).2 hp)⟩

theorem conflict (hd : Disjoint C W') : Disjoint (f.colors (left p k)) (g.colors 2) := by
  refine disjoint_left.mpr fun o ho ho' => ?_
  have ht := mem_inter.mp (hf.across h q hg (mem_inter.mpr ⟨ho,ho'⟩))
  exact disjoint_left.mp hd ht.1 ht.2

omit hf hg in
theorem check (u : Trim c P C W C t f) :
    f.colors (left p k) ∩ f.colors 0 = C := by
  ext o
  have e : paint c P C W o ∈ arc k (left p k) ∩ arc k 0 ↔ o ∈ C := by
    rw [check_inside h,← mem_bins,q.first h u.parts]
  rw [mem_inter]
  exact ⟨fun ho => e.mp (mem_inter.mpr ⟨u.below ho.1,u.below ho.2⟩),
    fun ho => ⟨u.keep ho (mem_inter.mp (e.mpr ho)).1,u.keep ho (mem_inter.mp (e.mpr ho)).2⟩⟩

omit hf hg in
theorem signal_eq (u : Trim c P C W C t f) (v : Trim c P C' C C t g) :
    signal f g = C := by
  apply Subset.antisymm ((u.across h q v).trans inter_subset_left)
  intro o ho
  have hl : o ∈ bins (paint c P C W) {0} := by rwa [q.first h u.parts]
  have hr : o ∈ bins (paint c P C' C) {2} := by
    rw [q.third h v.parts]; exact mem_union_left _ ho
  rw [mem_bins,← left_inside h] at hl
  rw [mem_bins,← right_inside h] at hr
  exact mem_inter.mpr ⟨u.keep ho (mem_inter.mp hl).1,v.keep ho (mem_inter.mp hr).1⟩

end Trim
end FracDenom.Rings
