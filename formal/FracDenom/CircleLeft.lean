/-
Even with spare symbols the first readings can all use the same
exterior. Protect it while trimming the balanced lift.
-/
import FracDenom.CircleInterpolate

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V Ω : Type} {p k s n t d : ℕ} [NeZero p] {m : ZMod p → ℕ}
    [Fintype Ω] [DecidableEq Ω] {c : Ω → ZMod p} {P C U E : Finset Ω}
    {F : SimpleGraph V} (h : Ratio p k) (q : Stock m c P t d)

structure LeftPart (c : Ω → ZMod p) (P E : Finset Ω) (k s t : ℕ) : Prop where
  card : E.card = s-t
  inside : E ⊆ bins c (arc k (left p k))
  outside : Disjoint E P

include h q in
theorem left_part (r : Balanced p k s t n d m) : ∃ E, LeftPart c P E k s t := by
  let U := bins c (arc k (left p k))
  have he : (U ∩ pool c).card = t := by
    rw [pool,intersection,left_inside h,q.size,r.first]
  have hs : s ≤ U.card := by
    rw [bin_sum,sum_congr rfl (fun i _ => q.size i)]
    exact r.enough _
  have hx : s-t ≤ (U \ pool c).card := by
    have := card_sdiff_add_card_inter U (pool c)
    omega
  obtain ⟨E,hE,hc⟩ := exists_subset_card_eq hx
  exact ⟨E,hc,hE.trans sdiff_subset,(sdiff_disjoint.mono_left hE).mono_right q.inside⟩

include h q in
theorem prepare_left (r : Balanced p k s t n d m) (hs : t ≤ s)
    (he : LeftPart c P E k s t) (hp : C ⊆ P) (hC : C.card = t) (hU : U.card = t) :
    ∃ f g b : Fold (circle p k) Ω s, Block c P C U t f g b ∧
      f.colors (left p k) = E ∪ C := by
  obtain ⟨D,hd,hD,hdc,hdu⟩ := avoid q.card hC hU
  obtain ⟨W,hw,hW,hwc,hwd⟩ := avoid q.card hC hD
  have h1 : Parts P C W t := ⟨hp,hw,hC,hW,hwc.symm⟩
  have h2 : Parts P D C t := ⟨hd,hp,hD,hC,hdc⟩
  have hE : (E ∪ C).card = s := by
    rw [card_union_of_disjoint (he.outside.mono_right hp),he.card,hC,Nat.sub_add_cancel hs]
  obtain ⟨f,hf⟩ := trim h q r h1 hE.le
  have ha : Trim c P C W C t f :=
    ⟨h1,hf.below,fun ho => hf.keep (mem_union_right _ ho)⟩
  obtain ⟨g,hg⟩ := trim h q r h2 (hC.trans_le hs)
  have hi : f.colors (left p k) ∩ f.colors 0 = f.colors (left p k) ∩ g.colors 2 :=
    (Trim.check h q ha).trans (Trim.signal_eq h q ha hg).symm
  obtain ⟨e,hl,hr⟩ := PairSets.transport (rfl : Fintype.card Ω = Fintype.card Ω)
    (f.size _) (f.size _) (f.size _) (g.size _) (congrArg Finset.card hi)
  refine ⟨f,g,f.relabel e,⟨⟨D,W,ha,hg,hwd.symm,hdu⟩,hl.symm,hr.symm⟩,?_⟩
  symm
  refine eq_of_subset_of_card_le ?_ ((f.size _).trans hE.symm).le
  intro o ho
  apply hf.keep ho
  rcases mem_union.mp ho with ho|ho
  · rw [Stock.outside (fun hx => disjoint_left.mp he.outside ho hx)]
    exact mem_bins.mp (he.inside ho)
  · have hx : o ∈ bins (paint c P C W) {0} := by rwa [q.first h h1]
    rw [mem_bins,← left_inside h] at hx
    exact (mem_inter.mp hx).1

include h in
theorem lift_left (r : Balanced p k s t n d m) (hs : t ≤ s)
    (f : Fold F Ω t) (hn : Fintype.card Ω = 3*t+d) :
    ∃ g : Fold (graph p k F) (Fin n) s, ∀ v w,
      g.joint (X p k v) (X p k w) = s-t + f.joint v w := by
  obtain ⟨c,P,q⟩ := stock h r
  obtain ⟨E,he⟩ := left_part h q r
  let a : Ω ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_coe,q.card,hn])
  let e : Ω ↪ Fin n := a.toEmbedding.trans (Function.Embedding.subtype _)
  let C (v) := (f.colors v).map e
  have hp (v) : C v ⊆ P := by
    intro o ho
    obtain ⟨x,-,rfl⟩ := mem_map.mp ho
    exact (a x).property
  have hc (v) : (C v).card = t := (card_map ..).trans (f.size v)
  have hd : ∀ ⦃v w⦄, F.Adj v w → Disjoint (C v) (C w) :=
    fun _ _ b => (disjoint_map _).mpr (f.separate b)
  choose A B J hj hA using fun v => prepare_left h q r hs he (hp v) (hc v) (hc (parent F v))
  have hx : ∀ ⦃x y⦄, (graph p k F).Adj x y → Disjoint (table A B J x) (table A B J y) := by
    intro x y hxy
    rcases (SimpleGraph.fromRel_adj ..).mp hxy with ⟨-,b|b⟩
    · exact table_link h q A B J hj hd b
    · exact (table_link h q A B J hj hd b).symm
  refine ⟨⟨table A B J,fun x => Fold.size _ _,hx⟩,fun v w => ?_⟩
  have hx : (E ∪ C v) ∩ (E ∪ C w) = E ∪ (C v ∩ C w) := by ext; simp; tauto
  change ((A v).colors (left p k) ∩ (A w).colors (left p k)).card = _
  rw [hA,hA,hx,card_union_of_disjoint
    (he.outside.mono_right (inter_subset_left.trans (hp v))),he.card]
  simp only [C,← map_inter,card_map,Fold.joint]

end FracDenom.Rings
