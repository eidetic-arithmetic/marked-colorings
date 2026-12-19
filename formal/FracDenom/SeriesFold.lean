/-
Series composition aligns one set by a permutation. In particular,
capacities for exchanging symbols add even on a small palette.
-/
import FracDenom.Series
import FracDenom.SwitchMetric
import FracDenom.FoldPrice
import FracDenom.AppendTriangle

open Finset SimpleGraph
namespace FracDenom
open Switch

variable {V W Ω : Type} {s n d e z : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    {x a : V} {y b : W}

def Moves (G : SimpleGraph V) (x a : V) (s n d : ℕ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω], Fintype.card Ω = n →
    ∀ A B : Finset Ω, A.card = s → B.card = s → Close A B d → PairSets G x a s A B

theorem Moves.of_distances
    (h : ∀ r, r ≤ d → ∃ z, z+r = s ∧ pairCount G x a s n z) :
    Moves G x a s n d := by
  intro Ω i j hn A B ha hb hu
  obtain ⟨z,hz,fo⟩ := h _ hu
  apply (PairSets.iff ha hb).mpr
  have := card_sdiff_add_card_inter A B
  rwa [hn,show (A ∩ B).card = z by omega]

theorem HasFold.prescribe [Fintype Ω] [DecidableEq Ω] (h : HasFold G s n)
    (hn : Fintype.card Ω = n) (x : V) {A : Finset Ω} (ha : A.card = s) :
    ∃ f : Fold G Ω s, f.colors x = A := by
  classical
  obtain ⟨U,i,hU,⟨f⟩⟩ := h
  obtain ⟨u,hu,-⟩ := PairSets.transport (hU.trans hn.symm) (f.size x) (f.size x) ha ha
    (by rw [inter_self,inter_self,f.size,ha])
  exact ⟨f.relabel u,hu⟩

variable [DecidableEq W]

theorem Moves.series (hg : Moves G x a s n d) (hh : Moves H b y s n e) :
    Moves (Series.graph G H a b) (Series.left V b x) (Series.right a b y) s n (d+e) := by
  intro Ω i j hn A C ha hc h
  obtain ⟨B,hb,h1,h2,-⟩ := middle ha hc h
  obtain ⟨f,hf,hf'⟩ := hg Ω hn A B ha hb h1
  obtain ⟨g,hg,hg'⟩ := hh Ω hn B C hb hc h2
  obtain ⟨u,hu,hu'⟩ := Series.combine f g (hf'.trans hg.symm)
  exact ⟨u,(hu _).trans hf,(hu' _).trans hg'⟩

theorem Series.fold_iff (a : V) (b : W) :
    HasFold (Series.graph G H a b) s n ↔ HasFold G s n ∧ HasFold H s n := by
  refine ⟨fun h => ⟨hasFold_pull (one ..) h,hasFold_pull (two ..) h⟩,?_⟩
  classical
  rintro ⟨⟨Ω,i,hn,⟨f⟩⟩,hh⟩
  obtain ⟨g,hg⟩ := hh.prescribe hn b (f.size a)
  obtain ⟨u,-⟩ := combine f g hg.symm
  exact ⟨Ω,i,hn,⟨u⟩⟩

theorem Series.price [Fintype V] [Fintype W] (a : V) (b : W) (s : ℕ) :
    foldPrice (Series.graph G H a b) s = max (foldPrice G s) (foldPrice H s) := by
  apply le_antisymm
  · rw [foldPrice.le,fold_iff,← foldPrice.le,← foldPrice.le]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  · have h := (fold_iff a b).mp (foldPrice.has (Series.graph G H a b) s)
    exact max_le h.1.bound h.2.bound

omit [DecidableEq W] in
theorem target_of_size [Fintype Ω] [DecidableEq Ω] (A : Finset Ω)
    (ha : A.card = s) (hn : 2*s ≤ Fintype.card Ω) (hz : z ≤ s) :
    ∃ B : Finset Ω, B.card = s ∧ (A ∩ B).card = z := by
  obtain ⟨C,hC,he⟩ := exists_subset_card_eq (hz.trans_eq ha.symm)
  have hl : s-z ≤ (univ \ A).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ha]; omega
  obtain ⟨E,hE,hE'⟩ := exists_subset_card_eq hl
  have hd : Disjoint A E := (sdiff_disjoint.mono_left hE).symm
  refine ⟨C ∪ E,?_,?_⟩
  · rw [card_union_of_disjoint (hd.mono_left hC),he,hE']; omega
  · rw [inter_union_distrib_left,inter_eq_right.mpr hC,disjoint_iff_inter_eq_empty.mp hd,
      union_empty,he]

theorem Moves.extend (h : Moves H b y s n d) (hd : s ≤ d) (f : HasFold G s n)
    (hn : 2*s ≤ n) (hz : z ≤ s) (x a : V) :
    pairCount (Series.graph G H a b) (Series.left V b x) (Series.right a b y) s n z := by
  classical
  obtain ⟨Ω,i,hΩ,⟨f⟩⟩ := f
  obtain ⟨B,hb,he⟩ := target_of_size _ (f.size x) (hn.trans_eq hΩ.symm) hz
  obtain ⟨g,h1,h2⟩ := h Ω hΩ _ B (f.size a) hb
    ((card_le_card sdiff_subset).trans ((f.size a).trans_le hd))
  obtain ⟨u,hu,hv⟩ := Series.combine f g h1.symm
  refine ⟨Ω,i,Classical.decEq _,u,hΩ,fun _ => ?_⟩
  change (u.colors _ ∩ u.colors (Series.right a b y)).card = z
  rw [hu,hv,h2,he]

end FracDenom
