/-
Soundness at a vertex of the three-circle construction. The active
palette is read from the exterior intervals alone. When p = 2k+1 the
extra edge is used to identify the exterior halves by cardinality.
-/
import FracDenom.CirclePositions

open Finset SimpleGraph
set_option linter.unusedSectionVars false
namespace FracDenom.Rings
variable {p k s t : ℕ} [NeZero p] {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def Agree (f g : Fold (circle p k) Ω s) : Prop :=
  ∀ i : ℕ, outer p k i → f.colors i = g.colors i

def pool (c : Ω → ZMod p) := bins c (active p)

def signal (f g : Fold (circle p k) Ω s) := f.colors (left p k) ∩ g.colors 2

variable (h : Ratio p k) {f g b : Fold (circle p k) Ω (k*t)}
    {c d e : Ω → ZMod p}

lemma intersection (c : Ω → ZMod p) (U W : Finset (ZMod p)) :
    bins c U ∩ bins c W = bins c (U ∩ W) := by ext; simp

include h

lemma pool_size (hf : Decodes f c) : (pool c).card = 3*t := by
  rw [pool,hf.card,active_card h]

lemma pool_same (hf : Decodes f c) (hg : Decodes g d) (he : Agree f g) :
    pool c = pool d := by
  have ho (o : Ω) (i : ℕ) (hi : outer p k i) : c o ∈ arc k i ↔ d o ∈ arc k i := by
    rw [← mem_bins,← mem_bins,← hf.read,← hg.read,he i hi]
  ext o
  rw [pool,pool,mem_bins,mem_bins,← not_iff_not,outer_iff h,outer_iff h]
  exact exists_congr fun i => and_congr_right (ho o i)

lemma narrow (hp : p = 2*k+1) (hn : Fintype.card Ω = p*t) (hf : Decodes f c)
    (hg : Decodes g d) (he : Agree f g)
    (hd : Disjoint (g.colors (left p k)) (f.colors 2)) :
    f.colors (left p k) \ pool c ⊆ g.colors (left p k) := by
  let U := univ \ (pool c ∪ f.colors 2)
  have h1 : (pool c ∩ f.colors 2).card = t := by
    rw [inter_comm,pool,hf.read,intersection,right_inside h,hf.size]
  have h2 : (g.colors (left p k) ∩ pool c).card = t := by
    rw [pool_same h hf hg he,pool,hg.read,intersection,left_inside h,hg.size]
  have h3 : U.card = k*t-t := by
    have he' := card_union_add_card_inter (pool c) (f.colors 2)
    rw [h1,pool_size h hf,f.size] at he'
    rw [hp,add_mul,mul_assoc,one_mul] at hn
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hn]
    omega
  have h4 : g.colors (left p k) \ pool c = U := by
    apply eq_of_subset_of_card_le
    · intro o ho
      obtain ⟨ha,hb⟩ := mem_sdiff.mp ho
      exact mem_sdiff.mpr ⟨mem_univ _,fun hw => (mem_union.mp hw).elim hb
        (Finset.disjoint_left.mp hd ha)⟩
    · rw [h3,card_sdiff,g.size,inter_comm,h2]
  intro o ho
  apply (sdiff_subset : g.colors (left p k) \ pool c ⊆ g.colors (left p k))
  rw [h4]
  obtain ⟨ha,hb⟩ := mem_sdiff.mp ho
  exact mem_sdiff.mpr ⟨mem_univ _,fun hw => (mem_union.mp hw).elim hb
    (Finset.disjoint_left.mp (f.separate (apart h)) ha)⟩

lemma wide (hp : 2*k+2 ≤ p) (hf : Decodes f c) (hg : Decodes g d) (he : Agree f g) :
    f.colors (left p k) \ pool c ⊆ g.colors (left p k) := by
  intro o ho
  rw [mem_sdiff,pool,hf.read,mem_bins,mem_bins,left_mem h,active_mem h] at ho
  rw [hg.read,mem_bins,left_mem h]
  by_contra! hw
  have hd : 3 ≤ (d o).val := by
    have hl : o ∉ pool c := by simpa [pool,active_mem h] using ho.2
    rw [pool_same h hf hg he,pool,mem_bins,active_mem h] at hl
    omega
  have hl : 3+k ≤ p-k+1 := by omega
  have ht : p-k+1 ≤ p := by have := h.den; omega
  obtain ⟨i,hi,hz⟩ := (covered (z := d o) ht hl h.den).mp ⟨hd,by omega⟩
  have hi' : outer p k i := ⟨hi.1,hi.2.trans ht⟩
  rw [← mem_bins,← hg.read,← he i hi',hf.read,mem_bins] at hz
  have hh := (covered ht hl h.den).mpr ⟨i,hi,hz⟩
  omega

theorem signal_inside (hn : Fintype.card Ω = p*t) (hf : Decodes f c)
    (hg : Decodes g d) (he : Agree f g)
    (hd : Disjoint (g.colors (left p k)) (f.colors 2)) :
    signal f g ⊆ pool c := by
  have hs : f.colors (left p k) \ pool c ⊆ g.colors (left p k) := by
    rcases (show 2*k+1 ≤ p from h.room).eq_or_lt with e|e
    · exact narrow h e.symm hn hf hg he hd
    · exact wide h e hf hg he
  intro o ho
  obtain ⟨hx,hy⟩ := mem_inter.mp ho
  by_contra hv
  exact Finset.disjoint_left.mp (g.separate (apart h)) (hs (mem_sdiff.mpr ⟨hx,hv⟩)) hy

theorem signal_size (hb : Decodes b e)
    (hx : f.colors (left p k) = b.colors (left p k)) (hy : g.colors 2 = b.colors 0) :
    (signal f g).card = t := by
  rw [signal,hx,hy,hb.read,hb.read,intersection,check_inside h,hb.size]

end FracDenom.Rings
