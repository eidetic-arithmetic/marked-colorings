/-
Four crossing edges and the two possible diagonals.
-/
import FracDenom.EdgeGridMeet

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}

noncomputable def between (e f : Finset V) :=
  (e ×ˢ f).image (fun p => ({p.1,p.2} : Finset V))

theorem sub_between (h : ∀ e ∈ A, e.card = 2)
    (p : ∀ ⦃g⦄, g ∈ A → Meet g e) (q : ∀ ⦃g⦄, g ∈ A → Meet g f)
    (d : Disjoint e f) : A ⊆ between e f := by
  intro g hg
  obtain ⟨x,hx,kx⟩ := p hg
  obtain ⟨y,hy,ky⟩ := q hg
  have n : x ≠ y := fun n => disjoint_left.mp d kx (n.symm ▸ ky)
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨kx,ky⟩,(eq_edge (h _ hg) hx hy n).symm⟩

theorem between_le (p : e.card = 2) (q : f.card = 2) :
    (between e f).card ≤ 4 := by
  refine card_image_le.trans ?_
  rw [card_product,p,q]

theorem meet_between (p : e.card = 2) (q : f.card = 2) (k : g.card = 2)
    (h : ∀ ⦃w⦄, w ∈ between e f → Meet g w) : g = e ∨ g = f := by
  by_cases d : e ⊆ g
  · exact .inl (eq_of_subset_of_card_le d (by omega)).symm
  obtain ⟨x,hx,n⟩ := not_subset.mp d
  suffices f ⊆ g from .inr (eq_of_subset_of_card_le this (by omega)).symm
  intro y hy
  exact (meet_pair.mp (h (show {x,y} ∈ between e f from
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩))).resolve_left n

theorem Split.bound (k : Split B) (h : ∀ e ∈ A, e.card = 2) (j : ∀ e ∈ B, e.card = 2)
    (p : Cross A B) : A.card ≤ 4 ∧ (A.card = 4 →
       ∀ C : Finset (Finset V), (∀ e ∈ C, e.card = 2) → Cross C A → C.card ≤ 2) := by
  obtain ⟨e,he,f,hf,d⟩ := k
  have hs := sub_between h (fun _ g => p g he) (fun _ g => p g hf) d
  have hb := between_le (j e he) (j f hf)
  refine ⟨(card_le_card hs).trans hb,fun z C hh pp => ?_⟩
  have ha := eq_of_subset_of_card_le hs (hb.trans z.ge)
  rw [ha] at pp
  have : C ⊆ {e,f} := by
    intro g hg
    simp only [mem_insert,mem_singleton]
    exact meet_between (j e he) (j f hf) (hh g hg) fun _ h' => pp hg h'
  exact (card_le_card this).trans ((card_insert_le ..).trans (by simp))

theorem Split.unique (k : Split B) (h : ∀ e ∈ A, e.card = 2) (j : ∀ e ∈ B, e.card = 2)
    (p : Cross A B) (hg : g ∈ A) : (A.filter (Disjoint g ·)).card ≤ 1 := by
  obtain ⟨e,he,f,hf,d⟩ := k
  have hs (x) (hx : x ∈ A) : x ⊆ e ∪ f := by
    have := sub_between h (fun _ w => p w he) (fun _ w => p w hf) d hx
    obtain ⟨⟨u,v⟩,m,rfl⟩ := mem_image.mp this
    obtain ⟨l,r⟩ := mem_product.mp m
    simp [insert_subset_iff,l,r]
  have nc : ((e ∪ f) \ g).card = 2 := by
    rw [card_sdiff_of_subset (hs g hg),card_union_of_disjoint d,j e he,j f hf,h g hg]
  have eq (x) (hx : x ∈ A.filter (Disjoint g ·)) : x = (e ∪ f) \ g := by
    obtain ⟨w,z⟩ := mem_filter.mp hx
    exact eq_of_subset_of_card_le (fun a ha =>
      mem_sdiff.mpr ⟨hs x w ha,fun ag => disjoint_left.mp z ag ha⟩) (by rw [nc,h x w])
  exact card_le_one.mpr fun x hx y hy => (eq x hx).trans (eq y hy).symm

end FracDenom.EdgeGrid
