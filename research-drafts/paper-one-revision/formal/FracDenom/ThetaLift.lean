/-
Lift a coloring with n symbols and fold s to one with 3n symbols
and fold n+s. The complete fourfold intersection recovers three
copies of the given set at every vertex.
-/
import FracDenom.ThetaLabels
import FracDenom.ThetaWindow

open Finset SimpleGraph
namespace FracDenom.Theta

variable {Ω V : Type} [DecidableEq Ω] {G : SimpleGraph V} {t : Slots V} {s n : ℕ}

def triple (A : Finset Ω) := A ×ˢ (univ : Finset Label)

def atPort (A B : Finset Ω) (l : Label) := triple A ∪ (B ×ˢ {l})

omit [DecidableEq Ω] in
theorem card_triple (A : Finset Ω) : (triple A).card = 3*A.card := by
  simp [triple,Label,mul_comm]

theorem edge_lists {A B D E : Finset Ω} {l j : Label} (h : Disjoint A B)
    (hd : Disjoint D B) (he : Disjoint E A) (hl : l ≠ j) :
    Disjoint (atPort A D l) (atPort B E j) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨a,z⟩ h₁ h₂
  simp [atPort,triple] at h₁ h₂
  rcases h₁ with ha | ⟨ha,rfl⟩ <;> rcases h₂ with hb | ⟨hb,hz⟩
  · exact disjoint_left.mp h ha hb
  · exact disjoint_left.mp he hb ha
  · exact disjoint_left.mp hd ha hb
  · exact hl hz.symm

theorem frame (A : Finset Ω) (L : Port → Label) (D : Port → Finset Ω)
    (ha : A.card = s) (hn : 3*s ≤ n)
    (hl : ∀ p q, side p ≠ side q → L p ≠ L q)
    (hd : ∀ p, Disjoint (D p) A) (he : ∀ p, (D p).card = n-2*s) :
    let X := fun p => atPort A (D p) (L p)
    Window X (n+s) (n-2*s) ∧ (X 0 ∩ X 1) ∩ (X 3 ∩ X 2) = triple A := by
  intro X
  have hA := card_triple A
  have hsize (p) : (X p).card = n+s := by
    have h : Disjoint (triple A) (D p ×ˢ {L p}) := by
      refine disjoint_left.mpr fun x hu hv => disjoint_left.mp (hd p)
        (mem_product.mp hv).1 (mem_product.mp hu).1
    unfold X atPort
    rw [card_union_of_disjoint h,card_product,card_singleton,mul_one,he]
    omega
  have hpair (p q) : (X p ∪ X q).card ≤ n+s+(n-2*s) := by
    have h : triple A ⊆ X p ∩ X q := subset_inter subset_union_left subset_union_left
    have := card_le_card h
    have hh := card_union_add_card_inter (X p) (X q)
    rw [hsize,hsize] at hh
    omega
  have key (p q) (hpq : side p ≠ side q) : X p ∩ X q = triple A := by
    apply Subset.antisymm _ (subset_inter subset_union_left subset_union_left)
    intro x hx
    obtain ⟨hu,hv⟩ := mem_inter.mp hx
    by_contra h
    have h₁ := mem_singleton.mp (mem_product.mp ((mem_union.mp hu).resolve_left h)).2
    have h₂ := mem_singleton.mp (mem_product.mp ((mem_union.mp hv).resolve_left h)).2
    exact hl p q hpq (h₁.symm.trans h₂)
  refine ⟨⟨hsize,hpair _ _,hpair _ _,hpair _ _,hpair _ _,?_⟩,?_⟩
  · have h : (X 0 ∪ X 3) ∩ (X 1 ∪ X 2) ⊆ triple A := by
      intro x hx
      obtain ⟨hu,hv⟩ := mem_inter.mp hx
      rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hv with b|b
      · exact key 0 1 (by decide) ▸ mem_inter.mpr ⟨a,b⟩
      · exact key 0 2 (by decide) ▸ mem_inter.mpr ⟨a,b⟩
      · exact key 3 1 (by decide) ▸ mem_inter.mpr ⟨a,b⟩
      · exact key 3 2 (by decide) ▸ mem_inter.mpr ⟨a,b⟩
    exact (card_le_card h).trans (by omega)
  · rw [key 0 1 (by decide),key 3 2 (by decide),inter_self]

variable [Fintype Ω]

theorem extras (f : Fold G Ω s) (hn : Fintype.card Ω = n) (hs : 3*s ≤ n)
    (ht : Assigned G t) (v : V) (p : Port) :
    ∃ D : Finset Ω, Disjoint D (f.colors v) ∧ D.card = n-2*s ∧
      ∀ u, G.Adj v u → t v u = p → Disjoint D (f.colors u) := by
  classical
  by_cases h : ∃ u, G.Adj v u ∧ t v u = p
  · obtain ⟨u,e,rfl⟩ := h
    let D := univ \ (f.colors v ∪ f.colors u)
    have hd : Disjoint D (f.colors v ∪ f.colors u) :=
      disjoint_left.mpr fun _ ha => (mem_sdiff.mp ha).2
    obtain ⟨ha,hb⟩ := disjoint_union_right.mp hd
    refine ⟨D,ha,?_,fun w ew he => by rw [ht v w u ew e he]; exact hb⟩
    have h' := card_sdiff_add_card_eq_card (subset_univ (f.colors v ∪ f.colors u))
    rw [card_univ,hn,card_union_of_disjoint (f.separate e),f.size,f.size] at h'
    unfold D
    omega
  · have h' := card_sdiff_add_card_eq_card (subset_univ (f.colors v))
    rw [card_univ,hn,f.size] at h'
    obtain ⟨D,hd,he⟩ := exists_subset_card_eq (show n-2*s ≤ (univ \ f.colors v).card by omega)
    exact ⟨D,disjoint_left.mpr fun _ ha => (mem_sdiff.mp (hd ha)).2,he,
      fun w ew hw => (h ⟨w,ew,hw⟩).elim⟩

variable [Fintype V]

theorem lift (f : Fold G Ω s) (hn : Fintype.card Ω = n) (hs : 3*s ≤ n)
    (ht : Assigned G t) : ∃ F : Fold (net G t) (Ω × Label) (n+s),
      ∀ v, read F v = triple (f.colors v) := by
  classical
  obtain ⟨L,hl⟩ := labels ht
  choose D hd he hm using extras f hn hs ht
  have h (v) := frame _ (L v) (D v) (f.size v) hs (hl.sides v) (hd v) (he v)
  have hn' : Fintype.card (Ω × Label) = 2*(n+s)+(n-2*s) := by
    rw [Fintype.card_prod,Fintype.card_fin,hn]
    omega
  choose C hc using fun v => (h v).1.fill hn'
  have sep {x y : Site V} (e : (net G t).Adj x y) :
      Disjoint ((C x.1).colors x.2) ((C y.1).colors y.2) := by
    rcases e with ⟨a,b⟩|⟨e,a,b⟩
    · rw [a]
      exact (C _).separate b
    · rw [a,b,hc,hc]
      exact edge_lists (f.separate e) (hm _ _ _ e rfl) (hm _ _ _ e.symm rfl)
        (hl.across _ _ e)
  refine ⟨⟨fun x => (C x.1).colors x.2,fun x => (C x.1).size _,fun _ _ => sep⟩,?_⟩
  intro v
  change ((C v).colors (pin 0) ∩ (C v).colors (pin 1)) ∩
    ((C v).colors (pin 3) ∩ (C v).colors (pin 2)) = _
  rw [hc,hc,hc,hc]
  exact (h v).2

end FracDenom.Theta
