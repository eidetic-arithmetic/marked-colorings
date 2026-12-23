/-
An elementary obstruction for the first fold. A class of
pairwise intersecting pairs is a star or has at most three
members. Removing a center for each star gives a counting
proof for the nine-point instance.
-/
import FracDenom.AtomLaw

open SimpleGraph Finset
namespace FracDenom.Five

variable {X : Type} [DecidableEq X] {A B : Finset X} {x y : X}

theorem pair_at (ha : A.card = 2) (hx : x ∈ A) : ∃ z, z ≠ x ∧ A = {x,z} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp ha
  rcases mem_insert.mp hx with rfl|h
  · exact ⟨v,huv.symm,rfl⟩
  obtain rfl := mem_singleton.mp h
  exact ⟨u,huv,pair_comm ..⟩

theorem hits (h : ¬Disjoint A {x,y}) : x ∈ A ∨ y ∈ A := by
  obtain ⟨z,hz,he⟩ := not_disjoint_iff.mp h
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl
  · exact Or.inl hz
  exact Or.inr hz

theorem triangle (hxy : x ≠ y) {z : X} (hz : z ≠ x) (hw : z ≠ y)
    (ha : A.card = 2) (h₁ : ¬Disjoint A {x,y})
    (h₂ : ¬Disjoint A {y,z}) (h₃ : ¬Disjoint A {x,z}) :
    A ∈ ({ {x,y}, {y,z}, {x,z} } : Finset (Finset X)) := by
  have he {a b : X} (h : a ≠ b) (hu : a ∈ A) (hv : b ∈ A) : A = {a,b} :=
    (eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
      (by simp [ha,h])).symm
  simp only [mem_insert,mem_singleton]
  rcases hits h₁ with hx|hy
  · rcases hits h₂ with hy|hz'
    · exact Or.inl (he hxy hx hy)
    exact Or.inr (Or.inr (he hz.symm hx hz'))
  rcases hits h₃ with hx|hz'
  · exact Or.inl (he hxy hx hy)
  exact Or.inr (Or.inl (he hw.symm hy hz'))

theorem three [Nonempty X] (F : Finset (Finset X))
    (h : ∀ A ∈ F, A.card = 2)
    (hi : ∀ A ∈ F, ∀ B ∈ F, ¬Disjoint A B)
    (hn : ¬∃ x, ∀ A ∈ F, x ∈ A) : F.card ≤ 3 := by
  push Not at hn
  obtain ⟨u⟩ := ‹Nonempty X›
  obtain ⟨A,ha,_⟩ := hn u
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (h A ha)
  obtain ⟨B,hb,hx⟩ := hn x
  obtain ⟨z,hw,rfl⟩ := pair_at (h B hb) ((hits (hi _ hb _ ha)).resolve_left hx)
  have hz : z ≠ x := fun e => hx (by simp [e])
  obtain ⟨C,hc,hy⟩ := hn y
  have he := (hits (hi _ hc _ ha)).resolve_right hy
  have hf := (hits (hi _ hc _ hb)).resolve_left hy
  have hg : C = {x,z} := (eq_of_subset_of_card_le (insert_subset he (singleton_subset_iff.mpr hf))
    (by simp [h C hc,hz.symm])).symm
  subst C
  have hu : F ⊆ ({ {x,y}, {y,z}, {x,z} } : Finset (Finset X)) :=
    fun D hd => triangle hxy hz hw (h D hd) (hi _ hd _ ha) (hi _ hd _ hb) (hi _ hd _ hc)
  apply (card_le_card hu).trans
  have := card_insert_le {x,y} ({ {y,z}, {x,z} } : Finset (Finset X))
  have := card_insert_le {y,z} ({ {x,z} } : Finset (Finset X))
  rw [card_singleton] at this
  omega

end FracDenom.Five
