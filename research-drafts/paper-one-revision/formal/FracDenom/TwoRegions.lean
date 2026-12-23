/-
Choose the symbols of a third row directly on the old palette.
The triple intersection is the only free count.
-/
import FracDenom.TwoDistance

open Finset
namespace FracDenom.Two

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {a b c n d x y r h e f : ℕ}

theorem triple (he : e ≤ a) (hf : f ≤ b) (he' : e ≤ c) (hf' : f ≤ c)
    (hh : h ≤ a) (hh' : h ≤ b) (hs : a+b ≤ n+h) (ht : a+c ≤ n+e) (hu : b+c ≤ n+f)
    (h₁ : h+e ≤ a+f) (h₂ : h+f ≤ b+e) (h₃ : e+f ≤ c+h) (h₄ : a+b+c ≤ n+h+e+f) :
    ∃ z, z ≤ h ∧ z ≤ e ∧ z ≤ f ∧ h+e ≤ a+z ∧ h+f ≤ b+z ∧ e+f ≤ c+z ∧
      a+b+c+z ≤ n+h+e+f := by
  refine ⟨max (max (h+e-a) (h+f-b)) (e+f-c),?_⟩
  omega

theorem pick (A B : Finset Ω) {u v w t : ℕ} (h₁ : u ≤ (A ∩ B).card)
    (h₂ : v ≤ (A \ B).card) (h₃ : w ≤ (B \ A).card) (h₄ : t ≤ (univ \ (A ∪ B)).card) :
    ∃ C : Finset Ω, C.card = u+v+w+t ∧ (A ∩ C).card = u+v ∧ (B ∩ C).card = u+w := by
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq h₁
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq h₂
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq h₃
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq h₄
  let C := P ∪ Q ∪ R ∪ S
  have hPQ : Disjoint P Q := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp (hQ k)).2 (mem_inter.mp (hP h)).2
  have hPR : Disjoint P R := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp (hR k)).2 (mem_inter.mp (hP h)).1
  have hQR : Disjoint Q R := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp (hR k)).2 (mem_sdiff.mp (hQ h)).1
  have h₅ : P ∪ Q ∪ R ⊆ A ∪ B := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact fun o h => mem_union_left _ (mem_inter.mp (hP h)).1
    · exact fun o h => mem_union_left _ (mem_sdiff.mp (hQ h)).1
    · exact fun o h => mem_union_right _ (mem_sdiff.mp (hR h)).1
  have h₆ : Disjoint (P ∪ Q ∪ R) S :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (hS k)).2 (h₅ h)
  have ha : A ∩ C = P ∪ Q := by
    ext o
    have ht := @hS o
    have hu := @hP o
    have hv := @hQ o
    have hw := @hR o
    simp only [C,mem_inter,mem_sdiff,mem_union] at ht hu hv hw ⊢
    tauto
  have hb : B ∩ C = P ∪ R := by
    ext o
    have ht := @hS o
    have hu := @hP o
    have hv := @hQ o
    have hw := @hR o
    simp only [C,mem_inter,mem_sdiff,mem_union] at ht hu hv hw ⊢
    tauto
  refine ⟨C,?_,?_,?_⟩
  · unfold C
    rw [card_union_of_disjoint h₆,
      card_union_of_disjoint (disjoint_union_left.mpr ⟨hPR,hQR⟩),
      card_union_of_disjoint hPQ,hp,hq,hr,hs]
  · rw [ha,card_union_of_disjoint hPQ,hp,hq]
  · rw [hb,card_union_of_disjoint hPR,hp,hr]

theorem regions (A B : Finset Ω) (ha : A.card = a) (hb : B.card = b)
    (hh : (A ∩ B).card = h) (hn : Fintype.card Ω = n)
    (hx : Feasible n a c x) (hy : Feasible n b c y)
    (h₁ : x ≤ y + dist A B) (h₂ : y ≤ x + dist A B) (h₃ : dist A B ≤ x+y)
    (h₄ : x+y+dist A B ≤ 2*n) :
    ∃ C : Finset Ω, C.card = c ∧ dist A C = x ∧ dist B C = y := by
  obtain ⟨e,he,he',ht,hx'⟩ := hx.overlap
  obtain ⟨f,hf,hf',hu,hy'⟩ := hy.overlap
  have hd := distance A B
  have hI := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  have hJ := card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
  have hab := card_union_add_card_inter A B
  have hn' := card_le_univ (A ∪ B)
  obtain ⟨z,hz,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := triple (h := h) he hf he' hf'
    (by omega) (by omega) (by omega) ht hu (by omega) (by omega) (by omega) (by omega)
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B] at hB
  have hD := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_univ] at hD
  obtain ⟨C,hc,hAC,hBC⟩ := pick (u := z) (v := e-z) (w := f-z) (t := c+z-(e+f)) A B
    (by omega) (by omega) (by omega) (by omega)
  have := distance A C
  have := distance B C
  exact ⟨C,by omega⟩

end FracDenom.Two
