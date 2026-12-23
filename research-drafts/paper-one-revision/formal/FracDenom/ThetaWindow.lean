/-
A four-list interface, necessary and sufficient at every fold.
The last constraint bounds the symbols used on both sides.
-/
import FracDenom.ThetaFill

open Finset SimpleGraph
namespace FracDenom.Theta

variable {Ω : Type} [DecidableEq Ω] {k d : ℕ}

structure Window (X : Port → Finset Ω) (k d : ℕ) : Prop where
  size : ∀ i, (X i).card = k
  top : (X 0 ∪ X 1).card ≤ k+d
  bottom : (X 3 ∪ X 2).card ≤ k+d
  left : (X 0 ∪ X 3).card ≤ k+d
  right : (X 1 ∪ X 2).card ≤ k+d
  cross : ((X 0 ∪ X 3) ∩ (X 1 ∪ X 2)).card ≤ 3*d

variable [Fintype Ω] {X : Port → Finset Ω}

theorem Window.fill (h : Window X k d) (hn : Fintype.card Ω = 2*k+d) :
    ∃ f : Fold block Ω k, ∀ p, f.colors (pin p) = X p := by
  have hleft := h.left
  have hright := h.right
  have hcross := h.cross
  let A := X 0 ∪ X 3
  let B := X 1 ∪ X 2
  change A.card ≤ k+d at hleft
  change B.card ≤ k+d at hright
  change (A ∩ B).card ≤ 3*d at hcross
  have ambient (S : Finset Ω) : (univ \ S).card + S.card = 2*k+d :=
    (card_sdiff_add_card_eq_card (subset_univ S)).trans (card_univ.trans hn)
  have he : (univ \ A) ∪ (univ \ B) = univ \ (A ∩ B) := by
    ext; simp; tauto
  obtain ⟨P,hP,Q,hQ,hp,hq,hj⟩ := hubs (k := k) (t := 2*d) (A := univ \ A) (B := univ \ B)
    (by have := ambient A; omega) (by have := ambient B; omega)
    (by rw [he]; have := ambient (A ∩ B); omega)
  obtain ⟨U,X',W,Y,hu,hx,hw,hy,e₁,e₂,e₃,e₄,e₅⟩ := five hn hp hq hj
  obtain ⟨M,hm,a,b⟩ := bridge hn h.top
  obtain ⟨N,hh,c,e⟩ := bridge hn h.bottom
  have ep : Disjoint P A := disjoint_left.mpr fun _ hl => (mem_sdiff.mp (hP hl)).2
  have eq : Disjoint B Q := disjoint_right.mpr fun _ hl => (mem_sdiff.mp (hQ hl)).2
  obtain ⟨a',c'⟩ := disjoint_union_right.mp ep
  obtain ⟨b',e'⟩ := disjoint_union_left.mp eq
  let F : Pin → Finset Ω := ![X 0,X 1,X 2,X 3,P,Q,M,N,U,X',W,Y]
  have hs (i : Pin) : (F i).card = k := by
    fin_cases i
    · exact h.size 0
    · exact h.size 1
    · exact h.size 2
    · exact h.size 3
    · exact hp
    · exact hq
    · exact hm
    · exact hh
    · exact hu
    · exact hx
    · exact hw
    · exact hy
  have hadj (z : Pin × Pin) (hz : z ∈ ed) : Disjoint (F z.1) (F z.2) := by
    simp only [ed,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a'
    · exact a
    · exact b
    · exact b'
    · exact c'
    · exact c
    · exact e
    · exact e'
    · exact e₁
    · exact e₂
    · exact e₃
    · exact e₄
    · exact e₅
  refine ⟨⟨F,hs,fun _ _ => localize (R := fun i j => Disjoint (F i) (F j))
    (fun _ _ h => h.symm) hadj⟩,?_⟩
  intro p
  fin_cases p <;> rfl

theorem window_iff (hn : Fintype.card Ω = 2*k+d) :
    Window X k d ↔ ∃ f : Fold block Ω k, ∀ p, f.colors (pin p) = X p := by
  refine ⟨fun h => h.fill hn,?_⟩
  rintro ⟨f,hf⟩
  have bound (a b : Port) (i : Pin) (ha : block.Adj (pin a) i) (hb : block.Adj (pin b) i) :
      (X a ∪ X b).card ≤ k+d := by
    rw [← hf,← hf]
    have h := card_le_univ ((f.colors (pin a) ∪ f.colors (pin b)) ∪ f.colors i)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨f.separate ha,f.separate hb⟩),
      f.size,hn] at h
    omega
  refine ⟨fun p => (hf p) ▸ f.size (pin p),bound 0 1 6 (by decide) (by decide),
    bound 3 2 7 (by decide) (by decide),bound 0 3 4 (by decide) (by decide),
    bound 1 2 5 (by decide) (by decide),?_⟩
  have he : Disjoint ((X 0 ∪ X 3) ∩ (X 1 ∪ X 2)) (f.colors 4 ∪ f.colors 5) := by
    rw [← hf,← hf,← hf,← hf]
    exact disjoint_union_right.mpr ⟨(disjoint_union_left.mpr
      ⟨f.separate (by decide),f.separate (by decide)⟩).mono_left inter_subset_left,
      (disjoint_union_left.mpr
      ⟨f.separate (by decide),f.separate (by decide)⟩).mono_left inter_subset_right⟩
  have hu := card_le_univ (((X 0 ∪ X 3) ∩ (X 1 ∪ X 2)) ∪ (f.colors 4 ∪ f.colors 5))
  rw [card_union_of_disjoint he,hn] at hu
  have hv := card_union_add_card_inter (f.colors 4) (f.colors 5)
  rw [f.size,f.size] at hv
  have hj := (Two.necessary (δ := d) (s := k) (G := block) (i := 4) (j := 5)
    (z := f.joint 4 5) ⟨Ω,_,_,f,hn,fun _ => rfl⟩).2.2.2 spine (r := 2) rfl
  unfold Fold.joint at hj
  omega

end FracDenom.Theta
