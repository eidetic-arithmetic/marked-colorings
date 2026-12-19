/-
Fill the short and long rungs. These constructions work at every
palette size, with the actual lists prescribed at both ends.
-/
import FracDenom.LadderTravel

open Finset
namespace FracDenom.Ladder

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {A B S : Finset Ω} {k d D m : ℕ}

def Link (k : ℕ) (A B : Finset Ω) := A.card = k ∧ B.card = k ∧ Disjoint A B

omit [DecidableEq Ω] [Fintype Ω] in
theorem line_data (h : Trip (Link k) m A B) (ha : A.card = k) :
    ∃ f : ℕ → Finset Ω, f 0 = A ∧ f m = B ∧ (∀ i ≤ m, (f i).card = k) ∧
      ∀ i < m, Disjoint (f i) (f (i+1)) := by
  obtain ⟨f,hf,hg,he⟩ := h
  refine ⟨f,hf,hg,?_,fun i hi => (he i hi).2.2⟩
  rintro (_|i) hi
  · exact hf.symm ▸ ha
  · exact (he i hi).2.1

theorem even_line (hn : Fintype.card Ω = 2*k+d) (ha : A.card = k)
    (hb : B.card = k) (hj : k ≤ (A ∩ B).card + m*d) : Trip (Link k) (2*m) A B := by
  induction m generalizing A with
  | zero =>
    have h := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := B)) (by omega)
    have g := eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := B)) (by omega)
    rw [h.symm.trans g]
    exact Trip.nil _ _
  | succ m ih =>
    let l := min d (B \ A).card
    have he := card_sdiff_add_card_inter B A
    rw [inter_comm] at he
    have ht := card_sdiff_add_card_inter A B
    obtain ⟨C,hc,h₁,h₂⟩ := Two.pick A B (u := (A ∩ B).card) (w := l)
      (v := (A \ B).card - l) (t := 0) le_rfl (Nat.sub_le ..) (min_le_right ..) (Nat.zero_le _)
    rw [Nat.succ_mul] at hj
    rw [inter_comm] at h₂
    have hu := card_union_add_card_inter A C
    unfold l at *
    obtain ⟨M,hm,hA,hB⟩ := Theta.bridge (A := A) (B := C) hn (by omega)
    have hC : C.card = k := by omega
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    exact Trip.cons (y := M) ⟨ha,hm,hA⟩
      (Trip.cons (y := C) ⟨hm,hC,hB⟩ (ih hC (by omega)))

theorem odd_line (hn : Fintype.card Ω = 2*k+d) (ha : A.card = k)
    (hb : B.card = k) (hj : (A ∩ B).card ≤ m*d) : Trip (Link k) (2*m+1) A B := by
  induction m generalizing A with
  | zero =>
    refine Trip.cons (y := B) ⟨ha,hb,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp ?_)⟩
      (Trip.nil _ _)
    omega
  | succ m ih =>
    rw [Nat.succ_mul,add_comm] at hj
    obtain ⟨M,C,hm,hc,h₁,h₂,he⟩ := Theta.exchange hn ha hb hj
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega]
    exact Trip.cons (y := M) ⟨ha,hm,h₁⟩ (Trip.cons (y := C) ⟨hm,hc,h₂⟩ (ih hc he))

/-- The two lists on a long rung must work for both adjacent states. -/
theorem across {a : ℕ} (p q : State S a) (h : Step d p q) (hs : S.card+a = k)
    (hk : S.card ≤ (2*D+1)*d) (hn : Fintype.card Ω = 2*k+d) :
    ∃ A B : Finset Ω, A.card = k ∧ B.card = k ∧ (A ∩ B).card ≤ 2*D*d ∧
      Disjoint (S ∪ p.x) A ∧ Disjoint A (S ∪ q.x) ∧
      Disjoint (S ∪ p.y) B ∧ Disjoint B (S ∪ q.y) := by
  let X := S ∪ (p.x ∪ q.x)
  let Y := S ∪ (p.y ∪ q.y)
  have h₁ : X.card ≤ k+d := (card_union_le ..).trans (by have := h.left; omega)
  have h₂ : Y.card ≤ k+d := (card_union_le ..).trans (by have := h.right; omega)
  have he : (univ \ X) ∪ (univ \ Y) = univ \ S := by
    ext z
    have hz : z ∈ p.x ∪ q.x → z ∈ p.y ∪ q.y → False := fun hx => disjoint_left.mp h.apart hx
    simp only [X,Y,mem_sdiff,mem_univ,mem_union,true_and]
    simp only [mem_union] at hz
    tauto
  have hc (T : Finset Ω) : (univ \ T).card+T.card = 2*k+d :=
    (card_sdiff_add_card_eq_card (subset_univ T)).trans (card_univ.trans hn)
  rw [add_mul,mul_assoc,one_mul] at hk
  obtain ⟨A,hA,B,hB,ha,hb,hj⟩ := Theta.hubs (k := k) (t := 2*D*d)
    (A := univ \ X) (B := univ \ Y) (by have := hc X; omega) (by have := hc Y; omega)
    (by rw [he,mul_assoc]; have := hc S; omega)
  have dx : Disjoint A X := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hA h)).2
  have dy : Disjoint B Y := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hB h)).2
  exact ⟨A,B,ha,hb,hj,dx.symm.mono_left (union_subset_union (Subset.refl _) subset_union_left),
    dx.mono_right (union_subset_union (Subset.refl _) subset_union_right),
    dy.symm.mono_left (union_subset_union (Subset.refl _) subset_union_left),
    dy.mono_right (union_subset_union (Subset.refl _) subset_union_right)⟩

end FracDenom.Ladder
