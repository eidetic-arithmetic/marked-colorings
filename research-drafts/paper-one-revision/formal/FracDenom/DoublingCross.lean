/-
A compatible list cannot introduce any name from outside the first rule.
-/
import FracDenom.DoublingPairs

open Finset
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t : ℕ} {Ω : Type} [Fintype Ω]
variable {Z e f : Finset (Fin (2*c))} {a b i : Fin (2*c)} {o : Ω}
variable {l : Ω → Option (Fin (2*c) ⊕ Fin c)}
variable {F H : Finset (Fin (2*c)) → Finset Ω}

omit [Fintype Ω] in
theorem outside (z : Z.card = 3) (p : e.card = 2) : ∃ b ∈ Z, b ∉ e := by
  by_contra! q
  have := card_le_card (show Z ⊆ e from fun _ h => q _ h)
  omega

omit [Fintype Ω] in
theorem opposite (hc : 3 ≤ c) (z : Z.card = 3) (p : e.card = 2) :
    ∃ b ∉ e, a ≠ b ∧ (a ∈ Z ∨ b ∈ Z) := by
  by_cases h : a ∈ Z
  · have j : 3 ≤ (univ \ Z).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,z]; omega
    have w : ¬ univ \ Z ⊆ e := fun g => by have := card_le_card g; omega
    obtain ⟨v,r,s⟩ := not_subset.mp w
    exact ⟨v,s,fun y => (mem_sdiff.mp r).2 (y ▸ h),.inl h⟩
  obtain ⟨b,u,v⟩ := outside z p
  exact ⟨b,v,fun y => h (y.symm ▸ u),.inr u⟩

theorem Rule.block (q : Rule k Z l) (hc : 3 ≤ c) (p : Coloring k F) (g : Follows Z l F)
    (d : e.card = 2) (w : l o = some (.inl a)) :
    ∃ f : Finset (Letters c), f.card = 2 ∧ o ∈ F f ∧ (a ∉ e → Disjoint e f) := by
  obtain ⟨b,u,n,v⟩ := opposite (a:=a) hc q.three d
  have m : Meet {a,b} Z := v.elim (fun j => ⟨a,by simp,j⟩) (fun j => ⟨b,by simp,j⟩)
  refine ⟨{a,b},card_pair n,(q.forced p g (card_pair n) m).mpr (.inl ⟨a,by simp,w⟩),?_⟩
  intro he
  exact disjoint_left.mpr fun x h t => by
    simp only [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · exact he h
    exact u h

theorem Rule.cross (q : Rule k Z l) (hc : 3 ≤ c) (p : Coloring k F) (g : Follows Z l F)
    (d : e.card = 2) (s : ∀ f : Finset (Letters c), f.card = 2 → Disjoint e f → o ∉ F f) :
    Allowed Z l e o := by
  cases w : l o with
  | none =>
    have j := triangle_meet q.three d fun f hf => meet_iff.mpr fun hf' =>
      s f (mem_powersetCard.mp hf).2 hf' (q.shared p g w hf)
    exact .inr ⟨w,(mem_powersetCard.mp j).1⟩
  | some a =>
    cases a with
    | inr r => exact (q.never o r w).elim
    | inl a =>
      obtain ⟨f,u,v,h⟩ := q.block hc p g d w
      exact .inl ⟨a,by_contra fun j => s f u (h j) v,w⟩

theorem Rule.used (q : Rule k Z l) (hc : 3 ≤ c) (p : Coloring k F) (g : Follows Z l F)
    (o : Ω) : ∃ e : Finset (Letters c), e.card = 2 ∧ o ∈ F e := by
  obtain ⟨a,b,d,ab,_,_,h⟩ := card_eq_three.mp q.three
  have i : {a,b} ∈ pairs Z := mem_powersetCard.mpr
    ⟨by rw [h]; simp [insert_subset_iff],card_pair ab⟩
  cases w : l o with
  | none => exact ⟨_,card_pair ab,q.shared p g w i⟩
  | some x =>
    cases x with
    | inr r => exact (q.never o r w).elim
    | inl x =>
      obtain ⟨f,u,v,_⟩ := q.block hc p g (card_pair ab) w
      exact ⟨f,u,v⟩

end FracDenom.Doubling
