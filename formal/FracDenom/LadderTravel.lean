/-
The diameter in exchanges of at most d symbols is at most
3D for states of width Dd. This count is independent of the fold.
-/
import FracDenom.LadderMove

open Finset
namespace FracDenom.Ladder

variable {α : Type} {R : α → α → Prop} {x y z : α} {m n : ℕ}

def Trip (R : α → α → Prop) (n : ℕ) (x y : α) : Prop :=
  ∃ f : ℕ → α, f 0 = x ∧ f n = y ∧ ∀ i < n, R (f i) (f (i+1))

theorem Trip.nil (R : α → α → Prop) (x : α) : Trip R 0 x x :=
  ⟨fun _ => x,rfl,rfl,by intros; omega⟩

theorem Trip.cons (h : R x y) (p : Trip R m y z) : Trip R (m+1) x z := by
  obtain ⟨f,hf,he,hs⟩ := p
  let g : ℕ → α := fun i => Nat.casesOn i x f
  refine ⟨g,rfl,he,?_⟩
  rintro (_|i) hi
  · change R x (f 0)
    rwa [hf]
  exact hs _ (by omega)

theorem Trip.append (p : Trip R m x y) (q : Trip R n y z) : Trip R (m+n) x z := by
  obtain ⟨f,hf,he,hs⟩ := p
  obtain ⟨g,hg,hu,ht⟩ := q
  let F := fun i => if i < m then f i else g (i-m)
  have h₁ (i) (hi : i ≤ m) : F i = f i := by
    rcases lt_or_eq_of_le hi with h|rfl
    · exact ite_eq_left h
    simp [F,hg,he]
  have h₂ (i) (hi : m ≤ i) : F i = g (i-m) := ite_eq_right (not_lt.mpr hi)
  refine ⟨F,(h₁ 0 (by omega)).trans hf,by rw [h₂ _ (by omega),Nat.add_sub_cancel_left,hu],?_⟩
  intro i hi
  by_cases h : i < m
  · rw [h₁ i h.le,h₁ _ h]
    exact hs i h
  rw [h₂ i (by omega),h₂ _ (by omega),show i+1-m = i-m+1 by omega]
  exact ht _ (by omega)

variable {Ω : Type} [DecidableEq Ω] {S : Finset Ω} {a d D : ℕ}

theorem reach_right (p q : State S a) (h : p.x = q.x) (hc : (q.y \ p.y).card ≤ D*d) :
    Trip (Step d) D p q := by
  induction D generalizing p with
  | zero =>
    have hg : q.y ⊆ p.y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have he := eq_of_subset_of_card_le hg (p.cy.trans q.cy.symm).le
    have hp : p = q := by cases p; cases q; simp_all
    exact hp ▸ Trip.nil _ p
  | succ D ih =>
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq (min_le_right d (q.y \ p.y).card)
    have hy : Disjoint U p.x := (q.sep.symm.mono_left (hu.trans sdiff_subset)) |>.mono_right
      (by rw [h])
    obtain ⟨r,hr,hs,hc'⟩ := install p.flip q.flip U hu (he.le.trans (min_le_left _ _)) hy
    change (q.y \ r.x).card + U.card ≤ (q.y \ p.y).card at hc'
    rw [Nat.succ_mul] at hc
    exact Trip.cons hr.flip (ih r.flip (hs.symm.trans h) (by change (q.y \ r.x).card ≤ _; omega))

variable [Fintype Ω]

theorem reach_left (p q : State S a) (hc : (q.x \ p.x).card ≤ D*d)
    (room : S.card+2*a+d ≤ Fintype.card Ω) :
    ∃ r : State S a, Trip (Step d) (2*D) p r ∧ r.x = q.x := by
  induction D generalizing p with
  | zero =>
    have hg : q.x ⊆ p.x := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact ⟨p,Trip.nil _ p,(eq_of_subset_of_card_le hg (p.cx.trans q.cx.symm).le).symm⟩
  | succ D ih =>
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq (min_le_right d (q.x \ p.x).card)
    obtain ⟨b,hb,hx,hy⟩ := clear_batch p U (he.le.trans (min_le_left _ _)) room
    rw [hx] at hu he hc
    obtain ⟨r,hr,_,hc'⟩ := install b q U hu (he.le.trans (min_le_left _ _)) hy
    rw [Nat.succ_mul] at hc
    obtain ⟨z,hz,he'⟩ := ih r (by omega)
    exact ⟨z,by rw [show 2*(D+1) = 2*D+1+1 by omega]; exact Trip.cons hb (Trip.cons hr hz),he'⟩

theorem travel (p q : State S a) (ha : a ≤ D*d) (room : S.card+2*a+d ≤ Fintype.card Ω) :
    Trip (Step d) (3*D) p q := by
  obtain ⟨r,hr,he⟩ := reach_left p q (((card_le_card sdiff_subset).trans_eq q.cx).trans ha) room
  have hs := reach_right r q he (((card_le_card sdiff_subset).trans_eq q.cy).trans ha)
  rw [show 3*D = 2*D+D by omega]
  exact hr.append hs

end FracDenom.Ladder
