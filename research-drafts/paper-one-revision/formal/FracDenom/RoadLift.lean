/-
Relation-valued path extension, including the case in which
one internal link has been opened.
-/
import FracDenom.RoadGraph

open SimpleGraph
namespace FracDenom.Roads
open Ladder (Trip)
open Excess

variable {V E A : Type} (R : Roads V E) {B : A → A → Prop} {e : E} {i : ℕ}
    {H : SimpleGraph R.Site} {u v : R.Site}

theorem read {f : R.Site → A} (h : ∀ ⦃x y⦄, R.graph.Adj x y → B (f x) (f y)) (e : E) :
    Trip B (R.len e) (f (.inl (R.src e))) (f (.inl (R.dst e))) :=
  ⟨fun i => f (R.pt e i),congrArg f (R.start e),congrArg f (R.finish e),fun _ hi =>
    h (R.link hi)⟩

variable (hs : ∀ x y, B x y → B y x)
include hs

theorem assign (h : H ≤ R.graph) (f : V → A)
    (hw : ∀ e, ∃ p : ℕ → A, p 0 = f (R.src e) ∧ p (R.len e) = f (R.dst e) ∧
      ∀ i < R.len e, H.Adj (R.pt e i) (R.pt e (i+1)) → B (p i) (p (i+1))) :
    ∃ g : R.Site → A, (∀ ⦃x y⦄, H.Adj x y → B (g x) (g y)) ∧
      ∀ v, g (.inl v) = f v := by
  choose p hp hq he using hw
  let g : R.Site → A := Sum.elim f fun a => p a.1 (a.2.val+1)
  have ha (e : E) (i : ℕ) (hi : i ≤ R.len e) : g (R.pt e i) = p e i := by
    by_cases hz : i = 0
    · subst i; rw [start]; exact (hp e).symm
    by_cases ht : i = R.len e
    · subst i; rw [finish]; exact (hq e).symm
    unfold len at *
    rw [pt,Ear.at_interior (by omega) (by omega)]
    change p e (i-1+1) = _
    rw [Nat.sub_add_cancel (by omega)]
  refine ⟨g,?_,fun _ => rfl⟩
  intro x y h'
  rcases h h' with ⟨e,k,hk,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> rw [ha e _ hk.le,ha e _ hk]
  · exact he e _ hk h'
  exact hs _ _ (he e _ hk h'.symm)

theorem extend (f : V → A) (hf : ∀ e, Trip B (R.len e) (f (R.src e)) (f (R.dst e))) :
    ∃ g : R.Site → A, (∀ ⦃x y⦄, R.graph.Adj x y → B (g x) (g y)) ∧
      ∀ v, g (.inl v) = f v := by
  apply R.assign hs le_rfl f
  intro e
  obtain ⟨p,h₁,h₂,h₃⟩ := hf e
  exact ⟨p,h₁,h₂,fun i h _ => h₃ i h⟩

theorem broken (ht : ∀ x, ∃ y, B x y) (x y : A) {i n : ℕ} (hi : i < n) :
    ∃ p : ℕ → A, p 0 = x ∧ p n = y ∧ ∀ j < n, j ≠ i → B (p j) (p (j+1)) := by
  obtain ⟨_,p,hp,_,he⟩ := walk_to ht x i
  obtain ⟨_,h⟩ := walk_to ht y (n-(i+1))
  obtain ⟨q,_,hq,hf⟩ := backwards hs h
  refine ⟨fun j => if j ≤ i then p j else q (j-(i+1)),by simpa,by simp [hi.not_ge,hq],?_⟩
  intro j hj hn
  by_cases hh : j < i
  · simp only [ite_eq_left hh.le,ite_eq_left (show j+1 ≤ i by omega)]
    exact he _ hh
  simp only [ite_eq_right (show ¬j ≤ i by omega),ite_eq_right (show ¬j+1 ≤ i by omega)]
  rw [show j+1-(i+1) = j-(i+1)+1 by omega]
  exact hf _ (by omega)

theorem opening (ht : ∀ x, ∃ y, B x y) (h : H ≤ R.graph)
    (hi : i < R.len e) (hh : ¬ H.Adj (R.pt e i) (R.pt e (i+1)))
    (f : V → A) (hf : ∀ l, l ≠ e → Trip B (R.len l) (f (R.src l)) (f (R.dst l))) :
    ∃ g : R.Site → A, (∀ ⦃x y⦄, H.Adj x y → B (g x) (g y)) ∧
      ∀ v, g (.inl v) = f v := by
  apply R.assign hs h f
  intro l
  by_cases he : l = e
  · subst l
    obtain ⟨p,hp,hq,hb⟩ := broken hs ht (f (R.src e)) (f (R.dst e)) hi
    exact ⟨p,hp,hq,fun j hj h' => hb j hj (by rintro rfl; contradiction)⟩
  obtain ⟨p,hp,hq,hb⟩ := hf l he
  exact ⟨p,hp,hq,fun i hi _ => hb _ hi⟩

end FracDenom.Roads
