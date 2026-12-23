/-
In the exceptional case, all centers vary on one coordinate line.
-/
import FracDenom.MajoritySizes

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

structure Pattern (P Q R : I → ℕ) (M : Finset Ω) (F : Ω → I → I → I → Prop)
    (y z : I) : Prop where
  large : 2 ≤ (emptyAt P).card
  card : (emptyAt P).card = M.card
  px : ∀ i, P i ≤ 1
  qy : ∀ i, Q i = if i = y then 0 else 1
  rz : ∀ i, R i = if i = z then 0 else 1
  left : Full P Q M F
  right : Full R P M (spin (spin F))

theorem indicator (h : (emptyAt Q).card = 1) (e : ∀ i, Q i ≤ 1) :
    ∃ y, ∀ i, Q i = if i = y then 0 else 1 := by
  obtain ⟨y,hy⟩ := card_eq_one.mp h
  refine ⟨y,fun i => ?_⟩
  have h' := at_zero (P := Q) (x := i)
  rw [hy,mem_singleton] at h'
  have := e i
  split
  · exact h'.mp ‹_›
  have hn := mt h'.mpr ‹_›
  omega

theorem Cover.pattern (p : Cover 2 P Q R M F)
    (ha : (emptyAt Q).card ≤ (emptyAt P).card) (hb : (emptyAt R).card ≤ (emptyAt P).card) :
    ∃ y z, Pattern P Q R M F y z := by
  obtain ⟨hg,hy,hz,hm⟩ := limits p.rot.zero_pos p.rot.rot.zero_pos ha hb
    p.zero_pair p.rot.rot.zero_pair p.zeros (fun e f g =>
      p.not_full (p.full e) (p.rot.full f) (p.rot.rot.full g))
  obtain ⟨y,hq⟩ := indicator hy (at_most_one (p.rot.zeros_eq (by omega)))
  obtain ⟨z,hr⟩ := indicator hz (at_most_one (p.rot.rot.zeros_eq (by omega)))
  exact ⟨y,z,hg,hm,at_most_one (p.zeros_eq (by omega)),hq,hr,
    p.full (by rw [hy,mul_one,hm]),p.rot.rot.full (by rw [hz,one_mul,hm])⟩

theorem Cover.patterns (p : Cover 2 P Q R M F) :
    (∃ y z, Pattern P Q R M F y z) ∨ (∃ z x, Pattern Q R P M (spin F) z x) ∨
      (∃ x y, Pattern R P Q M (spin (spin F)) x y) := by
  rcases le_total (emptyAt Q).card (emptyAt P).card with h|h
  · rcases le_total (emptyAt R).card (emptyAt P).card with g|g
    · exact .inl (p.pattern h g)
    exact .inr (.inr (p.rot.rot.pattern g (h.trans g)))
  rcases le_total (emptyAt R).card (emptyAt Q).card with g|g
  · exact .inr (.inl (p.rot.pattern g h))
  exact .inr (.inr (p.rot.rot.pattern (h.trans g) g))

end FracDenom.Majority
