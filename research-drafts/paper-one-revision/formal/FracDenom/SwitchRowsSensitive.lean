/-
Exactly two letters can fail a single substitution outside the fixed row.
-/
import FracDenom.SwitchRowsFixed

open Finset
namespace FracDenom.SwitchRows

open TwoBlock
open scoped Classical
variable {V I : Type} {A B C D : I → V} {S T : Finset I}
variable {i j k l r s u v o : I} {x y z a b d : V} {σ τ : Equiv.Perm I}
variable {H K : (I → V) → (I → V) → Prop}

def Sensitive (H : (I → V) → (I → V) → Prop) (A C : I → V) (o : I) (D : Finset I) :=
  ∀ (σ : Equiv.Perm I) (i : I), i ≠ o → (trial H (A ∘ σ) C {i} ↔ σ i ∉ D)

theorem Laws.congr (p : Laws H A C o) (g : Split A C)
    (w : ∀ ⦃U W⦄, Split U W → (H U W ↔ K U W)) : Laws K A C o := by
  intro σ τ q
  exact (p σ τ q).transfer fun S => w (changed (g.permute σ τ) S)

theorem Sensitive.congr {D : Finset I} (p : Sensitive H A C o D) (g : Split A C)
    (w : ∀ ⦃U W⦄, Split U W → (H U W ↔ K U W)) : Sensitive K A C o D := by
  intro σ i n
  exact (w (changed (g.permute σ (Equiv.refl _)) {i})).symm.trans (p σ i n)

theorem pair_test (g : Split A C) (n : a ≠ b) (w : Both A a b) (o : I) :
    ∃ D : Finset I, D.card = 2 ∧ Sensitive (fun A _ => Both A a b) A C o D := by
  obtain ⟨⟨j,p⟩,⟨k,q⟩⟩ := w
  refine ⟨{j,k},card_pair (indices p q n),fun σ i _ => ?_⟩
  have t : Split (A ∘ σ) C := g.permute σ (Equiv.refl _)
  simp only [trial,Both,single t ((has_comp A σ).mpr (show Has A a from ⟨j,p⟩)),
    single t ((has_comp A σ).mpr (show Has A b from ⟨k,q⟩))]
  rw [← p,← q]
  simp [g.left.eq_iff,not_or]

variable [Fintype I]

theorem corner (hc : 3 ≤ Fintype.card I) (g : Split A C)
    (w : Laws (fun A C => Test A C a b d r) A C o)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (h : Test A C a b d r) :
    ∃ D : Finset I, D.card = 2 ∧ Sensitive (fun A C => Test A C a b d r) A C o D := by
  obtain ⟨l,t,u⟩ := corner_fixed hc g w ab ad bd h
  obtain ⟨D,v,e⟩ := pair_test g ab l o
  refine ⟨D,v,fun σ i k => ?_⟩
  rw [← e σ i k]
  have n : r ≠ i := by grind
  simp [trial,Test,n,t,Ne.symm ad,Ne.symm bd]

variable {Ω : Type} [Fintype V] [Fintype Ω] {F : I → Finset V → Finset Ω} {t m : ℕ}

def Good (F : I → Finset V → Finset Ω) (m : ℕ) (A C : I → V) := value F A C ≤ m

theorem two (p : EdgeGrid.Array t F) (g : Split A C)
    (l : value F A C = m) (n : m < value F C A) (w : Laws (Good F m) A C o) :
    ∃ D : Finset I, D.card = 2 ∧ Sensitive (Good F m) A C o D := by
  have k := unequal p g (l.trans_lt n)
  rw [l] at k
  have y : Good F m A C := l.le
  have convert (H : (I → V) → (I → V) → Prop) (u : Reads F m H) :
      (∃ D : Finset I, D.card = 2 ∧ Sensitive H A C o D) →
       ∃ D : Finset I, D.card = 2 ∧ Sensitive (Good F m) A C o D := by
    rintro ⟨D,d,z⟩
    exact ⟨D,d,z.congr g (fun _ _ a => (u.small a).symm)⟩
  cases k with
  | majority a b d ab ad bd h _ =>
    exact (majority p.size g (w.congr g (fun _ _ e => h.small e)) ab ad bd ((h.small g).mp y)).elim
  | pair a b ab h _ =>
    exact convert _ h (pair_test g ab ((h.small g).mp y) o)
  | corner a b d r ab ad bd h _ =>
    exact convert _ h (corner p.size g (w.congr g (fun _ _ e => h.small e))
      ab ad bd ((h.small g).mp y))

end FracDenom.SwitchRows
