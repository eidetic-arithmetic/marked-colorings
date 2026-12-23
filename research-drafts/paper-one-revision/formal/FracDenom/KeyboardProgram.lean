/-
Soundness for every subset and completeness on the entire claimed set of allowances.
-/
import FracDenom.KeyboardMatch

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}

structure Presents (G : SimpleGraph V) (a b : V) (e : I → V × V) (S : ℕ → Prop) : Prop where
  positive : ∀ q, S q → 0 < q
  sound : ∀ T, ∃ q, S q ∧ Rows (select G e T) a b q
  complete : ∀ q, S q → ∃ T, Rows (select G e T) a b q

def Acts (H : SimpleGraph (Face n)) (u v x y : Face n) (f : Bool → ℕ → ℕ) :=
  (∀ i q, 0 < q → Carries (flip H u v i) x y q (f i q)) ∧
  ∀ i q, 0 < q → 0 < f i q

theorem apply_step (d : a ≠ b) (p : Presents G a b e S) (g : u ≠ v)
    (w : Acts H u v x y f) :
    Presents (graph G d H) (link d n x) (link d n y) (grow e d u v) (Next S f) := by
  constructor
  · rintro _ ⟨q,h,i,rfl⟩
    exact w.2 i q (p.positive _ h)
  · intro U
    obtain ⟨T,i,rfl⟩ := unpack U
    rw [select_grow e d g]
    obtain ⟨q,h,z⟩ := p.sound T
    exact ⟨f i q,⟨q,h,i,rfl⟩,z.insert d (w.1 i q (p.positive q h))⟩
  rintro _ ⟨q,h,i,rfl⟩
  obtain ⟨T,z⟩ := p.complete q h
  exact ⟨pack T i,by rw [select_grow e d g]; exact z.insert d (w.1 i q (p.positive q h))⟩

theorem unit_action : Acts (n := 3) single 1 3 3 2 unit :=
  ⟨fun i q _ => reset_rows i q,by intro i q _; cases i <;> simp [unit,step]⟩

theorem twice_action : Acts (n := 11) short 2 11 11 10 twice :=
  ⟨fun i q _ => twice_rows i q,by intro i q _; cases i <;> simp [twice,step]⟩

theorem shift_action : Acts (n := 6) tick 1 4 3 2 shift :=
  ⟨fun i q _ => tick_rows i q,by intro i q _; cases i <;> simp [shift]⟩

theorem cap_action : Acts (n := 2) cap 2 3 0 1 stop :=
  ⟨cap_rows,by intro i q h; cases i <;> simp [stop,step,h]⟩

end FracDenom.Keyboard
