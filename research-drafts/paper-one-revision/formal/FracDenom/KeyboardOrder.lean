/-
Turning on more switches can only decrease the allowance. Every positive interval needs many settings.
-/
import FracDenom.KeyboardLayers

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed
variable {P Q : Ends} {N k : ℕ}
variable {M q r : ℕ}

theorem compare {H : SimpleGraph V} (c : G ≤ H) (t : Rows G a b q) (l : Rows H a b r) :
    r ≤ q := by
  have v := (l.count (s := r) (d := 1) (z := 0) (Nat.zero_le _)).mpr (by simp)
  obtain ⟨Ω,i,j,f,w,p⟩ := v
  have g : pairCount G a b r (3*r+1) 0 :=
    ⟨Ω,i,j,f.pull id (fun _ _ z => c z),w,p⟩
  simpa using (t.count (s := r) (d := 1) (Nat.zero_le _)).mp g

theorem readout (p : Presents G a b e S) :
    ∃ R : Finset I → ℕ, Antitone R ∧ (∀ q, (∃ T, R T = q) ↔ S q) ∧
      ∀ T, Rows (select G e T) a b (R T) := by
  choose R h t using p.sound
  refine ⟨R,fun T U g => compare (select_mono G e g) (t T) (t U),?_,t⟩
  intro q
  constructor
  · rintro ⟨T,rfl⟩
    exact h T
  intro z
  obtain ⟨T,u⟩ := p.complete q z
  exact ⟨T,le_antisymm (compare le_rfl u (t T)) (compare le_rfl (t T) u)⟩

variable [Fintype V] [Fintype I]

theorem many_settings {R : Finset I → ℕ} (l : ∀ q, 1 ≤ q → q ≤ M → ∃ T, R T = q) :
    M ≤ 2^Fintype.card I := by
  choose τ h using fun i : Fin M => l (i.val+1) (by omega) (by omega)
  have u : Function.Injective τ := by
    intro i j z
    exact Fin.ext (Nat.succ.inj ((h i).symm.trans ((congrArg R z).trans (h j))))
  simpa using Fintype.card_le_of_injective _ u

theorem many_vertices (d : a ≠ b) (p : Optional G e) (x : Free e a) (y : Free e b) :
    2*Fintype.card I + 2 ≤ Fintype.card V := by
  let f : I × Bool ⊕ Bool → V := Sum.elim (endpoint e) (fun i => if i then b else a)
  have u : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (p.independent h)
    · cases j
      · exact (x i h).elim
      · exact (y i h).elim
    · cases i
      · exact (x j h.symm).elim
      · exact (y j h.symm).elim
    · cases i <;> cases j <;> simp [f,d,d.symm] at h ⊢
  simpa [Fintype.card_sum,Fintype.card_prod,mul_comm] using Fintype.card_le_of_injective _ u

end FracDenom.Keyboard
