/-
The complete two-block profile, simultaneously for every split and every order.
-/
import FracDenom.TwoBlockTriple

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}
open Majority Witness
variable {Ω : Type} [Fintype I] [Fintype V] [Fintype Ω]
variable {F : I → Finset V → Finset Ω} {G : I → I → Finset Ω}
variable {t α β h : ℕ} {l : Ω → Option (V ⊕ I)} {P : V → ℕ} {R : I → ℕ}
variable {M N : Finset Ω} {T : Ω → I → Finset (Finset V)} {o o₁ o₂ : Ω} {f : Ω → I}

def Reads (F : I → Finset V → Finset Ω) (α : ℕ) (H : (I → V) → (I → V) → Prop) :=
  ∀ ⦃A C⦄, Split A C → value F A C = α + if H A C then 0 else 1

inductive Profile (F : I → Finset V → Finset Ω) (α : ℕ) : Prop where
  | majority (a b d : V) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (read : Reads F α (fun A _ => Two A a b d))
    (seals : ∀ ⦃E⦄, Matching E → Sealed F E)
  | pair (a b : V) (ab : a ≠ b)
    (read : Reads F α (fun A _ => Both A a b))
    (seals : ∀ ⦃E⦄, Matching E → Separate E a b → Sealed F E)
  | corner (a b d : V) (r : I) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (read : Reads F α (fun A C => Test A C a b d r))
    (seals : ∀ ⦃E⦄, Matching E → Separate E a b → Sealed F E)

theorem classify (p : EdgeGrid.Array t F) :
    (∃ α, ∀ ⦃A C⦄, Split A C → value F A C = α) ∨ ∃ α, Profile F α := by
  obtain ⟨l,u,v,h,P,R,M,T,q⟩ := p.reduce
  rcases q.cover.classify with rfl|⟨rfl,w⟩|⟨rfl,⟨a,b,f,w⟩|⟨a,b,d,r,o₁,o₂,w⟩⟩
  · exact .inl ⟨u,fun _ _ g => uniform q g⟩
  · obtain ⟨a,b,d,ab,ad,bd,k⟩ := card_eq_three.mp w.three
    exact .inr ⟨u,.majority a b d ab ad bd (fun _ _ g => one q g w k)
      (fun _ m => q.one_sealed w m)⟩
  · exact .inr ⟨u,.pair a b w.ne (fun _ _ g => twins q g w)
      (fun _ m => q.twins_sealed w m)⟩
  exact .inr ⟨u,.corner a b d r w.ab w.ad w.bd (fun _ _ g => triple q g w)
    (fun _ m => q.triple_sealed w m)⟩

variable {H : (I → V) → (I → V) → Prop}

omit [Fintype V] in
theorem Reads.rise (p : Reads F α H) (g : Split A C) :
    α ≤ value F A C ∧ value F A C ≤ α+1 := by
  rw [p g]
  split <;> omega

omit [Fintype V] in
theorem Reads.small (p : Reads F α H) (g : Split A C) : value F A C ≤ α ↔ H A C := by
  rw [p g]
  split <;> simp_all

omit [Fintype V] in
theorem Reads.high (p : Reads F α H) (g : Split A C) (h : ¬H A C) :
    value F A C = α+1 := by rw [p g]; simp [h]

omit [Fintype V] in
theorem Reads.large (p : Reads F α H) (g : Split A C) (h : H A C → ¬H C A) :
    max (value F A C) (value F C A) = α+1 := by
  by_cases u : H A C
  · rw [p.high g.symm (h u),max_eq_right (p.rise g).2]
  rw [p.high g u,max_eq_left (p.rise g.symm).2]

end FracDenom.TwoBlock
