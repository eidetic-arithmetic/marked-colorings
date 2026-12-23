/-
Every setting gives the exact price for every pair of prescribed lists. No denominator is skipped.
-/
import FracDenom.KeyboardAll

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed
variable {P Q : Ends} {N k : ℕ}
variable {M q r : ℕ}
variable [Fintype V] [Fintype I]
open Excess
variable [DecidableEq V]

structure Host (G : SimpleGraph V) (a b : V) (e : I → V × V) (M : ℕ) : Prop where
  ne : a ≠ b
  optional : Optional G e
  clear : Free e a ∧ Free e b
  missing : ∀ T, ¬ (select G e T).Adj a b
  geometry : ∃ g, ∀ T i, Good (flip (select G e T) a b i) g
  program : ∃ R : Finset I → ℕ, Antitone R ∧
    (∀ q, (∃ T, R T = q) ↔ 1 ≤ q ∧ q ≤ M) ∧
    ∀ T, let H := select G e T
         Rows H a b (R T) ∧
         (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (s : ℕ) (A B : State Ω s),
            PairSets H a b s A.val B.val ↔
              3*s + Rings.roundUp 1 (R T) (Amplifier.dist A B) ≤ Fintype.card Ω) ∧
         fracChromaticNumber H = 3 ∧ fracChromaticNumber (H ⊔ edge a b) = 3+1/(R T:ℝ) ∧
         ∀ s, foldPrice H s = 3*s ∧ foldPrice (H ⊔ edge a b) s = 3*s+Rings.roundUp 1 (R T) s

theorem program (p : Panel G a b e done (fun t => 1 ≤ t ∧ t ≤ M)) : Host G a b e M := by
  obtain ⟨R,u,r,h⟩ := readout p.rows
  refine ⟨p.ne,p.optional,⟨p.first rfl,p.second⟩,clean_edge p,uniform p,R,u,r,fun T => ?_⟩
  have hq := ((r _).mp ⟨T,rfl⟩).1
  exact ⟨h T,fun _ _ _ _ => (h T).prescribed (has_triangle p T) hq,
    (h T).values (has_triangle p T) hq p.ne⟩

theorem universal (h : ℕ) :
    ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (_ : DecidableEq V)
      (G : SimpleGraph V) (a b : V) (e : I → V × V),
      Fintype.card V = 9+56*h ∧ Fintype.card I = 10*h+1 ∧ Host G a b e (21*2^h-19) := by
  classical
  obtain ⟨V,I,l,m,G,a,b,e,n,k,p⟩ := finish h
  exact ⟨V,I,l,m,inferInstance,G,a,b,e,n,k,program p⟩

theorem lower (p : Host G a b e M) :
    M ≤ 2^Fintype.card I ∧ 2*Fintype.card I + 2 ≤ Fintype.card V := by
  obtain ⟨R,_,v,_⟩ := p.program
  exact ⟨many_settings (R := R) (fun _ l m => (v _).mpr ⟨l,m⟩),
    many_vertices p.ne p.optional p.clear.1 p.clear.2⟩

theorem optimal_order (M : ℕ) :
    ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (_ : DecidableEq V)
      (G : SimpleGraph V) (a b : V) (e : I → V × V) (L : ℕ),
      Fintype.card V = 9+56*Nat.log 2 M ∧ Fintype.card I = 10*Nat.log 2 M + 1 ∧
      M ≤ L ∧ Host G a b e L := by
  obtain ⟨V,I,l,t,g,G,a,b,e,n,k,p⟩ := universal (Nat.log 2 M)
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  rw [pow_succ] at h
  exact ⟨V,I,l,t,g,G,a,b,e,_,n,k,by omega,p⟩

end FracDenom.Keyboard
