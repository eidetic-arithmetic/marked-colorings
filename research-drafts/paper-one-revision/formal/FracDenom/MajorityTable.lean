/-
A statement with only the fold and three functions on permutations as input.
-/
import FracDenom.MajorityConverse

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U : I → Finset Ω} {W : I → I → I → Finset Ω}
variable {x y z a b i j k : I} {t : ℕ} {σ : Equiv.Perm I}

variable {f g h : Equiv.Perm I → ℕ}

def Plain (t : ℕ) (f g h : Equiv.Perm I → ℕ) :=
  ∃ r s u : ℕ, t=r+s+u ∧ f = (fun _ => r) ∧ g = (fun _ => s) ∧ h = (fun _ => u)

def Paired (t : ℕ) (f g h : Equiv.Perm I → ℕ) :=
  ∃ (r s u : ℕ) (y z : I), t=r+s+u+2 ∧ f = (fun σ => r + if σ y = z then 0 else 1) ∧
    g = (fun _ => s+1) ∧ h = (fun _ => u+1)

theorem Paired.model (hc : 3 ≤ Fintype.card I) (p : Paired t f g h) : Model t f g h := by
  obtain ⟨r,s,u,y,z,rfl,rfl,rfl,rfl⟩ := p
  exact exceptional hc r s u y z

theorem Moving.paired (p : Moving t W)
    (k : ∀ σ, weight W σ = f σ ∧ weight (cycle W) σ = g σ ∧ weight (cycle (cycle W)) σ = h σ) :
    Paired t f g h := by
  obtain ⟨r,s,u,y,z,e,q,a,b⟩ := p
  exact ⟨r,s,u,y,z,e.symm,funext (fun σ => (k σ).1.symm.trans (q σ)),
    funext (fun σ => (k σ).2.1.symm.trans (a σ)), funext (fun σ => (k σ).2.2.symm.trans (b σ))⟩

theorem table (hc : 3 ≤ Fintype.card I) :
    Model t f g h ↔ Plain t f g h ∨ Paired t f g h ∨ Paired t g h f ∨ Paired t h f g := by
  constructor
  · rintro ⟨Ω,j,W,p,k⟩
    rcases p.weights with q|q|q|q
    · obtain ⟨r,s,u,e,a,b,c⟩ := q
      exact .inl ⟨r,s,u,e.symm,funext (fun σ => (k σ).1.symm.trans (a σ)),
        funext (fun σ => (k σ).2.1.symm.trans (b σ)),funext (fun σ => (k σ).2.2.symm.trans (c σ))⟩
    · exact .inr (.inl (q.paired k))
    · exact .inr (.inr (.inl (q.paired (fun σ => ⟨(k σ).2.1,(k σ).2.2,(k σ).1⟩))))
    exact .inr (.inr (.inr (q.paired (fun σ => ⟨(k σ).2.2,(k σ).1,(k σ).2.1⟩))))
  rintro (⟨r,s,u,rfl,rfl,rfl,rfl⟩|p|p|p)
  · exact constant hc r s u
  · exact p.model hc
  · exact (p.model hc).rot.rot
  exact (p.model hc).rot

end FracDenom.Majority
