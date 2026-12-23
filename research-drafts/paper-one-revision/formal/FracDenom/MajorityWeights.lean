/-
The weights on three groups are constant and additive or have one specified pairing exception.
-/
import FracDenom.MajorityFixed

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable [Fintype Ω] {W : I → I → I → Finset Ω} {m : Marking W}
variable {t b d e : ℕ}
variable {σ : Equiv.Perm I} {D : Finset Ω} {u v w : I}

def Stable (t : ℕ) (W : I → I → I → Finset Ω) :=
  ∃ b d e : ℕ, b+d+e=t ∧ (∀ σ, weight W σ = b) ∧ (∀ σ, weight (cycle W) σ = d) ∧
    ∀ σ, weight (cycle (cycle W)) σ = e

def Moving (t : ℕ) (W : I → I → I → Finset Ω) :=
  ∃ (b d e : ℕ) (y z : I), b+d+e+2=t ∧
    (∀ σ, weight W σ = b + if σ y = z then 0 else 1) ∧
    (∀ σ, weight (cycle W) σ = d+1) ∧ (∀ σ, weight (cycle (cycle W)) σ = e+1)

theorem Trim.moving (p : Cube t W) (s : Trim t m b d e) (he : b+d+e+2=t)
    (hg : Exceptional m b d e) : Moving t W := by
  obtain ⟨y,z,g⟩ := hg
  have h : Fault t m b d e y z := ⟨p,s,he,g⟩
  exact ⟨b,d,e,y,z,he,h.change,h.y_axis,h.z_axis⟩

theorem Cube.weights (p : Cube t W) :
    Stable t W ∨ Moving t W ∨ Moving t (cycle W) ∨ Moving t (cycle (cycle W)) := by
  obtain ⟨m⟩ := classes W
  obtain ⟨b,d,e,s,g⟩ := p.classify m
  rcases g with h|⟨h,g|g|g⟩
  · exact .inl ⟨b,d,e,h,s.exact_weight p h,s.rot.exact_weight p.rot (by omega),
      s.rot.rot.exact_weight p.rot.rot (by omega)⟩
  · exact .inr (.inl (s.moving p h g))
  · exact .inr (.inr (.inl (s.rot.moving p.rot (by omega) g)))
  exact .inr (.inr (.inr (s.rot.rot.moving p.rot.rot (by omega) g)))

theorem Moving.interval (g : Moving t W) (σ τ υ : Equiv.Perm I) :
    ∃ k ≤ 1, weight W σ + weight (cycle W) τ + weight (cycle (cycle W)) υ = t+k := by
  obtain ⟨b,d,e,y,z,h,x₁,x₂,x₃⟩ := g
  rw [x₁,x₂,x₃]
  split
  · exact ⟨0,by omega,by omega⟩
  exact ⟨1,by omega,by omega⟩

theorem Cube.interval (p : Cube t W) (σ τ υ : Equiv.Perm I) :
    ∃ k ≤ 1, weight W σ + weight (cycle W) τ + weight (cycle (cycle W)) υ = t+k := by
  rcases p.weights with g|g|g|g
  · obtain ⟨_,_,_,h,x₁,x₂,x₃⟩ := g
    exact ⟨0,by omega,by rw [x₁,x₂,x₃,h,add_zero]⟩
  · exact g.interval σ τ υ
  · obtain ⟨k,hk,he⟩ := g.interval τ υ σ
    change _ + weight W σ = t+k at he
    exact ⟨k,hk,by omega⟩
  obtain ⟨k,hk,he⟩ := g.interval υ σ τ
  change weight (cycle (cycle W)) υ + weight W σ + weight (cycle W) τ = t+k at he
  exact ⟨k,hk,by omega⟩

end FracDenom.Majority
