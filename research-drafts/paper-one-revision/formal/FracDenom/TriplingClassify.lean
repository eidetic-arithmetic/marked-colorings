/-
At every slope n/3 with n at least nine, the three simultaneous drops are exactly additive.
-/
import FracDenom.TriplingRate

open Finset SimpleGraph
namespace FracDenom.Tripling


open Base3 Higher Levels
open Doubling (fee StrictAt allowance)
open scoped Classical
variable {n k m t d q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {C : Finset (Fin n)} {r : V} {P : ℕ → Prop} {f : ℕ → ℕ}

theorem Tripled.forces (p : Tripled n P f) (g : 9 ≤ n) (h : Swing.Price f) :
    (∃ i > 0, P i) ∧ ∀ i j, P i → P j → P (i+j) := by
  obtain ⟨V,d,G,b⟩ := h
  obtain rfl := funext b
  obtain ⟨t,l,a,-⟩ := small_tight_fold G
  obtain ⟨i,j,w,-⟩ := (p.attain g l).mp a
  exact ⟨⟨i,j,w⟩,p.add g (foldPrice.series G)⟩

theorem classify (g : 9 ≤ n) (z : P 0) :
    (∃ (X : Type) (_ : Fintype X) (H : SimpleGraph X),
      H.Connected ∧ DegLE H (limitDegree n) ∧ Tripled n P (foldPrice H)) ↔
    (∃ i > 0, P i) ∧ ∀ i j, P i → P j → P (i+j) := by
  constructor
  · rintro ⟨X,i,H,_,_,a⟩
    exact a.forces g ⟨X,i,H,fun _ => rfl⟩
  rintro ⟨⟨i,t,a⟩,b⟩
  let M : AddSubmonoid ℕ := ⟨⟨{x | P x},fun {x y} => b x y⟩,z⟩
  obtain ⟨V,j,_,G,u,_,_,v,f⟩ := prescribed_folds_high 3 le_rfl M ⟨i,a,t⟩
  obtain ⟨C,r,p⟩ := setup g u
  refine ⟨_,inferInstance,graph C G r,connected g u _ _,degree p.nine v r,p.law ?_⟩
  intro x h
  have e := f x h
  have m : x ∈ M ↔ P x := Iff.rfl
  split_ifs at * <;> first | exact e | tauto

theorem Tripled.realizable (p : Tripled n P f) (g : 9 ≤ n) (z : P 0) (s : f 0 = 0) :
    Swing.Price f ↔ (∃ i > 0, P i) ∧ ∀ i j, P i → P j → P (i+j) := by
  refine ⟨p.forces g,fun h => ?_⟩
  obtain ⟨X,i,H,_,_,a⟩ := (classify g z).mpr h
  refine ⟨X,i,H,fun t => ?_⟩
  rcases eq_zero_or_pos t with rfl|v
  · rw [s,(foldPrice.series H).zero]
  rw [a (slot v),p (slot v)]

end FracDenom.Tripling
