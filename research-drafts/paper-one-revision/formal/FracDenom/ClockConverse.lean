/-
Coordinate readouts attain the palettes and all the nearly full transversals. Dropping the extra factor preserves rigidity.
-/
import FracDenom.ClockProjection

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h : ℕ} {I : Type} {D : I → ℕ} {k l : I} {i j : Site h}
variable {R S : Series h D} {A : Extra h → Tuples h D → Prop} {C : Site h → Extra h}
variable {x : Option I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

def readout (h : ℕ) (D : I → ℕ) (k : I) : Fold (graph h D) (Name h (D k)) (fold h (D k)) :=
  ⟨fun X => (X.2 k).val,fun X => (X.2 k).property,fun _ _ v => v.2.2 k⟩

theorem transversal_iff [Fintype I] (hp : 3 ≤ h) :
    Transversal A ↔ ∃ k, ∃ x : Name h (D k), ∀ y X, A y X ↔ x ∈ (X k).val := by
  classical
  refine ⟨Transversal.star,?_⟩
  rintro ⟨k,x,hx⟩
  rw [show A = fun _ X => x ∈ (X k).val from funext fun y => funext fun X => propext (hx y X)]
  exact meeting hp (readout h D k) (ZMod.card _) x

theorem palette_iff [Fintype I] (hp : 3 ≤ h) (D : I → ℕ) (b : ℕ) :
    HasFold (graph h D) (fold h b) (size h b) ↔ ∃ k, D k = b := by
  classical
  constructor
  · rintro ⟨Ω,i,he,⟨F⟩⟩
    obtain ⟨k,hk,_⟩ := projection hp F he
    exact ⟨k,hk⟩
  rintro ⟨k,rfl⟩
  exact ⟨Name h (D k),inferInstance,ZMod.card _,⟨readout h D k⟩⟩

theorem bare_iff [Fintype I] (hp : 3 ≤ h) (B : Tuples h D → Prop) :
    ((∀ ⦃X Y⦄, Apart X Y → B X → ¬B Y) ∧
      ∀ R : Series h D, Legal R → h ≤ (track (fun i => B (row R i))).card + 1) ↔
    ∃ k, ∃ x : Name h (D k), ∀ X, B X ↔ x ∈ (X k).val := by
  constructor
  · rintro ⟨hs,ht⟩
    have hv : Transversal (fun (_ : Extra h) (X : Tuples h D) => B X) :=
      ⟨hp,fun _ _ _ _ _ he => hs he,fun _ R _ hr => ht R hr⟩
    obtain ⟨k,x,hx⟩ := hv.star
    exact ⟨k,x,hx 0⟩
  rintro ⟨k,x,hx⟩
  refine ⟨fun X Y e hx' hy => Finset.disjoint_left.mp (e k) ((hx X).mp hx') ((hx Y).mp hy),?_⟩
  have hv : Transversal (fun (_ : Extra h) (X : Tuples h D) => B X) :=
    (transversal_iff hp).mpr ⟨k,x,fun _ => hx⟩
  exact fun _ hr => hv.many (smaller_maps hp 0) hr

theorem bare_projection [Fintype I] (hp : 3 ≤ h) (F : Tuples h D → ListAt h b)
    (hv : ∀ ⦃X Y⦄, Apart X Y → Disjoint (F X).val (F Y).val) :
    ∃ k, D k = b ∧ ∃ e : Name h b ≃ Name h (D k), ∀ o X, o ∈ (F X).val ↔ e o ∈ (X k).val := by
  let G : Fold (graph h D) (Name h b) (fold h b) :=
    ⟨fun X => (F X.2).val,fun X => (F X.2).property,fun _ _ v => hv v.2.2⟩
  obtain ⟨k,hk,e,he⟩ := projection hp G (ZMod.card _)
  exact ⟨k,hk,e,fun o => he o 0⟩

end FracDenom.OddPal
