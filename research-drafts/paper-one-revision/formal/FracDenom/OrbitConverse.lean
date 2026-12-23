/-
Coordinate readouts attain the palettes and all the nearly full transversals. Dropping the extra factor preserves rigidity.
-/
import FracDenom.OrbitProjection

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

def readout (p : Band) (D : I → ℕ) (k : I) : Fold (graph p D) (Name p (D k)) (fold p (D k)) :=
  ⟨fun X => (X.2 k).val,fun X => (X.2 k).property,fun _ _ v => v.2.2 k⟩

theorem transversal_iff [Fintype I] (hp : 2 ≤ p.h) :
    Transversal A ↔ (∃ w, ∀ y X, A y X ↔ w ∈ Rings.arc p.m y) ∨
    ∃ k, ∃ x : Name p (D k), ∀ y X, A y X ↔ x ∈ (X k).val := by
  classical
  refine ⟨Transversal.star,?_⟩
  rintro (⟨w,hw⟩|⟨k,x,hx⟩)
  · rw [show A = fun y _ => w ∈ Rings.arc p.m y from
      funext fun y => funext fun X => propext (hw y X)]
    refine ⟨hp,fun _ _ _ _ h _ hv => Finset.disjoint_left.mp
      (Rings.disjoint_of_adj h) hv,?_⟩
    intro C R hc _
    have he : traceOf (fun y (_ : Tuples p D) => w ∈ Rings.arc p.m y) C R =
        hits (fun _ => windows w) C := by ext; rw [trace_mem,sees,window]
    rw [he]
    exact (star_rows w).2 _ hc
  rw [show A = fun _ X => x ∈ (X k).val from funext fun y => funext fun X => propext (hx y X)]
  exact meeting hp (readout p D k) (ZMod.card _) x

theorem palette_iff [Fintype I] (p : Band) (D : I → ℕ) (b : ℕ) :
    HasFold (graph p D) (fold p b) (size p b) ↔ b = 0 ∨ ∃ k, D k = b := by
  classical
  constructor
  · rintro ⟨Ω,i,he,⟨F⟩⟩
    exact (projection F he).imp And.left fun ⟨k,hk,_⟩ => ⟨k,hk⟩
  rintro (rfl|⟨k,rfl⟩)
  · rw [fold,size,Nat.mul_zero,Nat.mul_zero,add_zero,add_zero]
    exact ⟨Color p,inferInstance,ZMod.card _,⟨⟨fun X => Rings.arc p.m X.1,
      fun _ => Rings.arc_card p.right.lt.le _,fun _ _ e => Rings.disjoint_of_adj e.2.1⟩⟩⟩
  exact ⟨Name p (D k),inferInstance,ZMod.card _,⟨readout p D k⟩⟩

theorem bare_iff [Fintype I] (hp : 2 ≤ p.h) (B : Tuples p D → Prop) :
    ((∀ ⦃X Y⦄, Apart X Y → B X → ¬B Y) ∧
      ∀ R : Series p D, Legal R → p.h ≤ (track (fun i => B (row R i))).card + 1) ↔
    ∃ k, ∃ x : Name p (D k), ∀ X, B X ↔ x ∈ (X k).val := by
  constructor
  · rintro ⟨hs,ht⟩
    have hv : Transversal (fun (_ : Extra p) (X : Tuples p D) => B X) :=
      ⟨hp,fun _ _ _ _ _ he => hs he,fun _ R _ hr => ht R hr⟩
    rcases hv.star with ⟨w,hw⟩|⟨k,x,hx⟩
    · let X := row (initial p D 0) 0
      have hz := (hw w X).mpr (Rings.self_mem p.right.den _)
      exact (front_full (w+1) (by rw [add_sub_cancel_right]; exact (hw _ X).mp hz)).elim
    exact ⟨k,x,hx 0⟩
  rintro ⟨k,x,hx⟩
  refine ⟨fun X Y e hx' hy => Finset.disjoint_left.mp (e k) ((hx X).mp hx') ((hx Y).mp hy),?_⟩
  have hv : Transversal (fun (_ : Extra p) (X : Tuples p D) => B X) :=
    (transversal_iff hp).mpr (Or.inr ⟨k,x,fun _ => hx⟩)
  exact fun _ hr => hv.many (pivot_maps p 0) hr

theorem bare_projection [Fintype I] (F : Tuples p D → ListAt p b)
    (hv : ∀ ⦃X Y⦄, Apart X Y → Disjoint (F X).val (F Y).val) :
    ∃ k, D k = b ∧ ∃ e : Name p b ≃ Name p (D k), ∀ o X, o ∈ (F X).val ↔ e o ∈ (X k).val := by
  let G : Fold (graph p D) (Name p b) (fold p b) :=
    ⟨fun X => (F X.2).val,fun X => (F X.2).property,fun _ _ v => hv v.2.2⟩
  obtain ⟨k,hk,e,he⟩ := identifies G (ZMod.card _) (fun _ => rfl)
  exact ⟨k,hk,e,fun o => he o 0⟩

end FracDenom.Orbit
