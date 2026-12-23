/-
A single coordinate in a box. Independent copies of the
one-dimensional construction give both ends of an interval.
-/
import FracDenom.DialsGraph

open Finset
namespace FracDenom.Tray
open Branch Base3 Dials

variable {u v w m n s z : ℕ}

def segment (v u w : ℕ) : Guard.Table := fun s z =>
  ∃ t, v*t = s ∧ u*t ≤ z ∧ z ≤ w*t

variable (K : Code 6 (ray u v)) (L : Code 6 (ray w v))

abbrev Both := Option (K.X ⊕ L.X)

def left (i : K.X) : Both K L := some (.inl i)
def right (i : L.X) : Both K L := some (.inr i)

abbrev bit {X : Type} (b : X) : Test X := fun a => a b = true

def between : Rule (Both K L) := fun _ σ =>
  K.book.Good (restrictTo (left K L) σ) ∧ L.book.Good (restrictTo (right K L) σ) ∧
    tally σ (bit (left K L K.output)) ≤ tally σ (bit none) ∧
    tally σ (bit none) ≤ tally σ (bit (right K L L.output))

theorem compile_between :
    Compiles 6 (K.cost + (L.cost + (budget 6 + budget 6))) (between K L) := by
  have hh (b : Both K L) : Local 6 (bit b) := (variable_bit _ _).small (by decide)
  exact (K.rule.pull (left K L)).both ((L.rule.pull (right K L)).both
    (((hh none).ge (hh _)).both ((hh _).ge (hh none))))

theorem between_table (hv : 0 < v) (hw : w ≤ v) :
    Guard.entry (between K L) none = segment v u w := by
  ext s z
  constructor
  · rintro ⟨σ,⟨a,b,c,d⟩,rfl⟩
    obtain ⟨t,h₁,h₂⟩ := K.sample.mpr ⟨_,a,rfl⟩
    obtain ⟨p,h₃,h₄⟩ := L.sample.mpr ⟨_,b,rfl⟩
    obtain rfl := Nat.eq_of_mul_eq_mul_left hv (h₃.trans h₁.symm)
    have he : tally σ (bit none) = (univ.filter fun i => σ i none = true).card :=
      Guard.tally_eq _ _
    rw [← he]
    exact ⟨_,h₁,h₂.trans_le c,d.trans_eq h₄.symm⟩
  · rintro ⟨t,rfl,ha,hb⟩
    obtain ⟨σ,hσ,hx⟩ := K.sample.mp ⟨t,rfl,rfl⟩
    obtain ⟨τ,hτ,hy⟩ := L.sample.mp ⟨t,rfl,rfl⟩
    let η (i : Fin (v*t)) (b : Both K L) :=
      Option.elim b (decide (i.val < z)) (Sum.elim (σ i) (τ i))
    have hh : (univ.filter fun i => η i none = true).card = z := by
      have hz := hb.trans (Nat.mul_le_mul_right t hw)
      simpa [η,Option.elim,min_eq_right hz] using Guard.prefix_count (v*t) z
    have he : tally η (bit none) = z := (Guard.tally_eq η (bit none)).trans hh
    exact ⟨η,⟨hσ,hτ,hx.trans_le (ha.trans_eq he.symm),he.trans_le (hb.trans_eq hy.symm)⟩,hh⟩

theorem interval (hv : 0 < v) (hu : u ≤ v) (hw : w ≤ v)
    (he : m*m = n+1) (hc : 24*forcingSize v ≤ (↑(n+1:ℕ):ℝ)) :
    ∃ B : Code 6 (segment v u w), B.bits ≤ 67*m ∧ B.cost ≤ 38000*(n+1) := by
  obtain ⟨-,A,ha,h₁⟩ := encode hu hv he hc
  obtain ⟨-,B,hb,h₂⟩ := encode hw hv he hc
  obtain ⟨D,hd,ht⟩ := Code.of_rule (compile_between A B) none (between_table A B hv hw)
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at he
  unfold Both at hd
  rw [Fintype.card_option,Fintype.card_sum] at hd
  unfold Code.bits at ha hb
  rw [show budget 6 = 385 by decide] at ht
  exact ⟨D,by omega,ht.trans (by omega)⟩

end FracDenom.Tray
