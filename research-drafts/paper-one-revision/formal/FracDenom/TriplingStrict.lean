/-
The same order cost when the price stays strictly above the missed line at every fold.
-/
import FracDenom.TriplingPeriodic

open Finset SimpleGraph
namespace FracDenom.Tripling


open Base3 Higher Levels
open Doubling (fee StrictAt allowance)
open scoped Classical
variable {n k m t d q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {C : Finset (Fin n)} {r : V} {P : ℕ → Prop} {f : ℕ → ℕ}

theorem Setup.above [Fintype V] (p : Setup C G r) (h : StrictAt 3 L G) :
    Above n (foldPrice (graph C G r)) :=
  fun _ _ a => Nat.lt_of_not_ge fun b => h.1 _ a.pos ((p.transfer a).mp (foldPrice.le.mp b))

theorem Setup.miss [Fintype V] (p : Setup C G r) (h : StrictAt 3 L G) :
    Miss n L (foldPrice (graph C G r)) :=
  fun _ _ a b => le_antisymm (p.up a (h.2 _ a.pos b)).bound (p.above h a)

theorem strict (g : 9 ≤ n) (h : 0 < L) :
    ∃ (X : Type) (_ : Fintype X) (H : SimpleGraph X),
      H.Connected ∧ DegLE H (limitDegree n) ∧ Above n (foldPrice H) ∧
      Miss n L (foldPrice H) ∧ (Fintype.card X : ℝ) ≤ (coefficient n : ℝ) * forcingSize L := by
  obtain ⟨V,j,G,u,v,a,m⟩ := Doubling.strict_graph (le_refl 3) h
  obtain ⟨C,r,p⟩ := setup g u
  exact ⟨_,inferInstance,graph C G r,connected g u _ _,degree p.nine v r,p.above a,
    p.miss a,scale p.nine m⟩

variable [Fintype V] [DecidableEq V]

theorem Above.rate (p : Above n (foldPrice G)) (g : 9 ≤ n) :
    (n:ℝ) < 3 * fracChromaticNumber G := by
  obtain ⟨t,h,a,-⟩ := small_tight_fold G
  have i := slot h
  have l : n*t < 3*foldPrice G t := by have := p i; have := i.scale g; omega
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ t)
  rw [mul_assoc,← foldPrice.tight_iff.mp a]
  exact_mod_cast l

theorem Miss.rate (p : Miss n L (foldPrice G)) (g : 9 ≤ n) (h : 0 < L) :
    3 * fracChromaticNumber G ≤ n + 1/(L:ℝ) := by
  have a := foldPrice.lower G (3*L)
  rw [p.top g h] at a
  push_cast at a
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ))
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem Above.den (p : Above n (foldPrice G)) (g : 9 ≤ n) (h : 0 < L)
    (w : Miss n L (foldPrice G)) {i : ℤ} (a : 0 < d)
    (e : fracChromaticNumber G = i / d) : L ≤ d := by
  have s := denom_ge (b:=n) (ε:=1/(L:ℝ)) (x:=3*fracChromaticNumber G) (p:=3*i)
    (by exact_mod_cast p.rate g) (by exact_mod_cast w.rate g h) a
    (by rw [e,mul_div_assoc']; push_cast; rfl)
  rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity : 0 < (L:ℝ))] at s
  exact_mod_cast s

theorem Above.integral_den (p : Above n (foldPrice G)) (g : 9 ≤ n) (h : 0 < L)
    (w : Miss n L (foldPrice G)) (l : 3 ∣ n) {i : ℤ} (a : 0 < d)
    (e : fracChromaticNumber G = i / d) : 3*L ≤ d := by
  obtain ⟨c,rfl⟩ := l
  have u := p.rate g
  have v := w.rate g h
  push_cast at u v
  have z : fracChromaticNumber G ≤ (c:ℝ) + 1/((3*L:ℕ):ℝ) := by
    push_cast
    rw [show 1 / (3*(L:ℝ)) = 1/(L:ℝ)/3 by ring]
    linarith
  have s := denom_ge (b:=c) (ε:=1/((3*L:ℕ):ℝ)) (x:=fracChromaticNumber G)
    (by push_cast; linarith) (by exact_mod_cast z) a e
  rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity : 0 < ((3*L:ℕ):ℝ))] at s
  exact_mod_cast s

end FracDenom.Tripling
