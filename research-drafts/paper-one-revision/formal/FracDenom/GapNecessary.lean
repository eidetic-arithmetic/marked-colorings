/-
The compatibility conditions hold in arbitrary graphs. A positive
tight fold contributes an actual integer count. When the real
interval is a point, take a difference of two consecutive large
multiples of the period.
-/
import FracDenom.GapOrders

open SimpleGraph
namespace FracDenom.Rounded
open Balance

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j : V} {D : Band} {g u m s t : ℕ}

def Shows (G : SimpleGraph V) (i j : V) (D : Band) : Prop :=
  fracChromaticNumber G = 8/3 ∧ ∀ z, Mass G i j (8/3) z ↔
    (D.x:ℝ)/(3*D.q) ≤ z ∧ z ≤ (D.y:ℝ)/(3*D.q)

theorem Shows.fits (h : Shows G i j D) (hm : 0 < m) (f : TightFold G (3*m)) :
    D.fits m := by
  classical
  obtain ⟨n,⟨Ω,e,hn,⟨F⟩⟩,eq⟩ := f
  have hs : 0 < 3*m := by positivity
  have a : Mass G i j (8/3) ((F.joint i j:ℝ)/(3*m:ℕ)) := by
    refine ⟨F.fractional hs,?_,F.fractional_event hs _ _⟩
    rw [F.fractional_weight,hn,eq,h.1,mul_div_cancel_right₀ _ (by positivity)]
  obtain ⟨l,r⟩ := (h.2 _).mp a
  have hq := D.pos
  push_cast at l r
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at l r
  refine ⟨F.joint i j,?_,?_⟩
  · have e : (D.x:ℝ)*m ≤ D.q*F.joint i j := by linarith
    exact_mod_cast e
  have e : (D.q:ℝ)*F.joint i j ≤ D.y*m := by linarith
  exact_mod_cast e

theorem Shows.point (h : Shows G i j D) (hd : tightGcd G = 3*g)
    (hg : 0 < g) (he : D.x = D.y) : D.fits g := by
  let n := priceBound (Fintype.card V) + 1
  have hn : 0 < n := Nat.succ_pos _
  have t : priceBound (Fintype.card V) ≤ 3*(g*n) := by
    rw [← mul_assoc]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left n (by positivity))
  have u : TightFold G (3*(g*n)) := (foldPrice.tight_by_size i t).mpr
    (by rw [hd,← mul_assoc]; exact dvd_mul_right _ _)
  have v : TightFold G (3*(g*n+g)) := by
    apply (foldPrice.tight_by_size i (by omega : priceBound (Fintype.card V) ≤ 3*(g*n+g))).mpr
    rw [hd,← Nat.mul_succ,← mul_assoc]
    exact dvd_mul_right _ _
  exact Band.diff he (h.fits (by positivity) u) (h.fits (by positivity) v)

def Compatible (D : Band) (g u : ℕ) :=
  D.fits (g*u) ∧ (D.x < D.y ∨ D.fits g)

theorem Shows.necessary (h : Shows G i j D) (f : FirstFold G (3*(g*u)))
    (hd : tightGcd G = 3*g) : Compatible D g u := by
  have hg := f.1
  refine ⟨h.fits (by omega) f.2.1,?_⟩
  rcases D.sorted.eq_or_lt with e|e
  · exact Or.inr (h.point hd (by
      by_contra! z
      simp [Nat.eq_zero_of_le_zero z] at hg) e)
  exact Or.inl e

theorem Shows.structure_of_orders (h : Shows G i j D) (f : FirstFold G s) :
    ∃ g u : ℕ, 0 < g ∧ 0 < u ∧ s = 3*(g*u) ∧ tightGcd G = 3*g ∧ Compatible D g u := by
  have d : 3 ∣ tightGcd G := Nat.dvd_setGcd_iff.mpr fun r e => Petal.divides h.1 e
  obtain ⟨g,hg⟩ := d
  obtain ⟨u,hu⟩ := f.2.1.gcd
  rw [hg,mul_assoc] at hu
  subst s
  have v := Nat.pos_of_mul_pos_left f.1
  exact ⟨g,u,Nat.pos_of_mul_pos_right v,Nat.pos_of_mul_pos_left v,
    rfl,hg,h.necessary f hg⟩

end FracDenom.Rounded
