/-
Extracting large blocks in a second grading. The first grading
is the right-hand multiplier. The second is the entry at o.
-/
import FracDenom.StretchPack

open Finset
namespace FracDenom.Stretch
open Excess LPBasis

variable {R C : Type} [Fintype C] {A : R → C → ℤ} {b : R → ℤ}
    {z w : C → ℕ} {o : C} {D E B h W P : ℕ}

theorem plus (hz : Point A b D z) (hw : Point A b E w) :
    Point A b (D+E) (z+w) := by
  intro i
  simp only [Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib,hz i,hw i,add_mul]

theorem nil (A : R → C → ℤ) (b : R → ℤ) : Point A b 0 0 := by
  intro i; simp

namespace Pack

def Offers (A : R → C → ℤ) (b : R → ℤ) (o : C) (z : C → ℕ) (f : Fin B → ℕ) :=
  ∀ g ≤ f, ∃ w ≤ z, w o = 0 ∧ Point A b (mass g) w

theorem empty (A : R → C → ℤ) (b : R → ℤ) (o : C) (z : C → ℕ) :
    Offers A b o z (0 : Fin B → ℕ) := by
  intro g hg
  obtain rfl : g = 0 := funext fun i => Nat.eq_zero_of_le_zero (hg i)
  exact ⟨0,fun _ => Nat.zero_le _,rfl,by rw [show mass (0 : Fin B → ℕ) = 0 by simp [mass]]; exact nil A b⟩

theorem Offers.mono {f : Fin B → ℕ} (hf : Offers A b o z f) (hle : z ≤ w) :
    Offers A b o w f := by
  intro g hg
  obtain ⟨y,hy,hc,ha⟩ := hf g hg
  exact ⟨y,hy.trans hle,hc,ha⟩

theorem Offers.add {f : Fin B → ℕ} (hf : Offers A b o z f)
    (i : Fin B) (hw : Point A b (unit i) w) (hc : w o = 0) :
    Offers A b o (z+w) (put f i 1) := by
  intro g hg
  by_cases he : g ≤ f
  · exact hf.mono (fun _ => Nat.le_add_right .. : z ≤ z+w) _ he
  have hi : ∀ x, x ≠ i → g x ≤ f x := fun x h => by simpa [at_other _ h] using hg x
  have hl : g i = f i + 1 := by
    have hu := hg i
    rw [at_self] at hu
    by_contra! hh
    apply he
    intro x
    by_cases h : x = i
    · subst x; exact Nat.le_of_lt_succ (lt_of_le_of_ne hu hh)
    exact hi _ h
  let m (x) := if x = i then f i else g x
  have hm : m ≤ f := by
    intro x
    unfold m; split
    · subst x; exact le_rfl
    exact hi _ ‹_›
  have hd : g = put m i 1 := by
    funext x
    by_cases h : x = i
    · simp [h,hl,m]
    simp [at_other _ h,m,h]
  obtain ⟨y,hy,hz,he⟩ := hf _ hm
  refine ⟨y+w,add_le_add_left hy _,by simp [hc,hz],?_⟩
  rw [hd,put_mass,mul_one]; exact plus he hw

variable [Fintype R]

theorem stock (hA : ∀ i j, A i j ^ 2 ≤ 1) (hh : 0 < h)
    (hr : Fintype.card R ≤ h) (hw : Fintype.card C ≤ W) (o : C) (hz : Point A b D z) :
    ∃ f : Fin (rayBound h) → ℕ, Offers A b o z f ∧
      D ≤ mass f + rayBound h * z o + W * rayBound h := by
  let B := rayBound h
  have : Nonempty C := ⟨o⟩
  induction D using Nat.strong_induction_on generalizing z with
  | ind D ih =>
    by_cases he : D ≤ W * rayBound h
    · exact ⟨0,empty A b o z,he.trans (Nat.le_add_left ..)⟩
    obtain ⟨j,v,hj,hb,hl,hv,ha,ht⟩ :=
      Excess.split hA hh hr hz (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) (not_le.mp he))
    obtain ⟨f,hf,hu⟩ := ih _ (by omega) ht
    have hn := hv o
    rw [Pi.sub_apply,Nat.mul_sub] at hu
    have hm := Nat.mul_le_mul_left (rayBound h) hn
    by_cases hc : v o = 0
    · let i : Fin B := ⟨j-1,by unfold B; omega⟩
      have hx : unit i = j := by simp [i,unit, Nat.sub_add_cancel hj]
      refine ⟨put f i 1,?_,by rw [put_mass,mul_one,hx]; rw [hc,mul_zero] at hu; omega⟩
      have h' := hf.add i (w := v) (by rw [hx]; exact ha) hc
      rwa [tsub_add_cancel_of_le hv] at h'
    have hj' := hb.trans (Nat.le_mul_of_pos_right (rayBound h) (Nat.pos_of_ne_zero hc))
    exact ⟨f,hf.mono (fun _ => Nat.sub_le ..),by omega⟩

theorem block (hA : ∀ i j, A i j ^ 2 ≤ 1) (hh : 0 < h)
    (hr : Fintype.card R ≤ h) (hw : Fintype.card C ≤ W)
    (hp : 0 < P) (hd : ∀ i : Fin (rayBound h), unit i ∣ P)
    (hz : Point A b D z)
    (ht : P + rayBound h ^ 3 + rayBound h * z o + W * rayBound h ≤ D) :
    ∃ w ≤ z, w o = 0 ∧ Point A b P w := by
  obtain ⟨f,hf,hu⟩ := stock hA hh hr hw o hz
  obtain ⟨g,hg,he⟩ := pieces hp hd (c := f) (by omega)
  rw [← he]; exact hf _ hg

end Pack
end FracDenom.Stretch
