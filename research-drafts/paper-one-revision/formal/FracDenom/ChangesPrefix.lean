/-
Every finite initial block can be followed by prescribed
rational limiting increases. After the block both costs
may equal the respective rounded down multiples.
-/
import FracDenom.ChangesRates

open SimpleGraph
namespace FracDenom.Changes

variable {p q u v L s : ℕ} {a b : ℕ → ℕ}

def after (L q u : ℕ) (a : ℕ → ℕ) (s : ℕ) :=
  if s ≤ L then a s else u*s/q

def step (L q : ℕ) := q*(L+1)

theorem step_large (hq : 0 < q) : L < step L q :=
  Nat.le_mul_of_pos_left _ hq

theorem fraction (hq : 0 < q) (L u : ℕ) (a : ℕ → ℕ) :
    after L q u a (step L q) = u*(L+1) := by
  rw [after,ite_eq_right (step_large hq).not_ge,step,mul_left_comm,Nat.mul_div_cancel_left _ hq]

theorem after_shift (hq : 0 < q) (u : ℕ) (a : ℕ → ℕ) (hs : step L q ≤ s) :
    after L q u a (s+step L q) = after L q u a s + after L q u a (step L q) := by
  have he := (step_large hq).trans_le hs
  rw [fraction hq,after,ite_eq_right (by omega),after,ite_eq_right he.not_ge,
    Nat.mul_add,step,mul_left_comm u q,Nat.add_mul_div_left _ _ hq]

theorem after_cap (hq : 0 < q) (hu : u+v ≤ q) (s : ℕ) : u*s/q + v*s/q ≤ s := by
  apply le_of_mul_le_mul_left _ hq
  rw [Nat.mul_add]
  have he := Nat.mul_le_mul_right s hu
  rw [Nat.add_mul] at he
  exact (add_le_add (Nat.mul_div_le ..) (Nat.mul_div_le ..)).trans he

theorem initial (h : ∀ s ≤ L, a s + b s ≤ s) (hq : 0 < q) (hu : u+v ≤ q) :
    Schedule (step L q) (after L q u a) (after L q v b) := by
  refine ⟨Nat.mul_pos hq (Nat.succ_pos _),?_,fun _ => after_shift hq _ _,fun _ => after_shift hq _ _⟩
  intro s
  by_cases hs : s ≤ L
  · simpa [after,hs] using h s hs
  simpa [after,hs] using after_cap hq hu s

theorem after_ratio (hq : 0 < q) (L u : ℕ) (a : ℕ → ℕ) :
    (after L q u a (step L q) : ℝ)/step L q = (u:ℝ)/q := by
  rw [fraction hq,step,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity : ((L+1:ℕ):ℝ) ≠ 0)]

theorem prescribe (h : ∀ s ≤ L, a s + b s ≤ s) (hq : 0 < q) (hu : u+v ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Exact (step L q) (after L q u a) (after L q v b) G x y ∧
      fracChromaticNumber (G ⊔ edge x y) = fracChromaticNumber G + (u:ℝ)/q ∧
      fracChromaticNumber (identify G x y) = fracChromaticNumber G + (v:ℝ)/q := by
  classical
  obtain ⟨V,i,G,x,y,he⟩ := (initial h hq hu).build
  refine ⟨_,i,inferInstance,_,_,_,he,?_⟩
  simpa only [after_ratio hq] using he.pair.gains he.schedule

end FracDenom.Changes
