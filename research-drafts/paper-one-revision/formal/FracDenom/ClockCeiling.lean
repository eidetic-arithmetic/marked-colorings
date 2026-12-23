/-
All independent tables at the exact ceiling. Each of the two upper bounds is used only as a necessary condition.
-/
import FracDenom.ClockBand

open Finset SimpleGraph
namespace FracDenom.OddPal
open Swing Interpolation Rings

variable {h a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

open CeilingTests

abbrev quota (h r : ℕ) := roundUp (size h r) (fold h r)

theorem valid (hp : 3 ≤ h) (r : ℕ) : Ratio (size h r) (fold h r) :=
  ⟨fold_pos hp _,by rw [width]; omega,
    Farey.coprime ((mul_comm _ h).trans (excess (by omega) r))⟩

theorem high (hp : 3 ≤ h) (r : ℕ) : period h*fold h r < h*size h r :=
  (excess (by omega : 0 < h) r).symm ▸ Nat.lt_succ_self _

theorem low (hp : 3 ≤ h) (r : ℕ) :
    h*quota h r t = period h*t+1 ↔ ∃ a ≤ r, t = fold h a := by
  rw [on_band hp (valid hp r) (high hp r),in_band (high hp r),excess (by omega),
    Nat.add_sub_cancel_left,one_mul]
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,(fold_strict hp).le_iff_le.mp ha,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨⟨a,rfl⟩,(fold_strict hp).monotone ha⟩

theorem scale_error (hp : 3 ≤ h) (r t : ℕ) :
    fold h r*(h*quota h r t) =
      fold h r*(period h*t)+t+h*residual (size h r) (fold h r) t := by
  rw [mul_left_comm,← remainder (fold_pos hp r),mul_add,← mul_assoc,excess (by omega),
    add_mul,one_mul]
  ring

theorem only (hp : 3 ≤ h) (u : Universal (quota h r) E) (ht : t ∈ E) :
    ∃ a ≤ r, t = fold h a := by
  have ha := necessary (valid hp r) u ht
  have hl := ha.small (valid hp r)
  have hz := Low.Input.pos_fold (t := t)
    ⟨(minimum (valid hp r)).scale,u.bump_price ht⟩
  have hv : residual (size h r) (fold h r) t ≤ r := by
    have he := ((characterize (fold_pos hp r)).mp ha).1
    nth_rw 2 [width] at he
    omega
  have hm : h*residual (size h r) (fold h r) t < fold h r :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) (by unfold fold; omega)
  apply (low hp r).mp
  have hs : period h*t < h*quota h r t := above (valid hp r) (high hp r) hz
  by_contra hn
  have hx := Nat.mul_le_mul_left (fold h r)
    (show period h*t+2 ≤ h*quota h r t by omega)
  rw [mul_add,scale_error hp] at hx
  omega

theorem classify (hp : 3 ≤ h) (r : ℕ) (E : Finset ℕ) :
    Universal (quota h r) E ↔ ∀ t ∈ E, ∃ a ≤ r, t = fold h a :=
  ⟨fun u _ ht => only hp u ht,fun he => independent hp (Price.circle (valid hp r))
    (fun _ hs => above (valid hp r) (high hp r) hs)
    (fun t ht => (low hp r).mpr (he t ht))⟩

theorem sharp (hp : 3 ≤ h) (r : ℕ) :
    ∃ E : Finset ℕ, E.card = r ∧ (∀ t ∈ E, ¬ fold h r ∣ t) ∧
      Universal (quota h r) E ∧ Universal (quota h r) (insert (fold h r) E) := by
  let S := (range r).image (fold h)
  have hs (t : ℕ) (ht : t ∈ S) : ∃ a < r, t = fold h a := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact ⟨a,mem_range.mp ha,rfl⟩
  have hv (t : ℕ) (ht : t ∈ S) : ∃ a ≤ r, t = fold h a := by
    obtain ⟨a,ha,rfl⟩ := hs _ ht
    exact ⟨a,ha.le,rfl⟩
  refine ⟨S,by unfold S; rw [card_image_of_injective _ (fold_strict hp).injective,
    card_range],?_,(classify hp ..).mpr hv,(classify hp ..).mpr ?_⟩
  · intro t ht he
    obtain ⟨a,ha,rfl⟩ := hs _ ht
    exact ((fold_strict hp) ha).not_ge (Nat.le_of_dvd (fold_pos hp _) he)
  intro t ht
  rcases mem_insert.mp ht with rfl|e
  · exact ⟨_,le_rfl,rfl⟩
  exact hv _ e

end FracDenom.OddPal
