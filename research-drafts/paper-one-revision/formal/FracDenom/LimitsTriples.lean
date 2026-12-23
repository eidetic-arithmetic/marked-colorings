/-
Every rational rate compatible with a prefix of missed triples is attained.
-/
import FracDenom.LimitsSupremum
import FracDenom.TriplingStrict

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings (roundUp rounded)

variable {n k d : ℕ}
open Tripling (Slot cost Miss Above)


def misses (n t : ℕ) :=
  if t = 0 then 0 else cost n ((t+2)/3) t + 1

theorem miss_value (n : ℕ) (e : Slot k t) : misses n t = cost n k t + 1 := by
  unfold Slot at e
  rw [misses,ite_eq_right (by omega : t ≠ 0),show (t+2)/3 = k by omega]

theorem miss_top (g : 9 ≤ n) (h : 0 < k) : misses n (3*k) = n*k+1 := by
  rw [miss_value n (Tripling.top h),Tripling.full g]

theorem miss_floor (g : 9 ≤ n) (h : 0 < t) : n*t+3 ≤ 3*misses n t := by
  have a := Tripling.slot h
  rw [miss_value n a,mul_add,a.scale g]
  omega

theorem prescribes (hf : Price f) :
    (misses n ≤ f ∧ ∀ t ≤ 3*L, f t = misses n t) ↔ Above n f ∧ Miss n L f := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨fun k t j => ?_,fun k t j u => ?_⟩
    · exact (miss_value n j).symm.trans_le (h t)
    · exact (e t (j.2.1.trans (Nat.mul_le_mul_left _ u))).trans (miss_value n j)
  rintro ⟨h,e⟩
  constructor
  · intro s
    rcases eq_zero_or_pos s with rfl|hs
    · simp [misses]
    rw [miss_value n (Tripling.slot hs)]
    exact h (Tripling.slot hs)
  intro s hl
  rcases eq_zero_or_pos s with rfl|hs
  · simp [misses,(series hf).zero]
  rw [miss_value n (Tripling.slot hs),e (Tripling.slot hs) (by omega)]

theorem local_misses (g : 9 ≤ n) : LocalPrice (misses n) := by
  intro L
  obtain ⟨V,i,G,-,-,a,e,-⟩ := Tripling.strict g (Nat.succ_pos L)
  have hg : Price (foldPrice G) := ⟨_,i,_,fun _ => rfl⟩
  exact ⟨_,hg,fun t ht => ((prescribes hg).mpr ⟨a,e⟩).2 t (by omega)⟩

theorem miss_below (g : 9 ≤ n) : Floor (misses n) a b ↔ 3*a ≤ n*b := by
  constructor
  · intro e
    by_contra! v
    have y := e (3*(b+1))
    rw [miss_top g (Nat.succ_pos _),← mul_assoc,mul_comm a,mul_add b,mul_one,
      ← mul_assoc b,mul_comm b n] at y
    change 3*a*(b+1) ≤ n*b*(b+1) + b at y
    have k := Nat.mul_le_mul_right (b+1) (show n*b+1 ≤ 3*a from v)
    rw [add_mul,one_mul] at k
    omega
  intro h s
  rcases eq_zero_or_pos s with rfl|hs
  · simp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  calc
    _ = 3*a*s := (mul_assoc ..).symm
    _ ≤ n*b*s := Nat.mul_le_mul_right _ h
    _ = b*(n*s) := by ring
    _ ≤ b*(3*misses n s) := Nat.mul_le_mul_left _
      ((Nat.le_add_right ..).trans (miss_floor g hs))
    _ = _ := mul_left_comm ..

theorem no_misses (g : 9 ≤ n) : ¬∃ q, Best (misses n) q := by
  rintro ⟨q,h,e⟩
  have i := (miss_below (a := misses n q) (b := q) g).mp e
  have := miss_floor g h
  omega

theorem miss_caps (g : 9 ≤ n) (h : 0 < L) :
    Fits (misses n) (3*L) a b ↔ a*(3*L) ≤ b*(n*L+1) := by
  refine ⟨fun e => by rw [← miss_top g h]; exact e _ (by omega) le_rfl,?_⟩
  intro l t ht hu
  suffices a*t*(3*L) ≤ b*misses n t*(3*L) from
    Nat.le_of_mul_le_mul_right this (by omega)
  calc
    _ = a*(3*L)*t := by ring
    _ ≤ b*(n*L+1)*t := Nat.mul_le_mul_right _ l
    _ = b*(L*(n*t)+t) := by ring
    _ ≤ b*(L*(n*t)+3*L) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)
    _ = b*(L*(n*t+3)) := by ring
    _ ≤ b*(L*(3*misses n t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (miss_floor g ht))
    _ = _ := by ring

theorem interval (g : 9 ≤ n) (h : 0 < L) :
    (∃ f, Price f ∧ Above n f ∧ Miss n L f ∧ Rate f a b) ↔
    0 < b ∧ n*b < 3*a ∧ a*(3*L) ≤ b*(n*L+1) := by
  rw [← miss_caps g h,← (not_le (a := 3*a) (b := n*b)),← miss_below g,← range_iff (local_misses g) (no_misses g)]
  constructor
  · rintro ⟨f,hf,A,M,r⟩
    obtain ⟨x,y⟩ := (prescribes hf).mpr ⟨A,M⟩
    exact ⟨f,hf,x,y,r⟩
  rintro ⟨f,w⟩
  obtain ⟨A,M⟩ := (prescribes w.price).mp ⟨w.above,w.initial⟩
  exact ⟨f,w.price,A,M,w.rate⟩

theorem real_rate {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hb : 0 < b) :
    Rate (foldPrice G) a b ↔ fracChromaticNumber G = (a:ℝ)/b := by
  constructor
  · intro r
    obtain ⟨t,ht,z⟩ := r.touch
    obtain ⟨s,hs,k,-⟩ := small_tight_fold G
    apply le_antisymm
    · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < t)
      refine (foldPrice.lower G t).trans ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ) < b),mul_comm]
      exact_mod_cast z.ge
    · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < s)
      rw [← foldPrice.tight_iff.mp k,div_mul_eq_mul_div,div_le_iff₀
        (by positivity : (0:ℝ) < b),mul_comm _ (b:ℝ)]
      exact_mod_cast r.floor s
  intro e
  obtain ⟨s,hs,k,-⟩ := small_tight_fold G
  refine ⟨hb,fun i => ?_,s,hs,?_⟩
  · have v := foldPrice.lower G i
    rw [e,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < b),mul_comm _ (b:ℝ)] at v
    exact_mod_cast v
  have v := (foldPrice.tight_iff.mp k).symm
  rw [e,div_mul_eq_mul_div,div_eq_iff (by positivity : (b:ℝ) ≠ 0),mul_comm _ (b:ℝ)] at v
  exact_mod_cast v

end FracDenom.Limits
