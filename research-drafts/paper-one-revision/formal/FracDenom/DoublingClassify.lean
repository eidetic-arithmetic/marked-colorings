/-
The paired drops are exactly the nonzero additive monoids, already at bounded degree.
-/
import FracDenom.DoublingLaw

open Finset SimpleGraph
namespace FracDenom.Doubling

open Base3 Higher Levels
variable {c b k t s q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

open scoped Classical
variable {P : ℕ → Prop} {f : ℕ → ℕ}

theorem Paired.forces (a : Paired c P f) (hc : 3 ≤ c) (h : Swing.Price f) :
    (∃ i > 0, P i) ∧ ∀ i j, P i → P j → P (i+j) := by
  obtain ⟨V,d,G,b⟩ := h
  obtain rfl := funext b
  have p := foldPrice.series G
  obtain ⟨m,n⟩ := a.original hc p.zero
  obtain ⟨i,g,v⟩ := touch_of_bound ⟨V,d,G,fun _ => rfl⟩ m n
  obtain ⟨u,j,k,-⟩ := (a.tight hc g).mp v
  refine ⟨⟨u,j,k⟩,?_⟩
  intro x y e w
  rcases eq_zero_or_pos x with rfl|hx
  · simpa using w
  rcases eq_zero_or_pos y with rfl|hy
  · simpa using e
  have b := p.add (2*x) (2*y)
  rw [(a.zero hx).mpr e,(a.zero hy).mpr w,← mul_add,← mul_add,← mul_add] at b
  exact (a.zero (by omega : 0 < x+y)).mp (le_antisymm b (m _))

theorem Paired.rate [Fintype V] [DecidableEq V] (a : Paired c P (foldPrice G))
    (hc : 3 ≤ c) : fracChromaticNumber G = c := by
  obtain ⟨m,n⟩ := a.original hc (foldPrice.series G).zero
  obtain ⟨i,g,v⟩ := touch_of_bound ⟨V,inferInstance,G,fun _ => rfl⟩ m n
  obtain ⟨t,e,w,-⟩ := small_tight_fold G
  apply le_antisymm
  · have b := foldPrice.lower G i
    rw [v,Nat.cast_mul] at b
    exact le_of_mul_le_mul_right b (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < t)
  rw [← foldPrice.tight_iff.mp w]
  exact_mod_cast m t

theorem classify (hc : 3 ≤ c) (p : P 0) :
    (∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U),
      DegLE H (limitDegree c) ∧ Paired c P (foldPrice H)) ↔
    (∃ i > 0, P i) ∧ ∀ i j, P i → P j → P (i+j) := by
  constructor
  · rintro ⟨U,d,H,_,a⟩
    exact a.forces hc ⟨U,d,H,fun _ => rfl⟩
  rintro ⟨⟨i,g,v⟩,j⟩
  let M : AddSubmonoid ℕ := ⟨⟨{a | P a},fun {a b} => j a b⟩,p⟩
  obtain ⟨U,d,_,H,w,_,_,e,a⟩ := prescribed_folds_high (2*c-3) (by omega) M ⟨i,v,g⟩
  refine ⟨_,inferInstance,graph hc H,degree hc e,make hc w ?_⟩
  intro x y
  have t := a x y
  have h : x ∈ M ↔ P x := Iff.rfl
  split_ifs at * <;> first | exact t | tauto

end FracDenom.Doubling
