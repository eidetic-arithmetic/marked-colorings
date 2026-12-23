/-
A pair at a rational slope. Separate the two facts about minimum
palettes from the stronger ability to prescribe at the next price.
-/
import FracDenom.JointMass
import FracDenom.CircleMonoid

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V W Ω : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    {p k u v s n z L : ℕ}

def cost (p k v s : ℕ) := roundUp p k s + if k ∣ s ∧ ¬ v ∣ s then 1 else 0

def markedCost (p k u v s z : ℕ) :=
  roundUp p k s + if k ∣ s ∧ z*v ≠ u*s then 1 else 0

structure Charges (p k u v : ℕ) (G : SimpleGraph V) (x y : V) : Prop where
  price : ∀ s, foldPrice G s = cost p k v s
  count : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {t : ℕ},
    ∀ f : Fold G Ω (k*t), Fintype.card Ω = p*t → f.joint x y * v = u * (k*t)

structure Band (p k u v L : ℕ) [DecidableEq V] (G : SimpleGraph V) (x y : V) : Prop
    extends Charges p k u v G x y where
  tight : ∀ f : FracColoring G, f.weight = (p:ℝ)/k → ∀ a, f.TightAt a
  free : ∀ s, 0 < s → s ≤ k*L → ∀ z, z ≤ s → pairCount G x y s (extra p k s) z

theorem cost_bounds (p k v s : ℕ) :
    roundUp p k s ≤ cost p k v s ∧ cost p k v s ≤ extra p k s := by
  unfold cost extra
  split_ifs <;> simp_all

namespace Charges

variable (e : Charges p k u v G x y)
include e

omit [Fintype V] in
theorem floor (h : HasFold G s n) : roundUp p k s ≤ n :=
  (cost_bounds p k v s).1.trans ((e.price s).symm.trans_le h.bound)

theorem next (s : ℕ) : HasFold G s (extra p k s) :=
  foldPrice.le.mp ((e.price s).trans_le (cost_bounds p k v s).2)

theorem prescribed (hk : 0 < k) (hv : 0 < v) (hr : u.Coprime v) (hd : k ∣ s) :
    pairCount G x y s (roundUp p k s) z ↔ z*v = u*s := by
  obtain ⟨t,rfl⟩ := hd
  rw [rounded_mul hk]
  constructor
  · rintro ⟨Ω,i,j,f,hn,he⟩
    rw [← show f.joint x y = z from he ()]
    exact e.count f hn
  · intro he
    have hdiv : v ∣ k*t := hr.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
    have h : HasFold G (k*t) (p*t) := by
      rw [← foldPrice.le,e.price,cost,rounded_mul hk]
      simp [hdiv]
    obtain ⟨Ω,i,hn,⟨f⟩⟩ := h
    classical
    refine ⟨Ω,i,inferInstance,f,hn,fun _ => ?_⟩
    exact Nat.eq_of_mul_eq_mul_right hv ((e.count f hn).trans he.symm)

variable [DecidableEq V]

theorem chi (hk : 0 < k) (hv : 0 < v) : fracChromaticNumber G = (p:ℝ)/k := by
  apply le_antisymm
  · have h : HasFold G (k*v) (p*v) := by
      rw [← foldPrice.le,e.price,cost,rounded_mul hk]
      simp
    apply (h.ratio (Nat.mul_pos hk hv)).trans_eq
    push_cast
    field_simp
  · obtain ⟨q,hq,⟨n,hn,he⟩,-⟩ := small_tight_fold G
    have hi : (p:ℝ)*q ≤ (k:ℝ)*n := by exact_mod_cast (rounded hk).mp (e.floor hn)
    rw [he,← mul_assoc] at hi
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact le_of_mul_le_mul_right hi (by positivity)

end Charges

namespace Band

variable [DecidableEq V] (e : Band p k u v L G x y)
include e

theorem mass (hk : 0 < k) (hv : 0 < v) (f : FracColoring G) (hf : f.weight = (p:ℝ)/k) :
    eventMass f.w {x} {y} = (u:ℝ)/v := mass_of_joint hk hv e.count f hf (e.tight f hf)

theorem minimum (hk : 0 < k) (hv : 0 < v) (hr : u.Coprime v)
    (hs : 0 < s) (hl : s ≤ k*L) (hz : z ≤ s) :
    LeastPalette G x (Direct.single y) s (fun _ => z) (markedCost p k u v s z) := by
  have ha := e.free s hs hl z hz
  have hf (m) (hm : pairCount G x y s m z) : roundUp p k s ≤ m := by
    obtain ⟨Ω,i,j,f,hn,-⟩ := hm
    exact e.floor ⟨Ω,i,hn,⟨f⟩⟩
  by_cases hd : k ∣ s
  · have he := e.prescribed (z := z) hk hv hr hd
    by_cases h : z*v = u*s
    · rw [markedCost,ite_eq_right (fun a => a.2 h),add_zero]
      exact ⟨he.mpr h,hf⟩
    · rw [markedCost,ite_eq_left (And.intro hd h)]
      refine ⟨by simpa [extra,hd,pairCount] using ha,fun m hm => ?_⟩
      exact lt_of_le_of_ne (hf m hm) (fun h' => h (he.mp (h'.symm ▸ hm)))
  · rw [markedCost,ite_eq_right (fun a => hd a.1),add_zero]
    rw [extra,ite_eq_right hd,add_zero] at ha
    exact ⟨ha,hf⟩

end Band
end FracDenom.Rings
