/-
A missing multiple of the eventual period bounds the order of
any realization, regardless of price. Nonredundant pairs of
generators therefore have logarithmic cost at bounded width.
-/
import FracDenom.TreeDelay
import FracDenom.GapSharp

open SimpleGraph
namespace FracDenom.Rounded

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {g u v k s w : ℕ}

theorem Missing.bound (h : Missing G (tightGcd G) s) (e : TreewidthLE G w) :
    s < 2^((5*2^w+1)*Fintype.card V) := by
  refine lt_of_not_ge ?_
  intro f
  exact h.2.1 (((Tree.stable e).2 _ ((Tree.start_pow _ _).trans f)).mpr h.1)

omit [Nonempty V] in
theorem pair_data (hg : 0 < g) (hu : 1 < u) (hv : u < v) (hc : u.Coprime v)
    (e : ∀ s, TightFold G s ↔ ∃ k, s = 3*g*k ∧ Generated u v k) :
    tightGcd G = 3*g ∧ Missing G (3*g) (3*g*(u*v-u-v)) := by
  have gp : 0 < 3*g := by positivity
  have a := ((e _).mpr ⟨u,rfl,Generated.left _ _⟩).gcd
  have b := ((e _).mpr ⟨v,rfl,Generated.right _ _⟩).gcd
  have d := Nat.dvd_gcd a b
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at d
  obtain ⟨n,y⟩ := final_gap hu (hu.trans hv) hc
  refine ⟨Nat.dvd_antisymm d (Nat.dvd_setGcd_iff.mpr ?_),dvd_mul_right _ _,?_,?_⟩
  · intro s hs
    obtain ⟨k,rfl,_⟩ := (e _).mp hs
    exact dvd_mul_right _ _
  · intro f
    obtain ⟨k,h,t⟩ := (e _).mp f
    exact n ((Nat.eq_of_mul_eq_mul_left gp h).symm ▸ t)
  rintro _ h ⟨k,rfl⟩
  exact (e _).mpr ⟨k,rfl,y _ (Nat.lt_of_mul_lt_mul_left h)⟩

theorem pair_lower (hg : 0 < g) (hu : 1 < u) (hv : u < v) (hc : u.Coprime v)
    (e : ∀ s, TightFold G s ↔ ∃ k, s = 3*g*k ∧ Generated u v k)
    (h : TreewidthLE G w) : g*v < 2^((5*2^w+1)*Fintype.card V) := by
  obtain ⟨d,m⟩ := pair_data hg hu hv hc e
  rw [← d] at m
  apply lt_of_le_of_lt _ (m.bound h)
  rw [d,mul_comm 3 g,mul_assoc]
  apply Nat.mul_le_mul_left
  have t : 2*(v-1) ≤ u*(v-1) := Nat.mul_le_mul_right _ hu
  rw [Nat.mul_sub u v 1,mul_one] at t
  omega

end FracDenom.Rounded
