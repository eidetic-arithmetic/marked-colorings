/-
At price eight thirds the integrality of the alphabet is the
only restriction on the first tight fold. At the chosen fold one
can prescribe any two integer endpoints for the visible overlap.
-/
import FracDenom.BalanceWindow
import FracDenom.PetalBounds

open SimpleGraph
namespace FracDenom.Petal
open Balance

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {d k x y t N : ℕ}

theorem divides (hp : fracChromaticNumber G = 8/3) (hk : TightFold G k) : 3 ∣ k := by
  obtain ⟨n,_,he⟩ := hk
  rw [hp] at he
  have e : 3*n = 8*k := by
    have : 3*(n:ℝ) = 8*k := by linarith
    exact_mod_cast this
  omega

theorem window (hd : 0 < d) (ht : d ≤ 2^t) (hx : x ≤ y) (hy : y ≤ 3*d)
    (hn : 56238+112000*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Realizes G a b (3*d) x y := by
  obtain ⟨G,a,b,c,w,h⟩ := (visible_rule hd ht hx hy).host (N := N)
    (by simp [faceCost,unitFee]; omega)
  change Host 1 (visible d x y) _ _ _ _ _ at h
  exact ⟨G,a,b,h.realizes (by decide) hd hx hy⟩

theorem classify (hk : 0 < k) (ht : k ≤ 3*2^t) (hx : x ≤ y) (hy : y ≤ k)
    (hn : 56238+112000*t ≤ N) :
    (∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Realizes G a b k x y) ↔ 3 ∣ k := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact divides h.price h.first.2.1
  rintro ⟨d,rfl⟩
  exact window (by omega) (by omega) hx hy hn

theorem rational (hd : 0 < d) (hx : x ≤ y) (hy : y ≤ d)
    (hn : 56238+112000*Nat.clog 2 d ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Realizes G a b (3*d) (3*x) (3*y) ∧
      ∀ z, Mass G a b (8/3) z ↔ (x:ℝ)/d ≤ z ∧ z ≤ (y:ℝ)/d := by
  obtain ⟨G,a,b,h⟩ := window hd (Nat.le_pow_clog (by decide : 1 < 2) d)
    (Nat.mul_le_mul_left 3 hx) (Nat.mul_le_mul_left 3 hy) hn
  refine ⟨G,a,b,h,fun z => ?_⟩
  rw [h.mass]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0),
    mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]

theorem singleton (hd : 0 < d) (hx : x ≤ d)
    (hn : 56238+112000*Nat.clog 2 d ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Realizes G a b (3*d) (3*x) (3*x) ∧
      ∀ f : FracColoring G, f.weight = fracChromaticNumber G →
        eventMass f.w {a} {b} = (x:ℝ)/d := by
  obtain ⟨G,a,b,h,t⟩ := rational hd (le_refl x) hx hn
  refine ⟨G,a,b,h,fun f e => ?_⟩
  obtain ⟨hu,hv⟩ := (t _).mp ⟨f,e.trans h.price,rfl⟩
  exact le_antisymm hv hu

end FracDenom.Petal
