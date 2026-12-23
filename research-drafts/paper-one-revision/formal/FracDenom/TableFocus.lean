/-
A supply of arbitrarily separated distance tests. All
the later constructions use the threshold existentially.
-/
import FracDenom.TableProbe

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Swing Critical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    {p L t g d : ℕ} {f : ℕ → ℕ}

def Signals (f : ℕ → ℕ) (t : ℕ) :=
  ∃ d A B : ℕ, ∀ g : ℕ, ∃ r, 0 < r ∧ r ≤ t ∧
    UnitAt f t g d (A*B^g) (fun X => Apart r (X false) (X true))

omit [Fintype V] in
theorem frame_pair (h : Place G x y (g+1) d) : Frame G (marks x y) g d := by
  refine ⟨h.connected,h.degree,?_,?_⟩
  · exact (by exact_mod_cast Nat.le_succ (g+1) : ((g+1:ℕ) : ℕ∞) ≤ ↑(g+1+1:ℕ)).trans h.lower
  rintro (_|_) (_|_) e
  · exact (e rfl).elim
  · exact h.far
  · exact h.far.symm
  · exact (e rfl).elim

theorem signals (hb : Basis f) (hc : Builds f (fun _ => 0) {t}) : Signals f t := by
  obtain ⟨d,A,B,h⟩ := hc
  refine ⟨d+1,A*B+1,B+1,fun g => ?_⟩
  obtain ⟨V,i,G,x,y,hg,ho,e⟩ := h (g+1)
  obtain ⟨r,hr,ht,hr'⟩ := threshold e hb
  refine ⟨r,hr,ht,_,inferInstance,_,_,(frame_pair hg).leaf,?_,hr'⟩
  rw [Fintype.card_option,add_mul,one_mul]
  rw [pow_succ',← mul_assoc] at ho
  exact Nat.add_le_add (ho.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ B) _)))
    (Nat.succ_le_of_lt (by positivity))

theorem focused (hp : 2*L < p) (ht : 0 < t) (hl : t ≤ L) :
    Signals (budget p L) t := by
  apply signals (basis (by omega) L)
  refine isolate (component ht hl hp) (by unfold budget; omega) ?_ ?_
  · have := amount hl p t
    simp only [ite_true] at this
    omega
  exact fun s e => (amount hl p s).trans_le (by simp [e])

structure Rich (f : ℕ → ℕ) (t : ℕ) : Prop extends Basis f where
  signal : Signals f t

theorem rich (hp : 2*L < p) (ht : 0 < t) (hl : t ≤ L) :
    Rich (budget p L) t :=
  ⟨basis (by omega) L,focused hp ht hl⟩

end FracDenom.Interpolation
