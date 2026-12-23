/-
Turn a one-name jump of an ordinary price into a test that
is inactive at all other budgets. Inactive disjointness at
the old ends suffices for unrestricted choice at the new ends.
-/
import FracDenom.ScalarArms
import FracDenom.TableFocus

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Swing Critical
variable {t : ℕ} {f k : ℕ → ℕ}

def bump (f : ℕ → ℕ) (t s : ℕ) := f s + if s = t then 1 else 0

theorem signal_of (hb : Basis f) (hc : Basis k) (ht : k t = f t+1)
    (hi : ∀ s, s ≠ t → k s ≤ f s) : Signals f t := by
  classical
  obtain ⟨d,A,B,h⟩ := copied hc.cost
  refine ⟨d+1,A*B+1,B+1,fun g => ?_⟩
  obtain ⟨V,i,H,u,v,hh,ho,hH,_⟩ := h (g+1)
  obtain ⟨G,x,y,hg,hd,hm,hj,hf,hx⟩ := extract hh.connected
    (show 2*t ≤ f t by have := hb.room t; omega) (by rw [hH,ht]; omega)
  have hp : Place G x y (g+1) d := ⟨hg,hd,hm,DegLE.mono
    (le_sup_left.trans hj) hh.degree,hh.lower.trans (egirth_anti hj)⟩
  have h₁ : ∃ z, pairCount G x y t (f t) z := by
    obtain ⟨Ω,j,he,⟨w⟩⟩ := hf
    exact ⟨w.joint x y,Ω,j,inferInstance,w,he,fun _ => rfl⟩
  have h₂ : ¬pairCount G x y t (f t) 0 := fun e => hx ((pairCount.join_iff hd).mp e)
  have h₃ (s n) (hn : f s ≤ n) (e : s ≠ t ∨ f s < n) : pairCount G x y s n 0 := by
    apply (pairCount.join_iff hd).mpr
    apply restrict_fold hj
    rw [← foldPrice.le,hH]
    rcases eq_or_ne s t with rfl|h
    · exact ht.trans_le (e.resolve_left (not_not.mpr rfl))
    exact (hi s h).trans hn
  obtain ⟨r,hr,hs,hk⟩ := threshold_of hb h₁ h₂ h₃
  refine ⟨r,hr,hs,_,inferInstance,_,_,(frame_pair hp).leaf,?_,hk⟩
  rw [Fintype.card_option,add_mul,one_mul]
  rw [pow_succ',← mul_assoc] at ho
  exact Nat.add_le_add (ho.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ B) _)))
    (Nat.succ_le_of_lt (by positivity))

theorem rich_of_price (hb : Basis f) (hk : Price (bump f t)) : Rich f t := by
  have hc := basis_of_price hk (fun s => (hb.room s).trans (Nat.le_add_right _ _))
  exact ⟨hb,signal_of hb hc (by simp [bump]) (fun _ e => by simp [bump,e])⟩

end FracDenom.Interpolation
