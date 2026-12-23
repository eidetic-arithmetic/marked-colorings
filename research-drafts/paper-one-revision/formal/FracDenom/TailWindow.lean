/-
Apply a critical edge to the last successful price on a ray.
All changes form a final segment, with an unspecified onset.
-/
import FracDenom.TailRamp

open SimpleGraph Finset
namespace FracDenom.Tail
open Critical Girth

variable {V : Type} [Fintype V] {T U G H : SimpleGraph V} {x y : V}
    {p r k g d s : ℕ} {f h : ℕ → ℕ}

structure Final (G : SimpleGraph V) (x y : V) (p r : ℕ) (f h : ℕ → ℕ) : Prop where
  after : ∀ s, foldPrice (G ⊔ edge x y) s = h s
  outside : ∀ s, (¬∃ j, r+j*p = s) → foldPrice G s = f s
  onset : ∃ m, ∀ j, foldPrice G (r+j*p) = f (r+j*p) + if j < m then 1 else 0

theorem Ramp.between (u : Ramp T U g d f h) (hl : T ≤ G) (hh : G ≤ U) (s : ℕ) :
    f s ≤ foldPrice G s ∧ foldPrice G s ≤ h s := by
  rw [← u.start,← u.finish]
  exact ⟨(restrict_fold hl (foldPrice.has ..)).bound,(restrict_fold hh (foldPrice.has ..)).bound⟩

theorem Window.extract (w : Window p r f h) (u : Ramp T U g d f h) :
    ∃ (G : SimpleGraph V) (x y : V), Place G x y g d ∧ Final G x y p r f h := by
  let Q (G : SimpleGraph V) := ∃ j, HasFold G (r+j*p) (f (r+j*p))
  have hlo : Q T := ⟨0,foldPrice.le.mp (u.start _).le⟩
  have hup : ¬Q U := by
    rintro ⟨j,hj⟩
    have := hj.bound
    rw [u.finish,w.hit] at this
    omega
  obtain ⟨G,x,y,hg,hc,hd,hm,he,h₁,h₂⟩ := cross u.connected u.le hlo hup
  have hL := u.between hg (le_sup_left.trans he)
  have hU := u.between (hg.trans le_sup_left) he
  refine ⟨G,x,y,⟨hc,hd,hm,DegLE.mono (le_sup_left.trans he) u.degree,
    u.girth.trans (egirth_anti he)⟩,fun s => (hU s).2.antisymm ?_,fun s hs => ?_,?_⟩
  · by_cases e : ∃ j, r+j*p = s
    · obtain ⟨j,rfl⟩ := e
      rw [w.hit]
      exact Nat.lt_of_not_ge (fun e => h₂ ⟨j,foldPrice.le.mp e⟩)
    rw [w.rest s e]
    exact (hU s).1
  · exact ((hL s).2.trans_eq (w.rest _ hs)).antisymm (hL s).1
  obtain ⟨m,hm⟩ := w.tail (foldPrice.le.mp (hL p).2) h₁
  refine ⟨m,fun j => ?_⟩
  have hb := hL (r+j*p)
  rw [w.hit] at hb
  have hh := (foldPrice.le (G := G)).trans (hm j)
  split <;> omega

theorem Window.every (w : Window p r f h) (hf : Low.Scale f k) (hh : Swing.Price h) :
    ∃ d A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ N ≥ A,
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
        Fintype.card V = N ∧ Place G x y (Nat.log B (N/A)) d ∧ Final G x y p r f h := by
  obtain ⟨d,A,B,ha,hb,t⟩ := ramp hf hh w.order
  refine ⟨d,A,B,ha,hb,fun N hN => ?_⟩
  have hL : A*B^Nat.log B (N/A) ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self B (Nat.div_pos hN ha).ne')).trans
      (Nat.mul_div_le N A)
  obtain ⟨V,i,G,H,hv,hr⟩ := t _ _ hL
  obtain ⟨K,x,y,hk,hw⟩ := w.extract hr
  exact ⟨V,i,K,x,y,hv,hk,hw⟩

end FracDenom.Tail
