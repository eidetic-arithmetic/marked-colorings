/-
Prices on all settings. With a common floor, empty boundary
relations cost exactly one. A bounded increase cannot remove
all positive tight folds, even if it changes loose prices too.
-/
import FracDenom.MixedKeep

open Finset SimpleGraph
namespace FracDenom.Mixed
open Interpolation Swing

variable {I J V : Type} {G : SimpleGraph V} {a : I → V}
    {p k s t : ℕ} {f g : ℕ → ℕ} {R : Record f I}

theorem fits (h : Low.Answer G a f R) (s : ℕ) :
    HasFold G s (f s) ↔ ∃ X, R s X := by
  constructor
  · rintro ⟨Ω,i,he,⟨u⟩⟩
    let v := u.relabel (Fintype.equivFinOfCardEq he)
    exact ⟨Interpolation.lists a v,(h.budget ..).mp ⟨v,fun _ => rfl⟩⟩
  rintro ⟨X,hx⟩
  exact ((h.budget ..).mpr hx).has

theorem price [Fintype V] (h : Low.Answer G a f R) (hb : Low.Scale f k) (s : ℕ)
    (hl : f s ≤ g s) (hu : g s ≤ f s+1) (he : (∃ X, R s X) ↔ g s = f s) :
    foldPrice G s = g s := by
  have h₁ := h.floor (foldPrice.has G s)
  have hh := hb.room s
  obtain ⟨X⟩ := palette_nonempty (show s ≤ f s+1 by omega)
  have h₂ := (h.extra (Nat.lt_succ_self _) (fun _ => X)).has.bound
  have h₃ := (foldPrice.le (G := G) (s := s) (n := f s)).trans ((fits h s).trans he)
  omega

theorem retained (h : Base f p k) (hg : Price g) (hl : ∀ s, f s ≤ g s)
    (hu : ∀ s, g s ≤ f s+1) : Base g p k := by
  classical
  refine ⟨h.toRatio,hg,fun s => (h.floor s).trans (Nat.mul_le_mul_left _ (hl s)),?_⟩
  obtain ⟨V,i,G,u⟩ := hg
  obtain ⟨q,hq,ht,_⟩ := small_tight_fold G
  obtain ⟨d,hd,he⟩ := h.touch
  let t := q*d
  have hh : t ∈ h.tight := by simpa [t] using h.tight.nsmul_mem (h.on.mpr he) q
  have ht' : TightFold G t := by unfold t; rw [mul_comm]; exact ht.times d
  have hm := foldPrice.mult ht' 2
  rw [u,u] at hm
  have h₁ := h.series.mult_le 2 t
  have h₂ := hu (2*t)
  have h₃ := hl t
  have eq : g t = f t := by omega
  exact ⟨t,Nat.mul_pos hq hd,by rw [eq]; exact h.on.mp hh⟩

theorem retain_iff (h : Base f p k) (e : Base g p k) (hl : ∀ s, f s ≤ g s) :
    s ∈ e.tight ↔ s ∈ h.tight ∧ g s = f s := by
  rw [h.on,e.on]
  refine ⟨fun he => ?_,fun ⟨ht,hg⟩ => by rw [hg,ht]⟩
  have ht := (h.floor s).antisymm ((Nat.mul_le_mul_left _ (hl s)).trans_eq he.symm)
  exact ⟨ht,Nat.eq_of_mul_eq_mul_left h.den (he.symm.trans ht)⟩

end FracDenom.Mixed
