/-
Emptiness of the indicated slice costs exactly one name. The
fractional value and the tight folds are independent of the
relations, including empty relations.
-/
import FracDenom.TableMatching

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Critical
variable {V I : Type} {G : SimpleGraph V} {a : I → V} {p L s : ℕ}
  {f : ℕ → ℕ} {E : Finset ℕ} {R : Record f I}

theorem Report.fits (h : Report G a f E R) (s : ℕ) :
    HasFold G s (f s) ↔ ∃ X, s ∈ E → R s X := by
  constructor
  · rintro ⟨Ω,i,he,⟨u⟩⟩
    let v := u.relabel (Fintype.equivFinOfCardEq he)
    exact ⟨lists a v,(h.budget ..).mp ⟨v,fun _ => rfl⟩⟩
  rintro ⟨X,hx⟩
  exact ((h.budget ..).mpr hx).has

variable [Fintype V]

theorem Report.price (h : Report G a f E R) (hb : Basis f) (s : ℕ)
    {P : Prop} [Decidable P] (he : P ↔ s ∈ E ∧ ∀ X, ¬R s X) :
    foldPrice G s = f s + if P then 1 else 0 := by
  have hl := h.floor (foldPrice.has G s)
  have hh := hb.room s
  split
  · rename_i hp
    obtain ⟨hs,hp⟩ := he.mp hp
    obtain ⟨X⟩ := palette_nonempty (show s ≤ f s+1 by omega)
    have hu := (h.extra (Nat.lt_succ_self _) (fun _ => X)).has.bound
    have hn : ¬foldPrice G s ≤ f s := by
      intro e
      obtain ⟨Y,hy⟩ := (h.fits s).mp (foldPrice.le.mp e)
      exact hp Y (hy hs)
    omega
  rename_i hp
  rw [add_zero]
  apply le_antisymm _ hl
  apply HasFold.bound
  rw [h.fits]
  by_cases hs : s ∈ E
  · have : ¬∀ X, ¬R s X := fun e => hp (he.mpr ⟨hs,e⟩)
    obtain ⟨X,hx⟩ := not_forall_not.mp this
    exact ⟨X,fun _ => hx⟩
  obtain ⟨X⟩ := palette_nonempty (show s ≤ f s by omega)
  exact ⟨fun _ => X,fun e => (hs e).elim⟩

variable [DecidableEq V] {U : Record (Critical.budget p L) I}

theorem Report.fraction (h : Report G a (Critical.budget p L) (Icc 1 L) U) (hp : Large p L) :
    fracChromaticNumber G = rate p L ∧ ∀ s, TightFold G s ↔ p ∣ s := by
  have ht := hp.period
  have h₁ : 0 < p := by omega
  have h₂ (s : ℕ) : Critical.budget p L s ≤ foldPrice G s := h.floor (foldPrice.has G s)
  have h₃ {s} (hd : p ∣ s) : foldPrice G s = rate p L*s := by
    rw [← budget_at hd]
    apply le_antisymm _ (h₂ s)
    have he : s ∉ Icc 1 L := outside ht (fun _ hs => mem_Icc.mp hs) hd
    obtain ⟨X⟩ := palette_nonempty (show s ≤ Critical.budget p L s by unfold Critical.budget; omega)
    exact ((h.fits s).mpr ⟨fun _ => X,fun hs => (he hs).elim⟩).bound
  have h₄ : fracChromaticNumber G = rate p L := by
    apply Swing.value G h₁ _ (h₃ (dvd_refl _))
    intro s
    by_cases e : p ∣ s
    · exact (h₃ e).ge
    exact (budget_gap h₁ e L).le.trans (h₂ _)
  refine ⟨h₄,fun s => ?_⟩
  rw [foldPrice.tight_iff,h₄,← Nat.cast_mul,Nat.cast_inj]
  exact ⟨fun he => by_contra fun e => ((budget_gap h₁ e L).trans_le (h₂ s)).ne he.symm,h₃⟩

end FracDenom.Interpolation
