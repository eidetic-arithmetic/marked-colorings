/-
All boundary tables and all matching settings on a schedule
of fractional price eleven. The prices stay within three
names of the fractional bound at every fold.
-/
import FracDenom.ElevenPeak
import FracDenom.ScalarCriterion

open SimpleGraph Finset
namespace FracDenom.Eleven
open Swing Interpolation

variable {p L s : ℕ} {I J V : Type}

theorem room (p s : ℕ) : 3*s ≤ base p s := by unfold base; omega

theorem basis (hp : 0 < p) : Basis (base p) := by
  refine ⟨room _,?_⟩
  convert (((Cost.free.add Price.one).add Price.one).add (Price.period hp)).add
    (Price.period hp) using 1
  funext s _
  unfold base
  omega

theorem Window.scalar (h : Window p L) : Scalar (base p) (Icc 1 L) := by
  have hw := h.wide
  have hb := basis (by omega : 0 < p)
  refine ⟨hb.cost.close,fun t ht => ?_⟩
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  obtain ⟨F,hf,he⟩ := cost (h.shorten hu) hl
  obtain ⟨hx,hy⟩ := isolated (h.shorten hu) hl
  convert (hb.cost.paste hf).close using 1
  funext s
  rw [he,bump]
  rcases eq_or_ne s t with rfl|e
  · rw [hx,ite_eq_left rfl,max_eq_right (Nat.le_succ _)]
  rw [ite_eq_right e,add_zero,max_eq_left (hy s e)]

theorem Window.universal (h : Window p L) : Universal (base p) (Icc 1 L) :=
  h.scalar.universal (room _)

theorem Window.matching [Fintype I] [Fintype J] (h : Window p L)
    (R : Policy (base p) I J) :
    Realizes (base p) (Icc 1 L) R ↔ Coherent (Icc 1 L) R := h.universal _ _ R

theorem base_value (p s : ℕ) : 11*s ≤ base p s ∧ (base p s = 11*s ↔ p ∣ s) := by
  unfold base off
  split <;> simp_all

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : I → V}
    {R : Record (base p) I}

theorem value (h : Window p L) (k : Report G a (base p) (Icc 1 L) R) :
    fracChromaticNumber G = 11 ∧
      (∀ s, TightFold G s ↔ p ∣ s) ∧
      ∀ s, 11*s ≤ foldPrice G s ∧ foldPrice G s ≤ 11*s+3 := by
  have hw := h.wide
  have hp : 0 < p := by omega
  have hl (s) : 11*s ≤ foldPrice G s :=
    (base_value p s).1.trans (k.floor (foldPrice.has G s))
  have hd {s} (e : p ∣ s) : foldPrice G s = 11*s := by
    have he : s ∉ Icc 1 L := Critical.outside hw (fun _ hs => mem_Icc.mp hs) e
    obtain ⟨X⟩ := palette_nonempty (show s ≤ base p s by have := room p s; omega)
    exact le_antisymm (((k.fits s).mpr ⟨fun _ => X,fun hs => (he hs).elim⟩).bound.trans_eq
      ((base_value p s).2.mpr e)) (hl s)
  have hv := Swing.value G hp hl (hd (dvd_refl _))
  refine ⟨by simpa using hv,fun s => ?_,fun s => ⟨hl s,?_⟩⟩
  · rw [foldPrice.tight_iff,hv,← Nat.cast_mul,Nat.cast_inj]
    exact ⟨fun e => (base_value p s).2.mp (le_antisymm
      ((k.floor (foldPrice.has G s)).trans_eq e) (base_value p s).1),hd⟩
  obtain ⟨X⟩ := palette_nonempty (show s ≤ base p s+1 by have := room p s; omega)
  exact (k.extra (Nat.lt_succ_self _) (fun _ => X)).has.bound.trans
    (by unfold base off; split <;> omega)

end FracDenom.Eleven
