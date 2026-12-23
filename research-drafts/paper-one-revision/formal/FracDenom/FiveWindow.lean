/-
Every coherent table family through any finite horizon.
The fractional price here is five and the cost of reading
all nonempty tables is one above the fractional lower bound.
-/
import FracDenom.FiveTransfer
import FracDenom.FiveSeven

open Finset SimpleGraph
namespace FracDenom.Five
open Atoms Interpolation Swing

variable {c t d p L : ℕ} {T : AddSubmonoid ℕ} {E : Finset ℕ}

theorem test_one (h : First T d) (hc : 5 ≤ c) (hd : 1 < d) (hh : 3 ∉ T) :
    Price (bump (Atoms.base c T) 1) := by
  refine isolate h (by omega) hc (by decide) hd
    (show Price (foldPrice nine) from ⟨_,inferInstance,nine,fun _ => rfl⟩) one fun s hs => ?_
  have hu := later hs
  unfold Atoms.base
  by_cases e : s = 3
  · subst s; simpa [gap_one hh] using hu
  simp only [e,ite_false] at hu
  omega

theorem test (h : First T d) (hc : 5 ≤ c) (ht : 1 < t) (hd : t < d)
    (hh : ∀ s ∈ T, t ∣ s) : Price (bump (Atoms.base c T) t) := by
  refine isolate h (by omega) hc (by omega) hd (pair ht) (by simp [off]) fun s hs => ?_
  simp only [hs,ite_false,add_zero,Atoms.base]
  by_cases hm : s ∈ T
  · simp [gap_iff.mpr hm,off,hh s hm]
  rw [gap_one hm,off]
  split <;> omega

theorem universal (h : First T d) (hc : 5 ≤ c) (he : 0 ∉ E)
    (h1 : 1 ∈ E → 1 < d → 3 ∉ T) (hw : ∀ t ∈ E, 1 < t → t < d → ∀ s ∈ T, t ∣ s) :
    Universal (Atoms.base c T) E ↔ ∀ t ∈ E, t < d ∨ Atom T t := by
  refine ⟨fun hu _ ht => necessary h hu ht,fun ha => ?_⟩
  have hr : 3 ≤ c := by omega
  apply (universal_iff (room hr _) _).mpr
  refine ⟨price hr h.pos h.mem,fun t ht => ?_⟩
  have hp : 0 < t := Nat.pos_of_ne_zero fun e => he (e ▸ ht)
  rcases ha t ht with hd|hd
  · rcases eq_or_ne t 1 with rfl|hn
    · exact test_one h hc hd (h1 ht hd)
    exact test h hc (by omega) hd (hw t ht (by omega) hd)
  exact remove h hr hp hd

structure Window (p L : ℕ) : Prop where
  large : 3 < p
  later : L < p
  all : ∀ t ∈ Icc 1 L, t ∣ p

theorem interval (L : ℕ) : Window ((L+4)*L.factorial) L := by
  have hu := Nat.le_mul_of_pos_right (L+4) (Nat.factorial_pos L)
  refine ⟨by omega,by omega,fun t ht => ?_⟩
  obtain ⟨hl,hh⟩ := mem_Icc.mp ht
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hl hh) _

theorem Window.independent (hp : Window p L) (hc : 5 ≤ c) :
    Universal (Atoms.base c (multiples p)) (Icc 1 L) := by
  have hx := hp.large
  refine (universal (multiples_first (by omega : 0 < p)) hc (by simp)
    (fun _ _ e => hx.not_ge (Nat.le_of_dvd (by decide : 0 < 3) e))
    (fun t ht _ _ _ hm => (hp.all t ht).trans hm)).mpr
    (fun _ ht => Or.inl ((mem_Icc.mp ht).2.trans_lt hp.later))

noncomputable def budget (p : ℕ) := Atoms.base 5 (multiples p)

theorem Window.matching {I J : Type} [Fintype I] [Fintype J] (hp : Window p L)
    (R : Policy (budget p) I J) :
    Realizes (budget p) (Icc 1 L) R ↔ Coherent (Icc 1 L) R :=
  hp.independent (le_refl 5) _ _ R

theorem Window.values {I V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : I → V} {R : Record (budget p) I} (hp : Window p L)
    (k : Report G a (budget p) (Icc 1 L) R) :
    fracChromaticNumber G = 5 ∧ (∀ s, TightFold G s ↔ p ∣ s) ∧
      ∀ s, 5*s ≤ foldPrice G s ∧ foldPrice G s ≤ 5*s+2 := by
  have hl := hp.later
  have ht := multiples_first (by omega : 0 < p)
  obtain ⟨hu,hw,hb⟩ := Atoms.value ht (by decide : 3 ≤ 5) k
  refine ⟨by simpa using hu,fun s => ?_,hb⟩
  rw [hw]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨X⟩ := palette_nonempty (show s ≤ budget p s from
    (by have := room (by decide : 3 ≤ 5) (multiples p) s; unfold budget; omega))
  refine ⟨fun _ => X,fun e => ?_⟩
  obtain ⟨hx,he⟩ := mem_Icc.mp e
  have := Nat.le_of_dvd hx h
  omega

end FracDenom.Five
