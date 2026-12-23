/-
Both divisibility and coprimality can be used at price five.
For L at least two, a prime between 2L and 4L supplies a
linear first tight fold with complete independence.
-/
import FracDenom.FareyFive

open Finset SimpleGraph
namespace FracDenom.Farey
open Interpolation Atoms

variable {k t L c : ℕ}

structure Window (k L : ℕ) : Prop where
  large : 3 < k
  later : L < k
  covers : ∀ t, 1 < t → t ≤ L → t ∣ k ∨ 2*t < k ∧ Nat.Coprime k t

theorem Window.independent (w : Window k L) (hc : 5 ≤ c) :
    Universal (Atoms.base c (multiples k)) (Icc 1 L) := by
  have hh := w.large
  have hl := w.later
  have hp : 0 < k := by omega
  have hd := multiples_first hp
  apply (universal_iff (room (show 3 ≤ c by omega) _) _).mpr
  refine ⟨price (by omega) hp hd.mem,fun t ht => ?_⟩
  obtain ⟨hx,hy⟩ := mem_Icc.mp ht
  rcases eq_or_ne t 1 with rfl|he
  · exact Five.test_one hd hc (by omega) (fun e => hh.not_ge (Nat.le_of_dvd (by decide) e))
  rcases w.covers t (by omega) hy with hu|⟨hu,hv⟩
  · exact Five.test hd hc (by omega) (by omega) (fun _ h => hu.trans h)
  exact test (by omega) hu hv hc

theorem coprime_window (hp : 3 < k) (hk : 2*L < k)
    (hc : ∀ t ∈ Icc 1 L, Nat.Coprime k t) : Window k L :=
  ⟨hp,by omega,fun t ht he => Or.inr ⟨by omega,hc _ (mem_Icc.mpr ⟨by omega,he⟩)⟩⟩

theorem prime (hp : Nat.Prime k) (hk : 2*L < k) (hl : 1 < L) : Window k L := by
  refine coprime_window (by omega) hk (fun t ht => hp.coprime_iff_not_dvd.mpr ?_)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ht
  intro he
  have := Nat.le_of_dvd h₁ he
  omega

theorem linear (hl : 1 < L) :
    ∃ k, Nat.Prime k ∧ 2*L < k ∧ k ≤ 4*L ∧ Window k L := by
  obtain ⟨k,hk,he,hh⟩ := Nat.exists_prime_lt_and_le_two_mul (2*L) (by omega)
  exact ⟨k,hk,he,by omega,prime hk he hl⟩

theorem Window.matching {I J : Type} [Fintype I] [Fintype J] (w : Window k L)
    (R : Policy (Five.budget k) I J) :
    Realizes (Five.budget k) (Icc 1 L) R ↔ Coherent (Icc 1 L) R :=
  w.independent (le_refl 5) _ _ R

theorem Window.values {I V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : I → V} {R : Record (Five.budget k) I} (w : Window k L)
    (h : Report G a (Five.budget k) (Icc 1 L) R) :
    fracChromaticNumber G = 5 ∧ (∀ s, TightFold G s ↔ k ∣ s) ∧
      ∀ s, 5*s ≤ foldPrice G s ∧ foldPrice G s ≤ 5*s+2 := by
  have hl := w.later
  have ht := multiples_first (by omega : 0 < k)
  obtain ⟨hu,hw,hb⟩ := Atoms.value ht (by decide : 3 ≤ 5) h
  refine ⟨by simpa using hu,fun s => ?_,hb⟩
  rw [hw]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨X⟩ := palette_nonempty (show s ≤ Five.budget k s from
    (by have := room (by decide : 3 ≤ 5) (multiples k) s; unfold Five.budget; omega))
  refine ⟨fun _ => X,fun e => ?_⟩
  obtain ⟨hx,he⟩ := mem_Icc.mp e
  have := Nat.le_of_dvd hx h
  omega

end FracDenom.Farey
