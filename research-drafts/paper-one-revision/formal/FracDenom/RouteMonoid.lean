/-
A list of generators pays once for the binary length of each.
All multiples of a generator are available at that same cost.
-/
import FracDenom.RouteDivisor
import FracDenom.QuotaGraph

open Finset
namespace FracDenom.Exchange
open Quota

def budget (T : Finset ℕ) := ∑ q ∈ T, (145+244*Nat.clog 2 q)

def inSet (S : AddSubmonoid ℕ) : Data := fun _ z => z ∈ S

theorem one_coin (q : ℕ) :
    Link (inSet (AddSubmonoid.closure {q})) (131+244*Nat.clog 2 q) := by
  have e : inSet (AddSubmonoid.closure {q}) = fun _ z => q ∣ z := by
    funext m z
    apply propext
    rw [inSet,AddSubmonoid.mem_closure_singleton]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨n,by simp [mul_comm]⟩
    rintro ⟨n,rfl⟩
    exact ⟨n,by simp [mul_comm]⟩
  rw [e]
  by_cases h : q = 0
  · subst q
    simp only [zero_dvd_iff]
    exact nil.grow (by omega)
  exact divisor (by omega) (Nat.le_pow_clog (by decide) q)

theorem pair_sum (S T : AddSubmonoid ℕ) : inSet (S ⊔ T) = plus (inSet S) (inSet T) := by
  funext m z
  apply propext
  simp only [inSet,plus,AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨a,h,b,g,rfl⟩
    exact ⟨a,b,rfl,h,g⟩
  rintro ⟨a,b,rfl,h,g⟩
  exact ⟨a,h,b,g,rfl⟩

theorem coins (T : Finset ℕ) :
    Link (inSet (AddSubmonoid.closure (T : Set ℕ))) (1+budget T) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [coe_empty,AddSubmonoid.closure_empty,
      budget,sum_empty,add_zero]
    exact nil
  | @insert q T h ih =>
    rw [coe_insert,← Set.singleton_union,AddSubmonoid.closure_union,pair_sum]
    have b : budget (insert q T) = 145+244*Nat.clog 2 q + budget T :=
      sum_insert h
    exact ((one_coin q).add ih).grow (by rw [b]; omega)

theorem gate (T : Finset ℕ) :
    Gate (fun m => m ∈ AddSubmonoid.closure (T : Set ℕ)) (4+budget T) :=
  (coins T).close.grow (by omega)

theorem all_links (S : AddSubmonoid ℕ) : ∃ n, Link (inSet S) n := by
  obtain ⟨T,e,f⟩ := (AddSubmonoid.fg_iff S).mp (Nat.addSubmonoid_fg S)
  rw [← e]
  exact ⟨_,by simpa only [Set.Finite.coe_toFinset] using coins f.toFinset⟩

theorem live (S : AddSubmonoid ℕ) (h : S ≠ ⊥) : Live (fun m => m ∈ S) := by
  obtain ⟨u,hp,f⟩ : ∃ u : ℕ, 0 < u ∧ u ∈ S := by
    by_contra! g
    apply h
    apply le_bot_iff.mp
    intro u hu
    rw [AddSubmonoid.mem_bot]
    exact Nat.eq_zero_of_not_pos (fun e => g u e hu)
  exact ⟨u,hp,fun j => by simpa [mul_comm] using S.nsmul_mem f j⟩

end FracDenom.Exchange
