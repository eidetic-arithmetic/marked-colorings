/-
Specialize an ordered table to an ordinary input graph. Both
named integral assignments and exact real joint laws transfer.
-/
import FracDenom.SharedProgram

open SimpleGraph Finset
namespace FracDenom.Shared
open Rings

variable {M V Ω : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype Ω] [DecidableEq Ω] {p k g L d t s : ℕ} {G : SimpleGraph V}
    {m : M → V} (F : SimpleGraph M)

open Classical in
noncomputable def pairs := univ.filter (fun e : M × M => F.Adj e.1 e.2)

omit [Fintype Ω] [DecidableEq Ω] [DecidableEq M] in
theorem pairs_iff (X : M → Finset Ω) :
    Pass (pairs F) X ↔ ∀ ⦃i j⦄, F.Adj i j → Disjoint (X i) (X j) := by
  classical
  constructor
  · exact fun he i j e => he (i,j) (mem_filter.mpr ⟨mem_univ _,e⟩)
  · exact fun he _ hj => he (mem_filter.mp hj).2

namespace Behavior

variable (u : Behavior p k L G m (pairs F))
include u

omit [DecidableEq M] in
theorem extend (hn : p*s ≤ k*Fintype.card Ω) : LiftAt F id G m Ω s := by
  intro f
  obtain ⟨q,hq⟩ := u.keep hn f.colors f.size ((pairs_iff F _).mpr (fun _ _ e => f.separate e))
  exact ⟨q,fun i => (hq i).symm⟩

omit [DecidableEq M] in
theorem back (hn : Fintype.card Ω = p*t) : LiftAt G m F id Ω (k*t) := by
  intro q
  have hh := (u.read q).resolve_left
    (by rw [hn]; exact (show p*(k*t) = k*(p*t) by ring).not_lt)
  exact ⟨⟨_,fun i => q.size (m i),(pairs_iff F _).mp hh.2⟩,fun _ => rfl⟩

theorem law (hk : 0 < k) (μ : ((M → Bool) → ℝ) → ℝ) :
    (∃ f : FracColoring G, f.weight = (p:ℝ)/k ∧ fullLaw f m = μ) ↔
    ∃ f : FracColoring F, f.weight = (p:ℝ)/k ∧ (∀ x, f.TightAt x) ∧ fullLaw f id = μ := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨f,hf,ht,he⟩ := LiftAt.exact hk (a := m) (b := id)
      (fun _ _ _ => u.back F (Fintype.card_fin _)) q hq (u.tight q hq)
    exact ⟨f,hf,ht,he.symm⟩
  · rintro ⟨f,hf,ht,rfl⟩
    obtain ⟨q,hq,_,he⟩ := LiftAt.exact hk (a := id) (b := m)
      (fun _ _ _ => u.extend F (by rw [Fintype.card_fin]; exact le_of_eq (by ring))) f hf ht
    exact ⟨q,hq,he.symm⟩

end Behavior
end FracDenom.Shared
