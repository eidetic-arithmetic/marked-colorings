/-
Arbitrary bits on all 3L² positions, with all other answers,
all tight folds, and the real interval fixed in advance.
-/
import FracDenom.FanSharp

open SimpleGraph Finset
namespace FracDenom.Fan
open PairTable Shape

variable {w N L : ℕ} {T : Finset Pair}

theorem erase_zero (T : Finset Pair) : span (T.erase 0) = span T := by
  apply le_antisymm
  · exact AddSubmonoid.closure_mono (show (T.erase 0 : Set Pair) ⊆ T from erase_subset ..)
  apply AddSubmonoid.closure_le.mpr
  intro u g
  by_cases e : u = 0
  · exact e.symm ▸ AddSubmonoid.zero_mem _
  exact AddSubmonoid.subset_closure (mem_erase.mpr ⟨e,g⟩)

theorem fill (L : ℕ) (T : Finset Pair) :
    ∃ A, Input (3*L+1) A ∧ A.Nonempty ∧ #A ≤ (3*L+2)*(9*L+4) ∧ span A = field L T := by
  refine ⟨(sample L T).erase 0,?_,?_,?_,(erase_zero _).trans (sample_all L T)⟩
  · rintro ⟨m,z⟩ h
    obtain ⟨a,b⟩ := mem_erase.mp h
    obtain ⟨e,v⟩ := sample_iff.mp b
    have j : z ≤ 3*m := (field_iff.mp e).1
    refine ⟨?_,v,j⟩
    by_contra! k
    exact a (Prod.ext (show m = 0 by omega) (show z = 0 by omega))
  · exact ⟨(L+1,0),mem_erase.mpr ⟨by simp,sample_iff.mpr
      ⟨field_iff.mpr (by omega),show L+1 ≤ 3*L+1 by omega⟩⟩⟩
  refine (card_le_card (erase_subset ..)).trans ?_
  classical
  unfold sample
  apply (card_filter_le _ _).trans
  simp

theorem window (t : T ⊆ box L) (h : cost ((3*L+2)*(9*L+4)) 0 ≤ N) :
    displays L T N := by
  obtain ⟨A,g,p,b,e⟩ := fill L T
  have i : (3*L+1)^2 ≤ (3*L+2)*(9*L+4)*2^0 := by
    rw [pow_two,pow_zero,mul_one]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨G,a,b,q,z,_⟩ := graph g p b i h
  rw [e] at q z
  have f (u : Pair) : entry G a b u.1 u.2 ↔ u ∈ field L T := by rw [← z]; rfl
  exact ⟨G,a,b,q,endpoints q,orders q,fun u j => (f u).trans (field_box j),
    fun u j => (f u).trans (away t j)⟩

theorem full (e : (2*w+6)*N+1 < 3*L^2) :
    ∃ T ⊆ box L, ¬ Fits T L w N ∧
      ∀ n ≥ cost ((3*L+2)*(9*L+4)) 0, displays L T n := by
  obtain ⟨T,t,b⟩ := all_bits e
  exact ⟨T,t,b,fun _ h => window t h⟩

end FracDenom.Fan
