/-
Stacking is the inverse construction. The equivalence at the end
keeps every symbol and the complete list of its memberships.
-/
import FracDenom.ProductCounts

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {I Ω : Type} [Fintype I] [DecidableEq I] {p k s t : ℕ} {P : I → Layer p k}
    (m : I → ℕ)

def amount (P : I → Layer p k) (m : I → ℕ) := ∑ i, m i*(P i).s

def total (P : I → Layer p k) (m : I → ℕ) := ∑ i, m i*(P i).n

omit [DecidableEq I] in
theorem copies_size (P : I → Layer p k) : Fintype.card (Copies P m) = total P m := by
  simp [Copies,Name,Letter,total,Fintype.card_sigma,Fintype.sum_sigma,mul_comm]

omit [DecidableEq I] in
theorem exact_total (h : Ratio p k) (e : ∀ i, m i ≠ 0 → Exact (P i))
    (hs : amount P m = k*t) : total P m = p*t := by
  apply Nat.eq_of_mul_eq_mul_left h.den
  rw [show k*(p*t) = p*(k*t) by ring,← hs,total,amount,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : m i = 0
  · simp [he]
  rw [mul_left_comm k,mul_left_comm p,show p*(P i).s = k*(P i).n from e i he]

instance showsDecidable (z : Name P) (v : Point P) : Decidable (shows z v) :=
  inferInstanceAs (Decidable (z.2 ∈ (v z.1).val))

def block (v : Point P) := (univ : Finset (Copies P m)).filter fun o => shows o.1 v

omit [DecidableEq I] in
theorem block_size (v : Point P) : (block m v).card = amount P m := by
  rw [block,card_filter,Fintype.sum_sigma,Fintype.sum_sigma,amount]
  refine sum_congr rfl fun i _ => ?_
  change (∑ a : Letter (P i), ∑ _ : Fin (m i), if a ∈ (v i).val then 1 else 0) = _
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum]
  rw [← card_filter]
  simp [(v i).property]

variable [Nonempty I]

def stack (P : I → Layer p k) (m : I → ℕ) {s : ℕ} (hs : amount P m = s) :
    Fold (graph P) (Copies P m) s where
  colors v := block m v
  size v := (block_size m v).trans hs
  separate u v e := by
    apply Finset.disjoint_left.mpr
    intro o hu hv
    exact Finset.disjoint_left.mp (e o.1.1) (mem_filter.mp hu).2 (mem_filter.mp hv).2

omit [DecidableEq I] in
@[simp] theorem stack_mem {m : I → ℕ} (hs : amount P m = s) (u : Copies P m) (v : Point P) :
    u ∈ (stack P m hs).colors v ↔ shows u.1 v := by
  simp [stack,block]

variable [Fintype Ω] [DecidableEq Ω]

theorem decompose (h : Ratio p k) (f : Fold (graph P) Ω (k*t)) (hn : Fintype.card Ω = p*t) :
    ∃ (m : I → ℕ) (e : Copies P m ≃ Ω), (∀ i, m i ≠ 0 → Exact (P i)) ∧
      amount P m = k*t ∧ total P m = p*t ∧ ∀ v, (block m v).map e.toEmbedding = f.colors v := by
  obtain ⟨m,e,he,hr⟩ := split h f hn
  have hq (v) : (block m v).map e.toEmbedding = f.colors v := by
    ext o
    obtain ⟨u,rfl⟩ := e.surjective o
    exact (mem_map' e.toEmbedding).trans (by simp [hr,block])
  obtain ⟨o⟩ := show Nonempty (Point P) from ⟨fun i => ((P i).available h).some⟩
  have hs : amount P m = k*t := by rw [← block_size m o,← f.size o,← hq,card_map]
  exact ⟨m,e,he,hs,exact_total m h he hs,hq⟩

end FracDenom.Palettes
