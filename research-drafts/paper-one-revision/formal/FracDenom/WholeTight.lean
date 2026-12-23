/-
Tight and oversized single factors, and arbitrary products of tight factors.
-/
import FracDenom.WholeImplication

open Finset SimpleGraph
namespace FracDenom.Whole


open IntegerLine Palettes
variable {c s t n b q r : ℕ} {V : Type} {G : SimpleGraph V}
variable {H : Finset (ℕ × ℕ)} [Nonempty H]

theorem tight (h : Bounds c H) (he : ∀ i ∈ H, i.2 = c*i.1) :
    HasFold (graph (layer h)) t (c*t+(c-2)) ↔ t ∈ sums c H ∨ t+1 ∈ sums c H := by
  rw [Whole.product h]
  have hc := h.high
  have eq : Blocks.paid c H t (c-2) ↔ t ∈ sums c H := by
    rw [← Levels.tight_product h he (d:=0) (by omega),Blocks.product h (by omega)]
    exact ⟨fun ⟨v,hv,_⟩ => ⟨v,hv,by simp [he _ (Subtype.property _)]⟩,
      fun ⟨v,hv,h⟩ => ⟨v,hv,h.trans (Nat.zero_le _)⟩⟩
  rw [eq]

theorem single (hs : 0 < s) (hc : 3 ≤ c) (hb : c*s ≤ n) :
    HasFold (Farey.kg n s hs) t (c*t+(c-2)) ↔
      (∃ k, s*k=t ∧ (n-c*s)*k ≤ c-2) ∨ (n=c*s ∧ s ∣ t+1) := by
  have z := Whole.implication (s:=fun _ : Unit => s) (d:=fun _ => n-c*s)
    (t:=t) hc (fun _ => hs)
  rw [Nat.add_sub_of_le hb] at z
  constructor
  · intro e
    rcases z.mp (fun _ _ _ ho => Levels.pull e (ho ())) with ⟨v,u,b⟩|⟨v,u,b⟩
    · exact .inl ⟨v (),by simpa using u,by simpa using b⟩
    simp only [Fintype.sum_unique] at u b
    have l := Nat.eq_zero_of_le_zero b
    rcases Nat.mul_eq_zero.mp l with d|d
    · exact .inr ⟨by omega,v (),u.symm⟩
    simp [d] at u
  intro a
  refine z.mpr ?_ _ inferInstance _ (fun _ => Median.kg_names _ hs)
  rcases a with ⟨k,u,b⟩|⟨d,k,u⟩
  · exact .inl ⟨fun _ => k,by simpa using u,by simpa using b⟩
  exact .inr ⟨fun _ => k,by simpa using u.symm,by simp [d]⟩

theorem divides (hs : 0 < s) (hc : 3 ≤ c) :
    HasFold (Farey.kg (c*s) s hs) t (c*t+(c-2)) ↔ s ∣ t ∨ s ∣ t+1 := by
  rw [single hs hc le_rfl]
  simp only [Nat.sub_self,zero_mul,zero_le,and_true,true_and]
  exact or_congr ⟨fun ⟨k,h⟩ => ⟨k,h.symm⟩,fun ⟨k,h⟩ => ⟨k,h.symm⟩⟩ Iff.rfl

theorem miss (hs : 0 < s) (hc : 3 ≤ c) (h : ¬ s ∣ t) (k : ¬ s ∣ t+1) :
    c*t+(c-1) ≤ foldPrice (Farey.kg (c*s) s hs) t := by
  by_contra! y
  exact ((divides (t:=t) hs hc).mp (foldPrice.le.mp (by omega))).elim h k

end FracDenom.Whole
