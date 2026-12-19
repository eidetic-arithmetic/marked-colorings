/-
The last exceptional order, the least shift, and the smallest bound on
pieces for the consecutive pair of generators. The shifted recursion
fails at the last hole for every positive shift.
-/
import FracDenom.AdjacentOrders

open SimpleGraph
namespace FracDenom.AdjacentOrders

variable {q s d t w T M : ℕ}

lemma left (q : ℕ) : Good q q := ⟨0,1,by decide,by simp⟩
lemma right (q : ℕ) : Good q (q+1) := ⟨1,1,le_rfl,by simp⟩

theorem Good.le (h : Good q s) (hs : 0 < s) : q ≤ s := by
  obtain ⟨z,u,hu,rfl⟩ := h
  have he : 0 < u := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hs
    omega
  exact (Nat.le_mul_of_pos_right q he).trans (Nat.le_add_right _ _)

lemma Good.plus (h : Good q s) : Good q (s+q) := by
  obtain ⟨z,u,hu,rfl⟩ := h
  exact ⟨z,u+1,by omega,by rw [Nat.mul_succ]; omega⟩

lemma Good.cut (h : Good q s) (hs : 0 < s) :
    ∃ t, Good q t ∧ (s = t+q ∨ s = t+(q+1)) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨v,rfl⟩ := generators.mp hz
  cases v with
  | succ v => exact ⟨q*v+(q+1)*z,⟨z,generators.mpr ⟨v,rfl⟩⟩,Or.inl (by ring)⟩
  | zero =>
    cases z with
    | zero => simp at hs
    | succ z => exact ⟨(q+1)*z,⟨z,generators.mpr ⟨0,by simp⟩⟩,Or.inr (by ring)⟩

lemma beyond (hq : 0 < q) (hs : (q-1)*q ≤ s) : Good q s :=
  (good_iff hq).mpr ((Nat.le_sub_one_of_lt (Nat.mod_lt _ hq)).trans
    ((Nat.le_div_iff_mul_le hq).mpr hs))

lemma last_hole (hq : 2 ≤ q) : ¬ Good q ((q-1)*q-1) := by
  have hp : 0 < q := by omega
  have he : (q-1)*q-1 = q*(q-2)+(q-1) := by
    rw [show q-1 = q-2+1 by omega, Nat.succ_mul, mul_comm q]
    omega
  rw [good_iff hp,he,Nat.mul_add_mod,Nat.mod_eq_of_lt (show q-1<q by omega)]
  have hd : (q*(q-2)+(q-1))/q < q-1 := by
    rw [Nat.div_lt_iff_lt_mul hp,show q-1=q-2+1 by omega,Nat.succ_mul,mul_comm q]
    omega
  exact Nat.not_le.mpr hd

namespace Example
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : Example G q)
include h

theorem yes (hg : Good q s) : foldPrice G s = 3*s := by
  rw [h.cost]; simp [price,(good_iff h.pos).mp hg]

theorem no (hg : ¬ Good q s) : foldPrice G s = 3*s+1 := by
  rw [h.cost]; simp [price,mt (good_iff h.pos).mpr hg]

theorem tight : TightFold G s ↔ Good q s := by
  rw [foldPrice.tight_iff,h.chi]
  by_cases hg : Good q s
  · simp [h.yes hg,hg]
  · simp [h.no hg,hg]

theorem first : FirstFold G q :=
  ⟨h.pos,h.tight.mpr (left _),fun _ hs ht => (h.tight.mp ht).le hs⟩

theorem gcd : tightGcd G = 1 := by
  have h1 := (h.tight.mpr (left q)).gcd
  have h2 := (h.tight.mpr (right q)).gcd
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).mp h2)

theorem pieces : PriceSeries.Pieces (foldPrice G) (q+1) := by
  intro s hs
  have hp := h.pos
  by_cases he : s ≤ q+1
  · exact ⟨0,⟨Nat.zero_le _,by simp [(foldPrice.series G).zero]⟩,hs,by omega⟩
  by_cases hg : Good q s
  · obtain ⟨t,ht,e⟩ := hg.cut hs
    refine ⟨t,⟨by omega,?_⟩,by omega,by omega⟩
    have hd : Good q (s-t) := by
      rcases e with rfl|rfl
      · simpa using left q
      · simpa using right q
    rw [h.yes hg,h.yes ht,h.yes hd]
    omega
  · have h' : ¬ Good q (s-q) := fun ht => hg (by
      simpa only [Nat.sub_add_cancel (show q ≤ s by omega)] using ht.plus)
    refine ⟨s-q,⟨by omega,?_⟩,by omega,by omega⟩
    rw [Nat.sub_sub_self (by omega : q ≤ s),h.no hg,h.no h',h.yes (left _)]
    omega

theorem least_pieces (hq : 2 ≤ q) (hb : PriceSeries.Pieces (foldPrice G) M) :
    q+1 ≤ M := by
  obtain ⟨t,⟨hle,he⟩,ht,hb'⟩ := hb (q+1) (by omega)
  rw [h.yes (right q)] at he
  by_contra! hl
  have hh : ¬ Good q t ∨ ¬ Good q (q+1-t) := by
    by_contra! h'
    have := h'.1.le (by omega)
    have := h'.2.le (by omega)
    omega
  have hmin (n) : 3*n ≤ foldPrice G n := by rw [h.cost]; exact Nat.le_add_right ..
  rcases hh with h1|h2
  · rw [h.no h1] at he; have := hmin (q+1-t); omega
  · rw [h.no h2] at he; have := hmin t; omega

theorem onset (hq : 2 ≤ q) (hd : 0 < d) :
    Shifts (foldPrice G) T d w ↔ (q-1)*q ≤ T ∧ w = 3*d := by
  constructor
  · intro hw
    have he := (foldPrice.necessary hw).1
    rw [h.chi] at he
    have hv : w = 3*d := by exact_mod_cast he
    refine ⟨?_,hv⟩
    by_contra! hT
    have hp := hw ((q-1)*q-1) (by omega)
    rw [h.no (last_hole hq),h.yes (beyond h.pos (by omega)),hv] at hp
    omega
  · rintro ⟨ht,rfl⟩ s hs
    rw [h.yes (beyond h.pos (by omega)),h.yes (beyond h.pos (by omega)),Nat.mul_add]

end Example
end FracDenom.AdjacentOrders
