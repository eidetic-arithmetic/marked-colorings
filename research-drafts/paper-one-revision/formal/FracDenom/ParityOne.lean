/-
Four full intervals and one positive interval isolate an
arbitrary single fold which is not a multiple of d.
-/
import FracDenom.ParitySignal

open Finset
namespace FracDenom.Parity

variable {s d q : ℕ}

def coins (d q : ℕ) : AddSubmonoid ℕ where
  carrier := {s | ∃ a b, s = d*a+q*b}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,e,rfl⟩
    exact ⟨a+c,b+e,by ring⟩

theorem first_coin : d ∈ coins d q := ⟨1,0,by simp⟩
theorem second_coin : q ∈ coins d q := ⟨0,1,by simp⟩

def four (d q : ℕ) : Finset ℕ := {d,d+q,2*q,3*q}
def rest (d q : ℕ) := AddSubmonoid.closure (four d q : Set ℕ)

theorem hit {s : ℕ} (h : s ∈ four d q) : s ∈ rest d q :=
  AddSubmonoid.subset_closure h

theorem first_rest : d ∈ rest d q := hit (by simp [four])

theorem below : rest d q ≤ coins d q := by
  apply AddSubmonoid.closure_le.mpr
  intro s h
  simp [four] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact first_coin
  · exact ⟨1,1,by simp⟩
  · exact ⟨0,2,by ring⟩
  · exact ⟨0,3,by ring⟩

theorem many (d q : ℕ) {b : ℕ} (hb : 2 ≤ b) : q*b ∈ rest d q := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b ≤ 3
    · interval_cases b <;> apply hit <;> simp [four,mul_comm]
    rw [show q*b = 2*q+q*(b-2) by
      rw [mul_comm 2,← mul_add,Nat.add_sub_of_le hb]]
    exact (rest d q).add_mem (hit (by simp [four])) (ih _ (by omega) (by omega))

theorem all_but (hs : s ∈ coins d q) (hne : s ≠ q) : s ∈ rest d q := by
  obtain ⟨a,b,rfl⟩ := hs
  by_cases h : 2 ≤ b
  · exact (rest d q).add_mem (multiples first_rest a) (many _ _ h)
  interval_cases b
  · simpa using multiples (first_rest (d := d) (q := q)) a
  cases a with
  | zero => simp at hne
  | succ a =>
    rw [Nat.mul_succ,mul_one,add_assoc]
    exact (rest d q).add_mem (multiples first_rest _) (hit (by simp [four]))

theorem missed (hd : 0 < d) (hq : 0 < q) (hm : ¬ d ∣ q) : q ∉ rest d q := by
  have hu (s) (h : s ∈ rest d q) : d ∣ s ∨ q < s := by
    unfold rest at h
    induction h using AddSubmonoid.closure_induction with
    | zero => exact Or.inl (dvd_zero _)
    | add a b _ _ hi hj =>
      rcases hi with ha|ha
      · rcases hj with hb|hb
        · exact Or.inl (dvd_add ha hb)
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    | mem y h =>
      simp [four] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact Or.inl (dvd_refl _)
      all_goals exact Or.inr (by omega)
  exact fun h => (hu q h).elim hm (lt_irrefl _)

theorem rest_iff (hd : 0 < d) (hq : 0 < q) (hm : ¬ d ∣ q) :
    s ∈ rest d q ↔ s ∈ coins d q ∧ s ≠ q :=
  ⟨fun h => ⟨below h,fun e => missed hd hq hm (e ▸ h)⟩,fun h => all_but h.1 h.2⟩

theorem least (h : d ≤ q) (hs : 0 < s) (he : s ∈ coins d q) : d ≤ s := by
  obtain ⟨a,b,rfl⟩ := he
  by_cases ha : a = 0
  · rw [ha,mul_zero,zero_add] at hs ⊢
    exact h.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun e => by simp [e] at hs))
  exact (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ha)).trans (Nat.le_add_right ..)

def five (hd : 0 < d) (hq : 0 < q) : Rows (coins d q) (rest d q) :=
  ⟨below,four d q,{q},rfl,by
    intro r hr
    simp [four] at hr
    omega,by
    intro r hr
    rw [mem_singleton.mp hr]
    exact ⟨hq,second_coin⟩,by
    intro s hs hu
    have he : s = q := by_contra fun hn => hu (all_but hs hn)
    exact ⟨q,mem_singleton_self _,0,(rest d q).zero_mem,by omega⟩⟩

theorem five_cost (hd : 0 < d) (hq : 0 < q) : (five hd hq).cost ≤ 5 := by
  change (four d q).card + ({q} : Finset ℕ).card ≤ 5
  unfold four
  have := card_insert_le d ({d+q,2*q,3*q} : Finset ℕ)
  have := card_insert_le (d+q) ({2*q,3*q} : Finset ℕ)
  have := card_insert_le (2*q) ({3*q} : Finset ℕ)
  rw [card_singleton]
  simp only [card_singleton] at *
  omega

end FracDenom.Parity
