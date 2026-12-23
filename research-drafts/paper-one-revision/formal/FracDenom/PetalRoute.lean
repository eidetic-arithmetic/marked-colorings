/-
Four steps suffice with arbitrary prescribed ends. The two
regions have different list sizes and the same spare count.
-/
import FracDenom.PetalCover
import FracDenom.BalanceTravel

open Finset
namespace FracDenom.Petal
open Halves Excess Balance

variable {Ω : Type} [DecidableEq Ω] {m k a b : ℕ}

theorem four [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (A P Q : State Ω k) (hp : meet A P = a) (hq : meet A Q = a)
    (ha : m ≤ a ∧ a ≤ 2*m) (hab : a+b = 2*m) :
    ∃ L : State Ω k, Hop A a b P L ∧ Hop A a b L Q := by
  let T := univ \ A.val
  have ht : T.card = 5*m := outside hn hk A
  have hd : Disjoint A.val T := disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  have hT (B : State Ω k) (h : meet A B = a) :
      (T ∩ B.val).card = k-a := by
    rw [show T ∩ B.val = B.val \ A.val by ext; simp [T,and_comm]]
    have e := card_sdiff_add_card_inter B.val A.val
    rw [B.property,inter_comm] at e
    unfold meet at h
    omega
  have un (B : State Ω k) : B.val = A.val ∩ B.val ∪ T ∩ B.val := by
    ext; simp [T]; tauto
  have h₁ := hT P hp
  have h₂ := hT Q hq
  unfold meet at hp hq
  obtain ⟨f,hf₀,hf₃,hf⟩ := travel (inter_subset_left (s₁ := A.val) (s₂ := P.val))
    (inter_subset_left (s₁ := A.val) (s₂ := Q.val)) hp hq (b := b) (n := 2) (r := m)
    (by rw [A.property]; omega) ((card_le_card sdiff_subset).trans (by omega))
  obtain ⟨g,hg₀,hg₃,hg⟩ := travel (inter_subset_left (s₁ := T) (s₂ := P.val))
    (inter_subset_left (s₁ := T) (s₂ := Q.val)) h₁ h₂ (b := k-b) (n := 2) (r := m)
    (by omega) ((card_le_card sdiff_subset).trans (by omega))
  have mid (i) (hi : i < 2) : (f i ∪ g i).card = k := by
    rw [card_union_of_disjoint (hd.mono (hf i hi).source (hg i hi).source),
      (hf i hi).size,(hg i hi).size]
    omega
  let L : State Ω k := ⟨_,mid 1 (by decide)⟩
  have hb : b ≤ k := by omega
  exact ⟨L,Balance.split (hf 0 (by decide)) (hg 0 (by decide)) hd hb rfl
      (by rw [hf₀,hg₀]; exact un _) rfl,
    Balance.split (hf 1 (by decide)) (hg 1 (by decide)) hd hb rfl rfl
      (by change Q.val = f 2 ∪ g 2; rw [hf₃,hg₃]; exact un _)⟩

end FracDenom.Petal
