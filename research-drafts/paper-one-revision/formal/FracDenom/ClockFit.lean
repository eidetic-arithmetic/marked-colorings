/-
The initial palette block covers every other budget strictly above the odd-cycle price.
-/
import FracDenom.ClockOmit

open Finset SimpleGraph
namespace FracDenom.OddPal
open Swing Interpolation Rings

variable {h a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

theorem fit (hp : 3 ≤ h) (hs : s ≤ p) (he : s ≠ fold h b) (hn : period h*s < h*n) :
    HasFold (trial h b p) s n := by
  let a := s/h
  have ha : a ≤ p := (Nat.div_le_self _ _).trans hs
  have ht : h*a ≤ s := Nat.mul_div_le _ _
  have hu : s < h*(a+1) := Nat.lt_mul_div_succ _ (by omega)
  have hb : 2*s+a+1 ≤ n := by
    apply Nat.succ_le_of_lt
    apply Nat.lt_of_mul_lt_mul_left (a := h)
    rw [mul_add,show h*(2*s) = 2*h*s by ring]
    unfold period at hn
    rw [add_mul,one_mul] at hn
    omega
  have hv : s ≤ fold h a := by
    unfold fold
    rw [Nat.mul_succ] at hu
    omega
  apply HasFold.pad _ hb
  by_cases hh : a = b
  · rw [← hh] at he ⊢
    exact descend (by omega) (under hp ha)
  have hw := offered h ha hh
  rw [width] at hw
  exact descend hv hw

theorem one (hp : 3 ≤ h) (hv : h*n = period h*t+1) :
    ∃ b, t = fold h b ∧ n = size h b := by
  have hi : h*(2*t)+t+1 = h*n := by rw [hv,period]; ring
  have ht : 2*t < n := by
    by_contra! he
    have := Nat.mul_le_mul_left h he
    omega
  obtain ⟨b,hb⟩ : ∃ b, n = 2*t+(b+1) := ⟨n-2*t-1,by omega⟩
  rw [hb,mul_add h _ (b+1),Nat.mul_succ] at hi
  have hf : t = fold h b := by unfold fold; omega
  exact ⟨b,hf,by rw [hb,hf,width]⟩

theorem implication (hp : 3 ≤ h) {H : Finset (ℕ × ℕ)}
    (hh : ∀ z ∈ H, period h*z.1 < h*z.2) (hv : h*n = period h*t+1) :
    Pentagon.Entails H t n ↔ (t,n) ∈ H := by
  refine ⟨fun he => ?_,fun hm _ _ _ hu => hu _ hm⟩
  obtain ⟨b,rfl,rfl⟩ := one hp hv
  by_contra hn
  let p := H.sup Prod.fst
  apply failure hp b p
  apply he _ inferInstance
  intro u hu
  have hw := hh u hu
  by_cases e : u.1 = fold h b
  · have hg : u.2 ≠ size h b :=
      fun hc => hn ((Prod.ext e hc : u = (fold h b,size h b)) ▸ hu)
    rw [e] at hw ⊢
    apply (spare h b p).pad
    have hs : size h b ≤ u.2 := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < h)
    omega
  exact fit hp (Finset.le_sup (f := Prod.fst) hu) e hw

theorem gap_at (hp : 3 ≤ h) (hf : Price f) (hh : ∀ s, 0 < s → period h*s < h*f s)
    (ht : h*f t = period h*t+1) : Erasure.Gap f t := by
  obtain ⟨b,rfl,hn⟩ := one hp ht
  obtain ⟨p,hp',hs⟩ := Erasure.choose_step hf (fold h b)
  refine ⟨_,inferInstance,trial h b (2*p),?_,fun s he => ?_⟩
  · rw [hn,← not_le,foldPrice.le]
    exact failure hp _ _
  refine hs.extend (Erasure.singleton hp') _ ?_ s (mt mem_singleton.mp he)
  intro i hi hl he
  exact (fit hp hl.le (mt mem_singleton.mpr he) (hh i hi)).bound

theorem independent (hp : 3 ≤ h) (hf : Price f) (hh : ∀ s, 0 < s → period h*s < h*f s)
    (he : ∀ t ∈ E, h*f t = period h*t+1) : Universal f E := by
  refine (Low.unrestricted ..).mpr ⟨?_,hf,fun t ht => gap_at hp hf hh (he _ ht)⟩
  have hu := hh 1 Nat.one_pos
  by_contra! hn
  have hv := Nat.mul_le_mul_left h (show f 1 ≤ 2 by omega)
  unfold period at hu; omega

end FracDenom.OddPal
