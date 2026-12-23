/-
An exact finite formula for a subadditive price sequence. It is enough
to know that each positive price can be assembled using one bounded
piece and a shorter minimum solution.
-/
import FracDenom.ChainBound

namespace FracDenom

structure PriceSeries (p : ℕ → ℕ) : Prop where
  zero : p 0 = 0
  add : ∀ x y, p (x+y) ≤ p x + p y

namespace PriceSeries
variable {p : ℕ → ℕ} {s t u q B : ℕ} {c : ℝ}

def Slice (p : ℕ → ℕ) (s t : ℕ) := t ≤ s ∧ p s = p t + p (s-t)

def Pieces (p : ℕ → ℕ) (B : ℕ) :=
  ∀ s, 0 < s → ∃ t, Slice p s t ∧ t < s ∧ s ≤ t+B

theorem Slice.flip (h : Slice p s t) : Slice p s (s-t) := by
  obtain ⟨he,he'⟩ := h
  exact ⟨by omega,by rw [Nat.sub_sub_self he,add_comm]; exact he'⟩

variable (h : PriceSeries p)
include h

theorem refl (s) : Slice p s s := ⟨le_rfl,by rw [Nat.sub_self,h.zero,add_zero]⟩

theorem trans (hs : Slice p s t) (ht : Slice p t u) : Slice p s u := by
  obtain ⟨hle,hs⟩ := hs
  obtain ⟨hle',ht⟩ := ht
  have h1 := h.add u (s-u)
  have h2 := h.add (t-u) (s-t)
  rw [Nat.add_sub_of_le (hle'.trans hle)] at h1
  rw [show t-u+(s-t) = s-u by omega] at h2
  exact ⟨hle'.trans hle,by omega⟩

theorem residue (hb : Pieces p B) (hq : 0 < q) (s : ℕ) :
    ∃ t, Slice p s t ∧ q ∣ s-t ∧ t ≤ (q-1)*B := by
  classical
  have he : ∃ t, Slice p s t ∧ q ∣ s-t := ⟨s,h.refl s,by simp⟩
  let t := Nat.find he
  obtain ⟨ht,hd⟩ : Slice p s t ∧ q ∣ s-t := Nat.find_spec he
  refine ⟨t,ht,hd,labelled_descent id (· % q) (Slice p t) (Slice p) h.refl
    (fun _ _ _ => h.trans) (fun _ => Nat.mod_lt _ hq) (fun _ _ _ k => k.1)
    ?_ ?_ t (h.refl _)⟩
  · intro x y hx _ hy hlt heq
    change y < x at hlt
    have hu := h.trans hx hy.flip
    have hv : q ∣ x-y := (Nat.modEq_iff_dvd' hy.1).mp heq
    have hw : q ∣ s-(t-(x-y)) := by
      rw [show s-(t-(x-y))=s-t+(x-y) by have := ht.1; have := hu.1; omega]
      exact dvd_add hd hv
    have hm : t ≤ t-(x-y) := Nat.find_min' he ⟨h.trans ht hu.flip,hw⟩
    have := hu.1
    omega
  · intro x hx hp
    obtain ⟨y,hy,hl,hb'⟩ := hb x hp
    exact ⟨y,h.trans hx hy,hy,hl,hb'⟩

theorem mult_le (k n : ℕ) : p (k*n) ≤ k*p n := by
  induction k with
  | zero => simp [h.zero]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (h.add _ _).trans (Nat.add_le_add_right ih _)

theorem step (hb : Pieces p B) (hq : 0 < q) (hB : 0 < B)
    (hc : ∀ n : ℕ, c*n ≤ p n) (ht : (p q : ℝ) = c*q)
    (hs : (q-1)*(B-1) ≤ s) :
    p (s+q) = p s + p q := by
  obtain ⟨t,⟨hle,he⟩,hd,hb'⟩ := h.residue hb hq (s+q)
  have hlo : (q-1)*B < s+q := by
    have hi : (q-1)*B = (q-1)*(B-1)+(q-1) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel hB]
    omega
  obtain ⟨k,hk⟩ := hd
  cases k with
  | zero => simp only [mul_zero] at hk; omega
  | succ k =>
    have hl : (k+1)*p q ≤ p (s+q-t) := by
      have hv := hc (s+q-t)
      rw [hk,Nat.cast_mul,← mul_assoc,← ht,mul_comm] at hv
      rw [hk]
      exact_mod_cast hv
    rw [Nat.mul_succ] at hk
    rw [Nat.succ_mul] at hl
    have hi := h.add t (k*q)
    rw [show t+k*q = s by rw [mul_comm k]; omega] at hi
    have := h.mult_le k q
    exact le_antisymm (h.add _ _) (by omega)

end PriceSeries
end FracDenom
