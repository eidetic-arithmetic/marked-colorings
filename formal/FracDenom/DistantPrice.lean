/-
Transport of whole price sequences and marked minima through a
matching. Above the threshold a one-symbol window suffices.
-/
import FracDenom.DistantPalette

open SimpleGraph Finset
namespace FracDenom
open Rings

variable {V W U I Ω : Type} {p k g d s n m t : ℕ} {F : SimpleGraph V} {G : SimpleGraph U}
    {a : V} {b : I → V} {c : U} {r : I → U} {z : I → ℕ}

theorem Occurs.lift (h : Occurs F a b s n z) (u : V → U)
    (l : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω], Fintype.card Ω = n → LiftAt F id G u Ω s) :
    Occurs G (u a) (u ∘ b) s n z := by
  obtain ⟨Ω,i,j,f,hf,he⟩ := h
  obtain ⟨q,hq⟩ := l Ω hf f
  refine ⟨Ω,i,j,q,hf,fun x => ?_⟩
  simp only [Function.comp_apply,Fold.joint,← hq]
  exact he x

theorem Occurs.project (u : V → U) (h : Occurs G (u a) (u ∘ b) s n z)
    (l : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω], Fintype.card Ω = n → LiftAt G u F id Ω s) :
    Occurs F a b s n z := by
  obtain ⟨Ω,i,j,f,hf,he⟩ := h
  obtain ⟨q,hq⟩ := l Ω hf f
  refine ⟨Ω,i,j,q,hf,fun x => ?_⟩
  have h₁ : q.colors a = _ := (hq a).symm
  have h₂ : q.colors (b x) = _ := (hq (b x)).symm
  rw [Fold.joint,h₁,h₂]
  exact he x

namespace Distant.Mount
variable [Fintype U] [DecidableEq U] (B : Mount V W U p k g d) (F : SimpleGraph V)

theorem forward (hn : p*s ≤ k*n) (h : HasFold F s n) : HasFold (B.net F) s n := by
  classical
  obtain ⟨Ω,i,he,⟨f⟩⟩ := h
  obtain ⟨q,-⟩ := B.extend F (by rw [he]; exact hn) f
  exact ⟨Ω,i,he,⟨q⟩⟩

theorem grid (t : ℕ) : HasFold (B.net F) (k*t) (p*t) ↔ HasFold F (k*t) (p*t) := by
  classical
  refine ⟨?_,B.forward F (by exact le_of_eq (by ring))⟩
  rintro ⟨Ω,i,he,⟨f⟩⟩
  obtain ⟨q,-⟩ := B.back F he f
  exact ⟨Ω,i,he,⟨q⟩⟩

theorem occurs (hn : p*s ≤ k*n) (h : Occurs F a b s n z) :
    Occurs (B.net F) (B.tip a) (B.tip ∘ b) s n z :=
  h.lift B.tip (fun _ _ _ e => B.extend F (by rw [e]; exact hn))

theorem exact (a : V) (b : I → V) (t : ℕ) (z : I → ℕ) :
    Occurs (B.net F) (B.tip a) (B.tip ∘ b) (k*t) (p*t) z ↔ Occurs F a b (k*t) (p*t) z :=
  ⟨fun h => Occurs.project B.tip h (fun _ _ _ e => B.back F e),
   B.occurs F (le_of_eq (by ring))⟩

variable [Fintype V] [DecidableEq V]

theorem floor (v : V) (hk : 0 < k) (h : HasFold (B.net F) s m) : p*s ≤ k*m := by
  have h₁ := mul_le_mul_of_nonneg_right (B.lower_net F v) (Nat.cast_nonneg (α := ℝ) s)
  have h₂ := (h₁.trans (foldPrice.lower _ _)).trans (Nat.cast_le.mpr h.bound)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (m:ℝ)] at h₂
  exact_mod_cast h₂

theorem cheaper (a : V) (hk : Ratio p k) (hs : (n:ℝ) ≤ (p:ℝ)/k*s+1) (hl : m < n)
    (h : HasFold (B.net F) s m) : ∃ t, s = k*t ∧ m = p*t := by
  have hd := hk.den
  have hm : (m:ℝ)+1 ≤ n := by exact_mod_cast hl
  have hi : (m:ℝ) ≤ (p:ℝ)/k*s := le_of_add_le_add_right (hm.trans hs)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (m:ℝ)] at hi
  have he : k*m = p*s := le_antisymm (by exact_mod_cast hi) (B.floor F a hd h)
  obtain ⟨t,rfl⟩ : k ∣ s := hk.reduced.symm.dvd_of_dvd_mul_left (by
    rw [← he]; exact dvd_mul_right ..)
  exact ⟨t,rfl,Nat.eq_of_mul_eq_mul_left hd (he.trans (by ring))⟩

theorem price (v : V) (hk : Ratio p k) (hn : p*s ≤ k*foldPrice F s)
    (hs : (foldPrice F s:ℝ) ≤ (p:ℝ)/k*s+1) :
    foldPrice (B.net F) s = foldPrice F s := by
  apply (B.forward F hn (foldPrice.has F s)).bound.antisymm
  by_contra! hl
  generalize hm : foldPrice (B.net F) s = m at hl ⊢
  have hq := foldPrice.has (B.net F) s
  rw [hm] at hq
  obtain ⟨t,rfl,rfl⟩ := B.cheaper F v hk hs hl hq
  exact hl.not_ge (((B.grid F t).mp hq).bound)

theorem least (hk : Ratio p k) (hn : p*s ≤ k*n) (hs : (n:ℝ) ≤ (p:ℝ)/k*s+1)
    (e : LeastPalette F a b s z n) :
    LeastPalette (B.net F) (B.tip a) (B.tip ∘ b) s z n := by
  refine ⟨B.occurs F hn e.1,fun m h => ?_⟩
  by_contra! hl
  have hm : HasFold (B.net F) s m := by
    obtain ⟨Ω,i,_,f,hf,_⟩ := h
    exact ⟨Ω,i,hf,⟨f⟩⟩
  obtain ⟨t,rfl,rfl⟩ := B.cheaper F a hk hs hl hm
  exact hl.not_ge (e.2 _ ((B.exact ..).mp h))


theorem at_base (v : V) (hk : Ratio p k) :
    fracChromaticNumber (B.net F) = (p:ℝ)/k ↔ fracChromaticNumber F ≤ (p:ℝ)/k := by
  have hd := hk.den
  constructor
  · intro he
    obtain ⟨m,hm,⟨n,hf,hn⟩,_⟩ := small_tight_fold (B.net F)
    rw [he] at hn
    have hq : ((n+1:ℕ):ℝ) ≤ (p:ℝ)/k*m+1 := by rw [Nat.cast_add,Nat.cast_one,hn]
    obtain ⟨t,rfl,rfl⟩ := B.cheaper F v hk hq (Nat.lt_succ_self _) hf
    apply (((B.grid F t).mp hf).ratio hm).trans_eq
    rw [hn,mul_div_cancel_right₀ _ (by positivity)]
  · intro he
    obtain ⟨t,ht,⟨n,hf,hn⟩,_⟩ := small_tight_fold F
    have hq : (n:ℝ) ≤ (p:ℝ)/k*t := hn.trans_le (by gcongr)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (n:ℝ)] at hq
    have hh : HasFold F (k*t) (p*t) := (hf.mul k).pad (by exact_mod_cast hq)
    apply le_antisymm _ (B.lower_net F v)
    apply (((B.grid F t).mpr hh).ratio (Nat.mul_pos hd ht)).trans_eq
    push_cast
    field_simp

end Distant.Mount
end FracDenom
