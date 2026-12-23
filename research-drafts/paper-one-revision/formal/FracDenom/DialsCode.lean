/-
A code records both the number of bits and the cost of the tests.
These two resources have different effects on girth.
-/
import FracDenom.DialsSize
import FracDenom.DialsShort
import FracDenom.SoloRule

open Finset
namespace FracDenom.Dials
open Branch Radix Base3

variable {W : Type} {m n v u s z d t : ℕ} {F : Guard.Table}

structure Code (d : ℕ) (F : Guard.Table) where
  X : Type
  fin : Fintype X
  book : Book X
  small : book.Small d
  output : X
  exact : Guard.entry (fun _ => book.Good) output = F

attribute [instance] Code.fin

namespace Code

def bits (K : Code d F) := Fintype.card K.X

def cost (K : Code d F) := K.book.cost

theorem rule (K : Code d F) : Compiles d K.cost (fun _ => K.book.Good) :=
  ⟨K.book,K.small,le_rfl,fun _ _ => Iff.rfl⟩

theorem sample (K : Code d F) :
    F s z ↔ ∃ σ, K.book.Good (s := s) σ ∧ tally σ (fun a => a K.output = true) = z := by
  have h := congrFun (congrFun K.exact s) z
  rw [← h]
  unfold Guard.entry
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  have he : tally σ (fun a => a K.output = true) = (univ.filter fun i => σ i K.output = true).card := by
    unfold tally
    congr 3
  rw [he]

theorem of_rule [Fintype W] {R : Rule W} (h : Compiles d t R) (w : W)
    (hf : Guard.entry R w = F) :
    ∃ K : Code d F, K.bits = Fintype.card W ∧ K.cost ≤ t := by
  obtain ⟨L,hl,hc,he⟩ := h
  have heq : (fun _ => L.Good) = R := funext fun s => funext fun σ => propext (he s σ)
  refine ⟨⟨W,inferInstance,L,hl,w,?_⟩,rfl,hc⟩
  rw [heq,hf]

theorem timer (K : Code 6 (ray 1 v)) (ho : v%2 = 1) :
    Solo.Timer K.book K.output v := by
  refine ⟨ho,K.sample.mp ⟨1,mul_one _,mul_one _⟩,?_⟩
  intro s σ hσ
  obtain ⟨w,hs,hw⟩ := K.sample.mpr ⟨σ,hσ,rfl⟩
  rwa [← hw,one_mul]

end Code

theorem encode (hu : u ≤ v) (hv : 0 < v) (he : m*m = n+1) (hc : 24*forcingSize v ≤ (↑(n+1:ℕ):ℝ)) :
    v < (n+1)^(n+1) ∧
    ∃ K : Code 6 (ray u v), K.bits ≤ 33*m ∧ K.cost ≤ 18000*(n+1) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at he
  have hn : 24 ≤ n+1 := by
    exact_mod_cast (show (24:ℝ) ≤ (↑(n+1:ℕ):ℝ) from by linarith [forcingSize_ge_one v])
  by_cases h : 16 ≤ v
  · obtain ⟨k,p,hk,hp,ha,hv',hb⟩ := choose h
    obtain ⟨G⟩ := exists_grid hk
    have hle : p+1 ≤ n+1 := by exact_mod_cast hb.trans hc
    have hj : 2^k ≤ m := by
      have hh : 2^k*2^k ≤ m*m := by rw [hk,he]; exact hle
      nlinarith
    have hd : v < (p+1)^(p+2) := hv'.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hf : Guard.entry (ratio G u v) none = ray u v :=
      funext fun s => funext fun z => propext (table G hp ha hu hd s z)
    obtain ⟨K,hb,hc'⟩ := Code.of_rule (compile_ratio G u v) none hf
    refine ⟨hv'.trans_le (power_mono hle (by omega)),K,?_,?_⟩
    · rw [hb,letters_card,half_card]; omega
    · rw [half_card] at hc'
      exact hc'.trans ((ratio_le hk).trans (Nat.mul_le_mul_left _ hle))
  · have hshort := Short.compile_path (v := v) ⟨1,Nat.succ_lt_succ hv⟩
    have hcost := hshort.weaken (show 2 ≤ 6 by decide)
      (show budget 2 + (budget 2 + v*(budget 2 + 2*budget 2)) ≤ 18000*(n+1) by
        rw [show budget 2 = 25 by decide]; omega)
    obtain ⟨K,hb,hc'⟩ := Code.of_rule hcost _ (Short.table hv hu)
    rw [Fintype.card_fin] at hb
    exact ⟨(show v < (n+1)^1 by rw [pow_one]; omega).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega)),K,by omega,hc'⟩

end FracDenom.Dials
