/-
A trial system with one designated output. Its common real value is
p/q and a batch of q trials has exactly p successes.
-/
import FracDenom.Corner

open Finset SimpleGraph
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Base3 Sectors WalshCircuit.DigitBank
variable {W C E : Type} {p q : ℕ}

structure Pins (Y : Sys W C E) (w : W) (p q : ℕ) : Prop where
  value : ∀ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (σ : Ω → W → Bool),
    Y.Meets μ σ → mass μ σ w = (p : ℝ) / q
  exact : ∃ σ : Fin q → W → Bool, Batch Y σ ∧ freq σ w = p

namespace Unary
variable (hq : 0 < q)

def one : Fin (q+1) := ⟨1,by omega⟩

def prog : Count.Prog (Fin (q+1)) :=
  ⟨[],List.ofFn fun i : Fin q => (i.castSucc,one hq,i.succ),[Fin.last q],[0]⟩

lemma sol : (prog hq).Sol q Fin.val := by
  refine ⟨⟨by simp [prog],?_,by simp [prog],by simp [prog]⟩,fun i => ⟨by omega,by omega⟩⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rfl

lemma read {x : Fin (q+1) → ℝ} (hx : (prog hq).Sol 1 x) (j : Fin (q+1)) :
    x j = (j.val : ℝ) / q := by
  have step (i : Fin q) : x i.castSucc + x (one hq) = x i.succ :=
    hx.1.2.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have he (i : Fin (q+1)) : x i = i.val * x (one hq) := by
    induction i using Fin.induction with
    | zero => simpa using hx.1.2.2.2 0 (by simp [prog])
    | succ i ih =>
      rw [← step,ih]
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]; ring
  have hf := hx.1.2.2.1 (Fin.last q) (by simp [prog])
  rw [he,Fin.val_last] at hf
  have hu : x (one hq) = 1 / q := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  rw [he,hu]; ring

theorem pins (hp : p ≤ q) :
    Pins (SectorProg.sys (prog hq)) (SectorProg.wv ⟨p,by omega⟩) p q := by
  obtain ⟨ho,hc,he⟩ := SectorProg.complete _ (sol hq)
  exact ⟨fun _ _ _ _ h => read hq (SectorProg.sound _ h) ⟨p,by omega⟩,
    ⟨_,⟨ho,hc⟩,he ⟨p,by omega⟩⟩⟩

theorem card : Fintype.card (Tab (SectorProg.PW (prog hq))
    (SectorProg.PC (prog hq)) (SectorProg.PE (prog hq)) × Fin 3) = 24 + 45*q := by
  simp only [Tab,Wire,SectorProg.PW,SectorProg.PC,SectorProg.PE,prog,
    List.length_nil,List.length_cons,List.length_ofFn,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_unit,Fintype.card_bool,Fintype.card_fin]
  omega

end Unary

open Classical in
theorem pinned (p q : ℕ) (hq : 0 < q) (hp : p ≤ q) :
    ∃ (W C E : Type) (_ : Fintype W) (_ : Fintype C) (_ : Fintype E)
      (Y : Sys W C E) (w : W), Pins Y w p q ∧
      (Fintype.card (Tab W C E × Fin 3) : ℝ) ≤ 756000 * forcingSize q := by
  by_cases hlarge : 4 ≤ q
  · obtain ⟨h,hr,hrq,hsmall,hlog⟩ := exists_radix q hlarge
    obtain ⟨σ,hok,hc,ht⟩ := pair_complete h p q hr hrq hp hsmall
    have hpin : Pins (pairSystem h p q) (pairOut h p q) p q :=
      ⟨fun Ω _ μ τ => pair_sound h p q μ τ hq hp hsmall,σ,⟨hok,hc⟩,ht⟩
    refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,_,_,hpin,?_⟩
    have hb : (Fintype.card (Tab (pairW h p q) (pairC h p q) (pairE h p q) × Fin 3) : ℝ) ≤
        63000 * ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast pair_card h p q
    exact hb.trans (by linarith)
  · refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,_,_,Unary.pins hq hp,?_⟩
    rw [Unary.card]
    have hq3 : (q : ℝ) ≤ 3 := by exact_mod_cast (show q ≤ 3 by omega)
    push_cast; linarith [forcingSize_ge_one q]

end FracDenom.Direct
