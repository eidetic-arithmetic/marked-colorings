/-
Keep a row on the positions selecting its address.
All other positions pay exactly one toward the quota.
-/
import FracDenom.TrayInterval

open Finset
namespace FracDenom.Tray
open Branch
noncomputable section
open Classical

variable {X W : Type} {d s : ℕ}

def gate (a b : W) : Test W := fun f => bit a f ∧ bit b f

def keep (a b : W) (e : X → W) (p : Test X) : Test W :=
  fun f => gate a b f ∧ p (f ∘ e)

def lift (a b : W) (e : X → W) (T : Term X) : Term W :=
  insert (a,true) (insert (b,true) (T.image fun i => (e i.1,i.2)))

theorem hit_lift (a b : W) (e : X → W) (T : Term X) :
    hit (lift a b e T) = keep a b e (hit T) := by
  ext f
  simp only [hit,lift,keep,gate,bit,forall_mem_insert,forall_mem_image,Function.comp_apply,and_assoc]

def mask (a b : W) (e : X → W) (L : Row X) : Rule W := fun _ σ =>
  tally σ (gate a b) ≤ ∑ i, tally σ (keep a b e (hit (L.body i)))

theorem compile_mask (a b : W) (e : X → W) (L : Row X) (h : L.Small d) :
    Compiles (d+2) (7*(3*L.n+1)) (mask a b e L) := by
  let T : Option (Option (Fin L.n)) → Term W
    | none => {(a,false)}
    | some none => {(a,true),(b,false)}
    | some (some i) => lift a b e (L.body i)
  have ht (i) : (T i).card ≤ d+2 := by
    rcases i with _|(_|i)
    · simp [T]
    · exact (card_insert_le ..).trans (by simp)
    · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
        (Nat.succ_le_succ (card_image_le.trans (h i)))))
  have hc : 3*Fintype.card (Option (Option (Fin L.n)))+1 ≤ 7*(3*L.n+1) := by
    rw [Fintype.card_option,Fintype.card_option,Fintype.card_fin]; omega
  refine ((terms T ht).weaken le_rfl hc).iff ?_
  intro s σ
  have ha : hit ({(a,false)} : Term W) = fun f => f a = false := Guard.sing _ _
  have hb : hit ({(a,true),(b,false)} : Term W) = fun f => f a = true ∧ f b = false := by
    ext; simp [hit]
  have hh : tally σ (fun f => f a = false) + tally σ (fun f => f a = true ∧ f b = false)
      + tally σ (gate a b) = s := by
    rw [tally_sum,tally_sum,tally_sum,← sum_add_distrib,← sum_add_distrib]
    refine Eq.trans ?_ (show (∑ _ : Fin s, 1) = s by simp)
    exact sum_congr rfl fun i _ => by cases h₁ : σ i a <;> cases h₂ : σ i b <;>
      simp [h₁,h₂,gate,bit]
  simp only [Fintype.sum_option,T,ha,hb,hit_lift,mask]
  omega

def select (a b : W) (e : X → W) (K : Book X) : Rule W :=
  fun s σ => ∀ i, mask a b e (K.row i) s σ

theorem compile_select (a b : W) (e : X → W) {K : Book X} (h : K.Small d) :
    Compiles (d+2) (7*K.cost) (select a b e K) := by
  have hh := Guard.assemble (fun i => mask a b e (K.row i)) (fun i => 7*(3*(K.row i).n+1))
    fun i => compile_mask a b e _ (h i)
  rw [← mul_sum] at hh
  exact hh

theorem sublist (a b : W) (e : X → W) (σ : Fin s → W → Bool) :
    ∃ τ : Fin (tally σ (gate a b)) → X → Bool,
      ∀ p : Test X, tally τ p = tally σ (keep a b e p) := by
  let η (i : Fin s) := Guard.set (W := Unit) (fun _ => false) (σ i ∘ e)
    (decide (gate a b (σ i))) false false
  have hv (i) : Guard.active (η i) ↔ gate a b (σ i) := by
    simp [Guard.active,Guard.aux,η,Guard.set]
  have he : tally η Guard.active = tally σ (gate a b) := Guard.same_tally hv
  rw [← he]
  obtain ⟨τ,hτ⟩ := Guard.sublist η
  refine ⟨τ,fun p => (hτ p).trans (Guard.same_tally fun i => ?_)⟩
  rw [hv]
  rfl

theorem read {a b : W} {e : X → W} {σ : Fin s → W → Bool} {K : Book X}
    (h : select a b e K s σ) :
    ∃ τ : Fin (tally σ (gate a b)) → X → Bool, K.Good τ ∧
      ∀ p : Test X, tally τ p = tally σ (keep a b e p) := by
  obtain ⟨τ,ht⟩ := sublist a b e σ
  refine ⟨τ,fun i => ?_,ht⟩
  unfold Row.Good
  simp_rw [ht]
  exact h i

end
end FracDenom.Tray
