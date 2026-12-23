/-
All possible losses of tightness between two finite graphs.
One matching with no detectable proper subfamily suffices,
on every sufficiently large order.
-/
import FracDenom.ParityNamed

open SimpleGraph Finset
namespace FracDenom.Parity
open Diagram

variable {S T : AddSubmonoid ℕ} {E : Set ℕ} {j d B N : ℕ}

theorem Rows.built (C : Rows S T) (hd : 0 < d) (ht : d ∈ T)
    (hb : ∀ r ∈ C.full, r ≤ B) (hc : ∀ r ∈ C.extra, r ≤ B)
    (hn : 1000*(Tray.budgetN C.cost 1 B d + (j:ℝ) + 2) ≤ (N:ℝ)) :
    Built S T j N := by
  have hl : (N:ℝ) < 1000*((N/1000:ℕ):ℝ)+1000 := by
    exact_mod_cast (show N < 1000*(N/1000)+1000 by omega)
  have hp : 0 ≤ Tray.budgetN C.cost 1 B d := by
    unfold Tray.budgetN
    have : 0 ≤ Base3.forcingSize B := le_trans zero_le_one (Base3.forcingSize_ge_one _)
    have : 0 ≤ Base3.forcingSize d := le_trans zero_le_one (Base3.forcingSize_ge_one _)
    positivity
  have hj : (j:ℝ)+2 ≤ ((N/1000:ℕ):ℝ) := by
    have ha : j+2 ≤ N/1000 := (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
      (by exact_mod_cast (show ((j:ℝ)+2)*1000 ≤ N by linarith))
    exact_mod_cast ha
  obtain ⟨V,i,k,G,x,y,hv,h⟩ := C.signal hd ht hb hc
    (show Tray.budgetN C.cost 1 B d ≤ ((N/1000:ℕ):ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hj' : j+2 ≤ N/1000 := by exact_mod_cast hj
  exact grow h hv (by omega) (by omega)

theorem all_large (hu : T ≤ S) (hd : 0 < d) (ht : d ∈ T) (j : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, Built S T j N := by
  obtain ⟨C,_⟩ := catalog hu hd ht
  let B := (C.full ∪ C.extra).sup id
  obtain ⟨n,hn⟩ := exists_nat_ge (1000*(Tray.budgetN C.cost 1 B d + (j:ℝ) + 2))
  refine ⟨n,fun N he => C.built hd ht ?_ ?_ (hn.trans (Nat.cast_le.mpr he))⟩
  · exact fun _ h => le_sup (f := id) (mem_union.mpr (Or.inl h))
  · exact fun _ h => le_sup (f := id) (mem_union.mpr (Or.inr h))

def Loss (E : Set ℕ) :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : DecidableEq V) (_ : DecidableEq W)
    (G : SimpleGraph V) (H : SimpleGraph W),
    ∀ s, s ∈ E ↔ TightFold G s ∧ ¬ TightFold H s

theorem Loss.difference (h : Loss E) : Difference E := by
  obtain ⟨V,W,i,k,_,_,G,H,he⟩ := h
  obtain ⟨s,hs,hg,_⟩ := small_tight_fold G
  obtain ⟨t,ht,hh,_⟩ := small_tight_fold H
  refine ⟨tightScales G,tightScales G ⊓ tightScales H,inf_le_left,
    ⟨s*t,⟨multiples hg t,?_⟩,Nat.mul_pos hs ht⟩,fun a => ?_⟩
  · rw [mul_comm]; exact multiples hh s
  rw [he]
  change _ ↔ TightFold G a ∧ ¬(TightFold G a ∧ TightFold H a)
  tauto

def Uniform (E : Set ℕ) (j : ℕ) :=
  ∃ S T : AddSubmonoid ℕ, T ≤ S ∧ (∃ d ∈ T, 0 < d) ∧
    (∀ s, s ∈ E ↔ s ∈ S ∧ s ∉ T) ∧ ∃ N₀, ∀ N ≥ N₀, Built S T j N

theorem Uniform.loss (hj : 0 < j) (h : Uniform E j) : Loss E := by
  obtain ⟨S,T,hu,⟨d,ht,hp⟩,he,N,hN⟩ := h
  obtain ⟨V,i,k,G,e,_,hw⟩ := hN N le_rfl
  have ha : (∅ : Finset (Fin j)) ≠ univ := by
    intro hh
    have := mem_univ (⟨0,hj⟩ : Fin j)
    rw [← hh] at this
    exact notMem_empty _ this
  refine ⟨V,V,i,i,k,k,Diagram.select G e ∅,Diagram.select G e univ,fun s => ?_⟩
  rw [he,hw.scales hp (hu ht) ht,hw.scales hp (hu ht) ht]
  unfold live
  tauto

theorem classify (hj : 0 < j) :
    (Loss E ↔ GoodLoss E ∧ Available E) ∧ (Loss E ↔ Uniform E j) := by
  have toU : Difference E → Uniform E j := by
    rintro ⟨S,T,hu,⟨d,ht,hp⟩,he⟩
    exact ⟨S,T,hu,⟨d,ht,hp⟩,he,all_large hu hp ht j⟩
  exact ⟨⟨fun h => criterion.mp h.difference,fun h => (toU (criterion.mpr h)).loss hj⟩,
    ⟨fun h => toU h.difference,Uniform.loss hj⟩⟩

theorem finite_loss (hf : E.Finite) : Loss E ↔ GoodLoss E := by
  rw [← finite_criterion hf,criterion]
  exact (classify one_pos).1

end FracDenom.Parity
