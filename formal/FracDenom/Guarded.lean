/-
A control and a conditional reading preserve the entire trial system
at optimum, and allow every vector of counts with one extra symbol.
-/
import FracDenom.Conditional

open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace FracDenom.Direct
open Sectors
variable {W C E V D F Ω : Type} [Fintype Ω] {L s : ℕ}

lemma uniform_batch {Y : Sys W C E} {τ : Fin s → W → Bool}
    (h : Y.Meets (fun _ : Fin s => 1 / (s : ℝ)) τ) (hs : 1 ≤ s) : Batch Y τ := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨fun i => h.ok i (by positivity),fun e => ?_⟩
  have he : mass (fun _ : Fin s => 1 / (s : ℝ)) τ (Y.eqn e).1 =
      mass (fun _ : Fin s => 1 / (s : ℝ)) τ (Y.eqn e).2 := h.count e
  rw [uniform_mass,uniform_mass] at he
  exact_mod_cast (div_left_inj₀ hp.ne').mp he

theorem freq_le (σ : Fin s → W → Bool) (w : W) : freq σ w ≤ s :=
  (card_filter_le _ _).trans (by simp)

namespace Conditional
variable (Y : Sys W C E) {Z : Sys V D F} {u v : V} (h : Control Z u v L)

def link (u v : V) : Bool → Bit W × V
  | false => (off,u)
  | true => (gate,v)

def guarded (Z : Sys V D F) (u v : V) := combine (sys Y) Z (link u v)
abbrev display (w : W) : Bit W ⊕ V := .inl (y w)

theorem display_injective : Function.Injective (display (V := V) (W := W)) := by
  intro w z hw
  simpa [display,y] using hw

include h

theorem project {p : Ω → ℝ} {σ : Ω → Bit W ⊕ V → Bool}
    (hm : (guarded Y Z u v).Meets p σ) : Y.Meets p (fun o => σ o ∘ display) := by
  obtain ⟨hy,hz,hl⟩ := (combine_meets _ _ _ _ _).mp hm
  let τ := fun o => σ o ∘ Sum.inl
  have h0 : mass p τ off = 0 :=
    (mass_zero hy.nonneg _).mpr fun o ho => ((ok _ _).mp (hy.ok o ho)).2.1
  have hg : mass p τ gate = 0 :=
    (hl true).trans (h.sound _ _ _ _ hz ((hl false).symm.trans h0))
  have he (o) (ho : p o ≠ 0) := locked Y (hy.ok o ho) ((mass_zero hy.nonneg _).mp hg o ho)
  have hshare (w : W) : mass p τ (y w) = mass p τ (share w) :=
    mass_congr fun o ho => (he o ho w).2
  refine ⟨hy.nonneg,hy.total,fun o ho => ?_,fun e => ?_⟩
  · have hr : σ o ∘ display = τ o ∘ x :=
      funext fun w => (he o ho w).2.trans (he o ho w).1.symm
    rw [hr]
    exact ((ok _ _).mp (hy.ok o ho)).1
  · exact (hshare _).trans ((hy.count e).trans (hshare _).symm)

theorem extend {p : Ω → ℝ} {σ : Ω → W → Bool} (hm : Y.Meets p σ) :
    ∃ τ : Ω → Bit W ⊕ V → Bool, (guarded Y Z u v).Meets p τ ∧ ∀ o w, τ o (display w) = σ o w := by
  obtain ⟨ρ,hok,hc,hu,hv⟩ := h.fixed
  refine ⟨fun o => Sum.elim (keep (σ o)) ρ,(combine_meets _ _ _ _ _).mpr ?_,fun _ _ => rfl⟩
  refine ⟨⟨hm.nonneg,hm.total,fun o ho => keep_ok Y (hm.ok o ho),hm.count⟩,
    ⟨hm.nonneg,hm.total,fun _ _ => hok,fun e => ?_⟩,fun b => ?_⟩
  · exact congrArg (fun b => ∑ o ∈ univ.filter (fun _ : Ω => b = true), p o) (hc e)
  · cases b <;> simp [link,keep,hu,hv]

theorem project_batch {σ : Fin s → Bit W ⊕ V → Bool}
    (hm : Batch (guarded Y Z u v) σ) (hs : 1 ≤ s) :
    Batch Y (fun i => σ i ∘ display) :=
  uniform_batch (project Y h (batch_uniform hm hs)) hs

theorem extend_batch {σ : Fin s → W → Bool} (hm : Batch Y σ) (hs : 1 ≤ s) :
    ∃ τ : Fin s → Bit W ⊕ V → Bool, Batch (guarded Y Z u v) τ ∧
      ∀ w, freq τ (display w) = freq σ w := by
  obtain ⟨τ,ht,he⟩ := extend Y h (batch_uniform hm hs)
  exact ⟨τ,uniform_batch ht hs,fun w => by simp [freq,he]⟩

variable [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- Only the comparison with the false wire needs repair. The same spare
symbol suffices for any number of outputs, including at the two endpoints. -/
theorem word_box {ρ : W → Bool} (hr : Y.Ok ρ) (hs : 1 ≤ s) (hl : s ≤ L)
    (z : Fin s → W → Bool) :
    WordOccurs (graph4 (guarded Y Z u v)) (a4 (guarded Y Z u v))
      (fun w => b4 (guarded Y Z u v) (display w)) z (3*s+1) := by
  obtain ⟨τ,hτ,hu,hv⟩ := h.openAt s hs hl
  let σ : Fin s → Bit W ⊕ V → Bool :=
    fun k => Sum.elim (release ρ (z k)) (τ k)
  let q (w : Bit W ⊕ V) := if w = .inl off then 1 else freq σ w
  have hok (k) : (guarded Y Z u v).Ok (σ k) :=
    (combine_ok _ _ _ _).mpr ⟨release_ok _ hr _,hτ.1 k⟩
  have hf : freq σ (.inl off) = 0 := freq_zero _ fun _ => rfl
  have hq (w) : q (.inr w) = freq τ w := by simp only [q,Sum.inr_ne_inl,↓reduceIte]; rfl
  have ha (w) : q (.inl (share w)) = 0 := by
    simp only [q,share,off,Sum.inl.injEq,Sum.inr_ne_inl,↓reduceIte]
    exact freq_zero _ fun _ => rfl
  have hg : q (.inl gate) = s := by
    simp [q,gate,off]
    exact freq_full _ fun _ => rfl
  have he (e) : q ((guarded Y Z u v).eqn e).1 = q ((guarded Y Z u v).eqn e).2 := by
    rcases e with e|e|b
    · exact (ha _).trans (ha _).symm
    · exact (hq _).trans ((hτ.2 e).trans (hq _).symm)
    · cases b
      · exact (show q (.inl off) = 1 by simp [q]).trans ((hq u).trans hu).symm
      · exact hg.trans ((hq v).trans hv).symm
  have hb (w) : q w ≤ s := by unfold q; split <;> [exact hs; exact freq_le _ _]
  have hlo (w) : freq σ w ≤ q w := by
    unfold q; split
    · subst w; omega
    · exact le_rfl
  have hhi (w) : q w ≤ freq σ w + 1 := by unfold q; split <;> omega
  exact (repair_word _ σ q 1 hok he hb hlo hhi).restrict display

theorem box {ρ : W → Bool} (hr : Y.Ok ρ) (hs : 1 ≤ s) (hl : s ≤ L)
    (z : W → ℕ) (hz : ∀ w, z w ≤ s) :
    Occurs (graph4 (guarded Y Z u v)) (a4 (guarded Y Z u v))
      (fun w => b4 (guarded Y Z u v) (display w)) s (3*s+1) z := by
  have hw : freq (s := s) (middleAt z) = z := by
    funext w
    simpa [middleAt,freq] using SectorProg.card_initial (hz w)
  exact hw ▸ (word_box Y h hr hs hl (middleAt z)).occurs

end Conditional
end FracDenom.Direct
