/-
At palette 3s the entire word of s symbols is a valid batch, and every
valid batch occurs as a word. This recovers the actual list of trials.
-/
import FracDenom.LawTransfer

open Finset SimpleGraph
set_option synthInstance.maxSize 10000
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FracDenom
variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : V}
    {b : I → V} {s n : ℕ} {w : Fin s → I → Bool}

theorem WordOccurs.fractional (h : WordOccurs G a b w n) (hs : 0 < s) :
    ∃ f : FracColoring G, f.weight = (n : ℝ) / s ∧
      anchorLaw f a b = law (fun _ => 1 / (s : ℝ)) w := by
  obtain ⟨Ω,j,k,F,rfl,e,hi,ha,hb⟩ := h
  have hr : (0 : ℝ) < s := by exact_mod_cast hs
  let p := fun _ : Ω => 1 / (s : ℝ)
  have hc (v) : 1 ≤ ∑ i ∈ univ.filter (fun i => v ∈ F.cls i), p i := by
    simp [p,F.size,hr.ne']
  obtain ⟨f,hf,he⟩ := frac_of_family F.cls p (fun _ => by unfold p; positivity)
    (fun i _ => F.indep i) hc
  refine ⟨f,by rw [hf]; simp [p,div_eq_mul_inv],?_⟩
  funext z
  rw [anchorLaw,he,law]
  simp only [observe,Fold.mem_cls,mul_ite,mul_zero,← Finset.sum_filter]
  have hA : univ.filter (fun o => o ∈ F.colors a) = univ.image e := by
    rw [Spells.image hi ha]; ext i; simp
  rw [hA,Finset.sum_image hi.injOn]
  refine sum_congr rfl fun i _ => ?_
  have hpat : bits b (F.cls (e i)) = w i :=
    funext fun l => Bool.eq_iff_iff.mpr (by simp [bits,hb])
  rw [hpat]

namespace Direct
open Sectors
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sys W C E) {σ : Fin s → W → Bool}

theorem batch_word (h : Batch Y σ) :
    WordOccurs (graph4 Y) (a4 Y) (b4 Y) σ (3*s) := by
  simpa only [add_zero] using repair_word Y σ (freq σ) 0 h.1 h.2 (freq_le _)
    (fun _ => le_rfl) (fun _ => le_rfl)

theorem word_iff (hs : 1 ≤ s) (σ : Fin s → W → Bool) :
    WordOccurs (graph4 Y) (a4 Y) (b4 Y) σ (3*s) ↔ Batch Y σ := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := h.fractional hs
    have hp : (0 : ℝ) < s := by exact_mod_cast hs
    have h3 : f.weight = 3 := by rw [hf]; push_cast; field_simp
    exact uniform_batch ((law_iff Y (fun _ => by positivity)).mp ⟨f,h3,he⟩) hs
  · exact batch_word Y

namespace Conditional
variable {U D F Ω : Type} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] {Z : Sys U D F} {u v : U} {L : ℕ}
    (h : Control Z u v L)
include h

theorem guarded_law [Fintype Ω] {p : Ω → ℝ} {σ : Ω → W → Bool} (hn : ∀ i, 0 ≤ p i) :
    (∃ f : FracColoring (graph4 (guarded Y Z u v)), f.weight = 3 ∧
      anchorLaw f (a4 (guarded Y Z u v)) (fun w => b4 (guarded Y Z u v) (display w)) =
        law p σ) ↔ Y.Meets p σ := by
  let T := guarded Y Z u v
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨A,j,q,τ,hq,ht⟩ := decode_law4 T f hf
    refine (project Y h hq).sameLaw hn ?_
    conv_rhs => rw [← he]
    funext k
    exact congrFun ht.symm (fun t => k (t ∘ display))
  · intro hm
    obtain ⟨τ,hτ,he⟩ := extend Y h hm
    obtain ⟨f,hf,ht⟩ := encode_law4 T hτ
    refine ⟨f,hf,?_⟩
    funext k
    have he' (o) : τ o ∘ display = σ o := funext (he o)
    exact (congrFun ht (fun t => k (t ∘ display))).trans
      (sum_congr rfl fun o _ => congrArg (fun t => p o * k t) (he' o))

theorem guarded_word (hs : 1 ≤ s) (σ : Fin s → W → Bool) :
    WordOccurs (graph4 (guarded Y Z u v)) (a4 (guarded Y Z u v))
      (fun w => b4 (guarded Y Z u v) (display w)) σ (3*s) ↔ Batch Y σ := by
  constructor
  · intro ho
    obtain ⟨f,hf,he⟩ := ho.fractional hs
    have hp : (0 : ℝ) < s := by exact_mod_cast hs
    have h3 : f.weight = 3 := by rw [hf]; push_cast; field_simp
    exact uniform_batch ((guarded_law Y h (fun _ => by positivity)).mp ⟨f,h3,he⟩) hs
  · intro hm
    obtain ⟨τ,hτ,he⟩ := extend Y h (batch_uniform hm hs)
    have hl := (batch_word _ (uniform_batch hτ hs)).restrict display
    have he' : (fun j => τ j ∘ display) = σ := funext fun j => funext (he j)
    rw [he'] at hl
    exact hl

end Conditional
end Direct
end FracDenom
