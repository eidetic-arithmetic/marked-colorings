/-
Universal trial systems on planar graphs. The projection recovers the joint
law, the words at the tight palette size and all prescribed terminal counts.
-/
import FracDenom.BoardPolytope
import FracDenom.WordTransfer

set_option synthInstance.maxSize 10000
set_option maxHeartbeats 500000
namespace FracDenom.Direct
open Board SimpleGraph PlanarEmbed Sectors
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sys W C E)
    (N : Board.Numbering (V W C))

theorem planar_law {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → W → Bool}
    (hn : ∀ i, 0 ≤ p i) :
    (∃ f : FracColoring (N.tracks.network (graph Y)), f.weight = 3 ∧
      anchorLaw f (N.tracks.tip alpha) (N.tracks.tip ∘ beta) = law p σ) ↔ Y.Meets p σ := by
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨g,hg,-,hfg⟩ := N.tracks.from_array (N.covers _) f hf
    obtain ⟨A,_,q,τ,hq,ht⟩ := decode_law Y g hg
    exact hq.sameLaw hn (ht.symm.trans ((fullLaw_anchor hfg alpha beta).symm.trans he))
  · intro h
    obtain ⟨f,hf,he⟩ := encode_law Y h
    obtain ⟨g,hg,hfg⟩ := N.tracks.to_array f hf
      (fun i => NoSlack.real (b := 2) (core_triangles Y i).noSlack f (by norm_num [hf]))
    exact ⟨g,hg,(fullLaw_anchor hfg alpha beta).symm.trans he⟩

theorem planar_word {s : ℕ} (hs : 1 ≤ s) (σ : Fin s → W → Bool) :
    WordOccurs (N.tracks.network (graph Y)) (N.tracks.tip alpha) (N.tracks.tip ∘ beta)
      σ (3*s) ↔ Batch Y σ := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := h.fractional hs
    have hp : (0 : ℝ) < s := by exact_mod_cast hs
    have h3 : f.weight = 3 := by rw [hf]; push_cast; field_simp
    exact uniform_batch ((planar_law Y N (fun _ => by positivity)).mp ⟨f,h3,he⟩) hs
  · intro h
    apply N.tracks.word le_rfl
    simpa only [add_zero] using repair_word_core Y σ (freq σ) 0 h.1 h.2 (freq_le _)
      (fun _ => le_rfl) (fun _ => le_rfl)

/-- Both transfer theorems in a single plane drawing, plus each test edge. -/
theorem planar_trials :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U)
      (a : U) (b : W → U) (q : U → Point),
      Fintype.card U = 164 * (3 + 6 * Fintype.card W + 3 * Fintype.card C + 1).choose 2 ∧
      DegLE G 4 ∧ IsStraightLineEmbedding G q ∧ Function.Injective b ∧
      (∀ w, a ≠ b w ∧ ¬ G.Adj a (b w) ∧ IsStraightLineEmbedding (G ⊔ edge a (b w)) q ∧
        DegLE (G ⊔ edge a (b w)) 4) ∧
      (∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (σ : Ω → W → Bool), (∀ i, 0 ≤ p i) →
        ((∃ f : FracColoring G, f.weight = 3 ∧ anchorLaw f a b = law p σ) ↔ Y.Meets p σ)) ∧
      (∀ s, 1 ≤ s → ∀ σ : Fin s → W → Bool, WordOccurs G a b σ (3*s) ↔ Batch Y σ) := by
  obtain ⟨R,hR⟩ := Board.Numbering.exists_first (alpha (W := W) (C := C))
  refine ⟨_,_,_,_,_,_,R.layout.position,?_,R.tracks.degree (graph Y),R.all_planar _,
    R.tracks.tip_injective.comp beta_inj,?_,fun _ _ _ _ => planar_law Y R,
    fun _ => planar_word Y R⟩
  · rw [R.vertex_card,card_vertices]
  · intro w
    have h : R.first ≠ beta w := by simp [hR,alpha,beta]
    rw [← hR]
    exact ⟨R.tracks.tip_injective.ne h,R.spoke _ h.symm⟩

end FracDenom.Direct
