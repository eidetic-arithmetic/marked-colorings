/- At every higher integer base, the same bounded-degree graph keeps
the entire law at the anchor and permits every named list. -/
import FracDenom.HigherBase
import FracDenom.WordTransfer

open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 10000

namespace FracDenom
variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k t b n s : ℕ} {a : V} {u : I → V} {w : Fin s → I → Bool}

/-- Tests use the names assigned to the colors at one vertex. -/
def LawAt (G : SimpleGraph V) (b : ℕ) (a : V) (u : I → V)
    (μ : ((I → Bool) → ℝ) → ℝ) : Prop :=
  ∃ f : FracColoring G, f.weight = b ∧ anchorLaw f a u = μ

namespace Square
open ColoringTransport

theorem law_at (L : Layout k t) (h : Covered G (k+1)) (a : V) (u : I → V) (μ) :
    LawAt (graph G L) (k+1) (mark G L a) (mark G L ∘ u) μ ↔ LawAt G (k+1) a u μ := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨frac g (preSet (mark G L)) (mark G L) (independent g hg)
      (fun I _ x => mem_preSet _ I x),(frac_weight _ _ _ _ _).trans hg,
      law_push _ _ (preSet (mark G L)) rfl
        (fun A => by simp) (fun A i => by simp)⟩
  · rintro ⟨f,hf,rfl⟩
    let r := read (t := t) (frame G h)
    exact ⟨pullFrac r (read_adj L (frame G h)) f,(pullFrac_weight _ _ f).trans hf,
      law_push _ _ (preSet r) rfl (fun A => by simp [r]) (fun A i => by simp [r])⟩

theorem lift_word (L : Layout k t) (h : Covered G (k+1)) (hw : WordOccurs G a u w n) :
    WordOccurs (graph G L) (mark G L a) (mark G L ∘ u) w n :=
  WordOccurs.pull (read (t := t) (frame G h)) (fun _ _ e => read_adj L (frame G h) e) _ _ hw

end Square

namespace Cone
variable (l : ℕ)

theorem up_test (W : Finset V → ℝ) (a : V) (u : I → V) (z : (I → Bool) → ℝ) :
    ∑ J, up l W 1 J * observe (.inl a) (Sum.inl ∘ u) z J =
      ∑ A, W A * observe a u z A := by
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image (cls (V := V) l))) ?_]
  · rw [Finset.sum_image (cls_injective l).injOn,Fintype.sum_sum_type]
    have he (A : Finset V) :
        observe (.inl a) (Sum.inl ∘ u) z (cls l (.inl A)) = observe a u z A :=
      observe_transport (by simp [cls]) (fun i => by simp [cls]) _
    have hu (i : Fin l) : observe (.inl a) (Sum.inl ∘ u) z (cls l (.inr i)) = 0 := by
      simp [cls,unit,observe]
    simp only [up_cls,he,hu,Sum.elim_inl,mul_zero,sum_const_zero,add_zero]
  · intro J _ hJ
    have hn : ¬ ∃ x, cls l x = J := by simpa using hJ
    have he : up l W 1 J = 0 := Function.extend_apply' _ _ _ hn
    rw [he,zero_mul]

theorem law_at [Nonempty V] (h : Covered G b) (a : V) (u : I → V) (μ) :
    LawAt (graph G l) (b+l) (.inl a) (Sum.inl ∘ u) μ ↔ LawAt G b a u μ := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨project G l h g hg,?_,?_⟩
    · have he := up_total l (down l g.w) 1
      rw [revert_real G l h g hg,← FracColoring.weight,hg] at he
      simp at he
      exact he.symm
    · funext z
      have he := up_test l (down l g.w) a u z
      rw [revert_real G l h g hg] at he
      exact he.symm
  · rintro ⟨f,hf,rfl⟩
    refine ⟨lift G l f,?_,funext (up_test l f.w a u)⟩
    change (∑ J, up l f.w 1 J) = _
    rw [up_total,← FracColoring.weight,hf]; simp

theorem lift_word (h : WordOccurs G a u w n) :
    WordOccurs (graph G l) (.inl a) (Sum.inl ∘ u) w (n+l*s) := by
  obtain ⟨Ω,j,j',f,rfl,e,hi,ha,hb⟩ := h
  refine ⟨_,inferInstance,inferInstance,liftFold G l f,by simp,Sum.inl ∘ e,
    Sum.inl_injective.comp hi,fun i => ?_,fun i m => ?_⟩
  · simp [liftFold,ha]
  · simp [liftFold,hb]

end Cone

theorem raise_laws (G : SimpleGraph V) (b : ℕ) (hb : 3 ≤ b)
    (hc : G.Connected) (ht : ∀ v, TriangleAt G v) (hd : DegLE G 4) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (r : V → U),
      Raised b G H r ∧
        (∀ {I : Type} (a : V) (u : I → V) μ,
          LawAt H b (r a) (r ∘ u) μ ↔ LawAt G 3 a u μ) ∧
        ∀ {I : Type} {a : V} {u : I → V} {s n : ℕ} {w : Fin s → I → Bool},
          WordOccurs G a u w n → WordOccurs H (r a) (r ∘ u) w (n+(b-3)*s) := by
  let _ : Nonempty V := hc.nonempty
  let K := Cone.graph G (b-3)
  have he : b-1+1 = b := by omega
  have he' : 3+(b-3) = b := by omega
  have hside : b-1 < side b * side b := Nat.lt_succ_sqrt _
  let L := Square.layout hside
  let q := Square.mark K L
  have hcov := covered_three G ht
  have hK : Covered K (b-1+1) := by
    have h := Cone.covered G (b-3) hcov
    rw [he'] at h
    rw [he]; exact h
  have hpair : Transfers G 3 K (b-1+1) Sum.inl := by
    have h := Cone.transfers G (b-3) hcov
    rw [he'] at h
    rw [he]; exact h
  have htr := hpair.trans (Square.transfers L hK)
  rw [he] at htr
  have hi : Function.Injective (q ∘ Sum.inl) := (Square.mark_injective K L).comp Sum.inl_injective
  refine ⟨_,_,_,Square.graph K L,q ∘ Sum.inl,⟨hb,
    Square.connected K L (by omega) (Cone.connected G _ hc),?_,Square.degree K L,
    hi,fun _ => Square.mark_degree K L _,fun _ _ => Square.mark_independent K L _ _,
    fun _ _ h => Square.degree_join K L (Sum.inl_injective.ne h),
    Cone.card_le G (b-3) hd,htr,?_⟩,?_,?_⟩
  · have h := Square.covered K L
    have hz : Covered (Square.graph K L) (b-1+1) := h
    rw [he] at hz; exact hz
  · intro I a u s n z hz
    exact Square.lift_fold L hK (Cone.lift_occurs G (b-3) hz)
  · intro I a u μ
    have heq := Square.law_at L hK (.inl a) (Sum.inl ∘ u) μ
    rw [he] at heq
    have hcone := Cone.law_at (b-3) hcov a u μ
    rw [he'] at hcone
    exact heq.trans hcone
  · intro I a u s n w hw
    exact Square.lift_word L hK (Cone.lift_word (b-3) hw)

namespace Direct
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sectors.Sys W C E)

/-- Full distributions and every list on one graph at base b. The Raised
component gives the graph, size, degree, and coverage estimates. -/
theorem transfer_high_laws (b : ℕ) (hb : 3 ≤ b) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U)
      (r : PortChain.Vertex (graph Y) → U),
      Raised b (graph4 Y) H r ∧
      (∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → W → Bool), (∀ i, 0 ≤ p i) →
        (LawAt H b (r (a4 Y)) (r ∘ b4 Y) (law p σ) ↔ Y.Meets p σ)) ∧
      ∀ {s : ℕ}, 1 ≤ s → ∀ w : Fin s → W → Bool,
        WordOccurs H (r (a4 Y)) (r ∘ b4 Y) w (b*s) ↔ Batch Y w := by
  obtain ⟨U,j,k,H,r,hr,hL,hW⟩ := raise_laws _ b hb (graph4_connected Y) (graph4_triangles Y)
    (graph4_degrees Y).1
  refine ⟨U,j,k,H,r,hr,?_,?_⟩
  · intro Ω _ p σ hp
    rw [hL]
    simpa [LawAt] using law_iff Y (σ := σ) hp
  · intro s hs w
    constructor
    · intro h
      obtain ⟨f,hf,he⟩ := h.fractional hs
      have hp : (0 : ℝ) < s := by exact_mod_cast hs
      have h' : f.weight = b := by rw [hf]; push_cast; field_simp
      have hf' := (hL (a4 Y) (b4 Y) _).mp ⟨f,h',he⟩
      exact uniform_batch ((law_iff Y (fun _ => by positivity)).mp
        (by simpa [LawAt] using hf')) hs
    · intro h
      have hc : 3*s+(b-3)*s = b*s := by rw [← add_mul,show 3+(b-3) = b by omega]
      simpa only [hc] using hW (batch_word Y h)

end Direct
end FracDenom
