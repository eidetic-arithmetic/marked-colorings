/-
Exactly t of the output anchor's kt places can carry the old word,
in arbitrary positions. Every other place has the all-false letter.
The same insertion works for every lifted coloring with spare symbols.
-/
import FracDenom.CircleLaw
import FracDenom.Pattern

open Finset SimpleGraph
namespace FracDenom.Rings
variable {V I Ω Λ : Type} {F : SimpleGraph V} {p k s t n : ℕ}
    [NeZero p] [DecidableEq Ω] [DecidableEq Λ]
    {f : Fold F Ω t} {g : Fold (graph p k F) Λ s} {e : Ω ↪ Λ}
    {a : V} {b : I → V}

namespace Matches
variable (h : Matches f g e)
include h

lemma anchor {o} (ho : o ∈ f.colors a) : e o ∈ g.colors (Y p a) := by
  have he := (mem_map' e).mpr (mem_inter.mpr ⟨ho,ho⟩)
  rw [← h a a] at he
  exact (mem_inter.mp he).2

lemma at_mark {o} (ho : o ∈ f.colors a) (v : V) :
    e o ∈ g.colors (X p k v) ↔ o ∈ f.colors v := by
  have he := h.anchor ho
  have hh := mem_map' (s := f.colors v ∩ f.colors a) (a := o) e
  rw [← h v a,mem_inter,mem_inter] at hh
  simpa [he,ho] using hh

lemma blank {j : Fin t → Ω} {r : Fin t ↪ Fin s} {u : Fin s → Λ}
    (hj : Function.Injective j) (ha : ∀ i, j i ∈ f.colors a)
    (hu : Function.Injective u) (hb : ∀ i, u i ∈ g.colors (Y p a))
    (he : ∀ i, u (r i) = e (j i)) {x} (hx : x ∉ Set.range r) (v : V) :
    u x ∉ g.colors (X p k v) := by
  intro hn
  have hy := mem_inter.mpr ⟨hn,hb x⟩
  rw [h v a] at hy
  obtain ⟨o,ho,hx'⟩ := mem_map.mp hy
  have ha' := (mem_inter.mp ho).2
  rw [← Spells.image hj ha] at ha'
  obtain ⟨i,-,rfl⟩ := mem_image.mp ha'
  exact hx ⟨i,hu ((he i).trans hx')⟩

theorem words (a : V) (b : I → V) (w : Fin s → I → Bool) :
    Spells g (Y p a) (X p k ∘ b) w ↔
      ∃ r : Fin t ↪ Fin s, Spells f a b (w ∘ r) ∧
        ∀ x, x ∉ Set.range r → ∀ i, w x i = false := by
  constructor
  · rintro ⟨u,hu,ha,hb⟩
    let E : Fin t ≃ f.colors a := (Fintype.equivFinOfCardEq (by simp [f.size])).symm
    let j i := (E i).val
    have hj : Function.Injective j := Subtype.val_injective.comp E.injective
    have he (i) : j i ∈ f.colors a := (E i).property
    have hh (i) : ∃ x, u x = e (j i) := by
      have hw := h.anchor (he i)
      rw [← Spells.image hu ha] at hw
      obtain ⟨x,-,hx⟩ := mem_image.mp hw
      exact ⟨x,hx⟩
    choose z hz using hh
    let r : Fin t ↪ Fin s := ⟨z,fun i l he' =>
      hj (e.injective (((hz i).symm.trans (congrArg u he')).trans (hz l)))⟩
    refine ⟨r,⟨j,hj,he,fun i l => ?_⟩,fun x hx i => ?_⟩
    · simpa only [Function.comp_apply,show u (r i) = _ from hz i,h.at_mark (he i)] using hb (r i) l
    · exact Bool.eq_false_iff.mpr (fun e' => h.blank hj he hu ha (r := r) hz hx (b i)
        ((hb x i).mpr e'))
  · rintro ⟨r,⟨j,hj,ha,hb⟩,hd⟩
    let E : Fin s ≃ g.colors (Y p a) := (Fintype.equivFinOfCardEq (by simp [g.size])).symm
    let z (i) : g.colors (Y p a) := ⟨e (j i),h.anchor (ha i)⟩
    have hz : Function.Injective z := fun _ _ he => hj (e.injective (congrArg Subtype.val he))
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (E ∘ r) z
      (E.injective.comp r.injective) hz
    let u i := (σ (E i)).val
    have hu : Function.Injective u := Subtype.val_injective.comp (σ.injective.comp E.injective)
    have he (i) : u (r i) = e (j i) := congrArg Subtype.val (hσ i)
    have hh (i) : u i ∈ g.colors (Y p a) := (σ (E i)).property
    refine ⟨u,hu,hh,fun x i => ?_⟩
    by_cases hx : x ∈ Set.range r
    · obtain ⟨y,rfl⟩ := hx
      rw [he,Function.comp_apply,h.at_mark (ha y)]
      exact hb y i
    · exact iff_of_false (h.blank hj ha hu hh he hx (b i)) (by simp [hd x hx])

lemma joint (a v : V) : g.joint (Y p a) (X p k v) = f.joint a v := by
  rw [Fold.joint,inter_comm,h,card_map,inter_comm,Fold.joint]

end Matches

variable (h : Ratio p k)
include h

theorem word_iff (hc : F.Connected) (a : V) (b : I → V) (w : Fin (k*t) → I → Bool) :
    WordOccurs (graph p k F) (Y p a) (X p k ∘ b) w (p*t) ↔
      ∃ r : Fin t ↪ Fin (k*t), WordOccurs F a b (w ∘ r) (3*t) ∧
        ∀ x, x ∉ Set.range r → ∀ i, w x i = false := by
  constructor
  · rintro ⟨Ω,i,j,g,hn,hg⟩
    obtain ⟨P,f,hP,he⟩ := matched_restrict h g hn hc
    obtain ⟨r,hr,hb⟩ := (he.words ..).mp hg
    exact ⟨r,⟨P,inferInstance,inferInstance,f,(Fintype.card_coe _).trans hP,hr⟩,hb⟩
  · rintro ⟨r,⟨Ω,i,j,f,hn,hf⟩,hb⟩
    obtain ⟨g,e,he⟩ := matched_lift h f hn
    exact ⟨_,inferInstance,inferInstance,g,Fintype.card_fin _,(he.words ..).mpr ⟨r,hf,hb⟩⟩

theorem counts_iff (hc : F.Connected) (a : V) (b : I → V) (z : I → ℕ) :
    Occurs (graph p k F) (Y p a) (X p k ∘ b) (k*t) (p*t) z ↔ Occurs F a b t (3*t) z := by
  constructor
  · rintro ⟨Ω,i,j,g,hn,hg⟩
    obtain ⟨P,f,hP,he⟩ := matched_restrict h g hn hc
    exact ⟨P,inferInstance,inferInstance,f,(Fintype.card_coe _).trans hP,
      fun l => (he.joint ..).symm.trans (hg l)⟩
  · rintro ⟨Ω,i,j,f,hn,hf⟩
    obtain ⟨g,e,he⟩ := matched_lift h f hn
    exact ⟨_,inferInstance,inferInstance,g,Fintype.card_fin _,fun l => (he.joint ..).trans (hf l)⟩

end FracDenom.Rings
