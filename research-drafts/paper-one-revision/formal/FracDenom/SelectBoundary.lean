/-
Required and permitted letters, exact demands, and an arbitrary
joint predicate on entire marked fibers, all at the same time.
-/
import FracDenom.SelectPrice

open SimpleGraph Finset
namespace FracDenom.Selection.Uniform
open Girth

variable {V I Ω : Type} {r s n : ℕ} {R : SimpleGraph V} {H : SimpleGraph (Point V n)}
    (h : Uniform R r H)

include h

theorem smaller (hs : s ≤ r) : Uniform R s H := by
  refine ⟨h.positive,h.edges,?_⟩
  intro Ω i C f he
  let K : Conflict V Ω r := ⟨C.ban,C.rev,fun x y a => (C.width x y a).trans hs⟩
  exact h.round (C := K) (f := f) he

theorem boundary [Fintype Ω] (C : Conflict V Ω r) (d : V → ℕ) (must may : V → Finset Ω)
    (a : I → V) (P : (I → Finset Ω) → Prop) :
    (∃ f, Upstairs C H f ∧ (∀ v i, (f (v,i)).card = d v ∧
      must v ⊆ f (v,i) ∧ f (v,i) ⊆ may v) ∧
      ∃ M, P M ∧ ∀ k i, f (a k,i) = M k) ↔
    (∃ F, Compatible C R F ∧ (∀ v, (F v).card = d v ∧
      must v ⊆ F v ∧ F v ⊆ may v) ∧ P (F ∘ a)) := by
  constructor
  · rintro ⟨f,hf,hd,M,hM,he⟩
    obtain ⟨F,hF,hk⟩ := h.exact_sizes hf (d := d) (fun v i => (hd v i).1)
    refine ⟨F,hF,fun v => ⟨(hk v).1,fun b hb =>
      (hk v).2.1 b (fun i => (hd v i).2.1 hb),?_⟩,?_⟩
    · intro b hb
      obtain ⟨i,hi⟩ := (hk v).2.2 b hb
      exact (hd v i).2.2 hi
    have hw : F ∘ a = M := by
      funext k
      ext b
      change b ∈ F (a k) ↔ _
      constructor
      · intro hb
        obtain ⟨i,hi⟩ := (hk _).2.2 b hb
        rwa [he] at hi
      exact fun hb => (hk _).2.1 b (fun _ => by rwa [he])
    rwa [hw]
  rintro ⟨F,hF,hd,hM⟩
  exact ⟨fun a => F a.1,fun _ _ e _ ha _ hb => hF (h.edges e) ha hb,fun v _ => hd v,
    _,hM,fun _ _ => rfl⟩

end FracDenom.Selection.Uniform
