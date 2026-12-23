/-
Projection at exact demands with arbitrary required and
permitted names. The chosen sets keep all common letters.
-/
import FracDenom.SelectHost

open SimpleGraph Finset
namespace FracDenom.Selection.Uniform
open Girth
variable {V Ω : Type} [Fintype Ω] {r n : ℕ} {R : SimpleGraph V}
    {H : SimpleGraph (Point V n)} {C : Conflict V Ω r}
    (h : Uniform R r H)
include h

theorem exact_sizes {f : Point V n → Finset Ω} (he : Upstairs C H f)
    {d : V → ℕ} (hd : ∀ v i, (f (v,i)).card = d v) :
    ∃ F : V → Finset Ω, Compatible C R F ∧
      ∀ v, (F v).card = d v ∧ (∀ a, (∀ i, a ∈ f (v,i)) → a ∈ F v) ∧
        (∀ a ∈ F v, ∃ i, a ∈ f (v,i)) := by
  classical
  obtain ⟨A,ha,hs⟩ := h.round he
  let T := fun v => univ.filter fun a => ∀ i, a ∈ f (v,i)
  have ht (v a) : a ∈ T v ↔ ∀ i, a ∈ f (v,i) := by simp [T]
  have tc (v) : (T v).card ≤ d v :=
    (card_le_card (show T v ⊆ f (v,⟨0,h.positive⟩) from fun _ hu => (ht _ _).mp hu _)).trans_eq
      (hd v _)
  have ta (v) : T v ⊆ A v := fun a hu => (hs v).2.1 a ((ht v a).mp hu)
  have ac (v) : d v ≤ (A v).card := by
    have hl := (hs v).1
    simp only [hd,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_div_cancel_left _
      h.positive] at hl
    exact hl
  choose F tl la hf using fun v => exists_subsuperset_card_eq (ta v) (tc v) (ac v)
  exact ⟨F,fun v w e _ hv _ hw => ha e (la v hv) (la w hw),fun v =>
    ⟨hf v,fun a hu => tl v ((ht _ a).mpr hu),fun a hu => (hs v).2.2 a (la v hu)⟩⟩

theorem lists (C : Conflict V Ω r) (d : V → ℕ) (must may : V → Finset Ω) :
    (∃ f, Upstairs C H f ∧ ∀ v i, (f (v,i)).card = d v ∧
      must v ⊆ f (v,i) ∧ f (v,i) ⊆ may v) ↔
    (∃ F, Compatible C R F ∧ ∀ v, (F v).card = d v ∧
      must v ⊆ F v ∧ F v ⊆ may v) := by
  constructor
  · rintro ⟨f,hf,hd⟩
    obtain ⟨F,hF,hk⟩ := h.exact_sizes hf (d := d) (fun v i => (hd v i).1)
    refine ⟨_,hF,fun v => ⟨(hk v).1,fun a ha =>
      (hk v).2.1 a (fun i => (hd v i).2.1 ha),?_⟩⟩
    intro a ha
    obtain ⟨i,hi⟩ := (hk v).2.2 a ha
    exact (hd v i).2.2 hi
  rintro ⟨F,hF,hd⟩
  exact ⟨fun a => F a.1,fun _ _ e _ ha _ hb => hF (h.edges e) ha hb,fun v _ => hd v⟩

end FracDenom.Selection.Uniform
