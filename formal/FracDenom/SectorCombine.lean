/- Combine trial systems linked only by counts, not by pointwise assignments. -/
import FracDenom.Sectors

open Finset
namespace FracDenom.Sectors

variable {W C E W' C' E' L : Type}
variable (Y : Sys W C E) (Z : Sys W' C' E') (link : L → W × W')

def combine : Sys (W ⊕ W') (C ⊕ C') (E ⊕ E' ⊕ L) where
  lit
    | Sum.inl c => fun i => (Sum.inl (Y.lit c i).1, (Y.lit c i).2)
    | Sum.inr c => fun i => (Sum.inr (Z.lit c i).1, (Z.lit c i).2)
  eqn
    | Sum.inl e => (Sum.inl (Y.eqn e).1, Sum.inl (Y.eqn e).2)
    | Sum.inr (Sum.inl e) => (Sum.inr (Z.eqn e).1, Sum.inr (Z.eqn e).2)
    | Sum.inr (Sum.inr l) => (Sum.inl (link l).1, Sum.inr (link l).2)

theorem combine_ok (τ : W ⊕ W' → Bool) :
    (combine Y Z link).Ok τ ↔ Y.Ok (τ ∘ Sum.inl) ∧ Z.Ok (τ ∘ Sum.inr) := by
  constructor
  · intro h
    exact ⟨fun c => h (Sum.inl c),fun c => h (Sum.inr c)⟩
  · rintro ⟨hy,hz⟩ (c | c)
    · exact hy c
    · exact hz c

theorem combine_meets {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → W ⊕ W' → Bool) :
    (combine Y Z link).Meets p σ ↔
      Y.Meets p (fun o => σ o ∘ Sum.inl) ∧ Z.Meets p (fun o => σ o ∘ Sum.inr) ∧
      ∀ l, ∑ o ∈ univ.filter (fun o => σ o (Sum.inl (link l).1) = true), p o =
        ∑ o ∈ univ.filter (fun o => σ o (Sum.inr (link l).2) = true), p o := by
  constructor
  · intro h
    exact ⟨⟨h.nonneg,h.total,fun o ho => ((combine_ok Y Z link _).1 (h.ok o ho)).1,
      fun e => h.count (Sum.inl e)⟩,
      ⟨h.nonneg,h.total,fun o ho => ((combine_ok Y Z link _).1 (h.ok o ho)).2,
      fun e => h.count (Sum.inr (Sum.inl e))⟩,fun l => h.count (Sum.inr (Sum.inr l))⟩
  · rintro ⟨hy,hz,hl⟩
    refine ⟨hy.nonneg,hy.total,fun o ho => (combine_ok Y Z link _).2 ⟨hy.ok o ho,hz.ok o ho⟩,?_⟩
    rintro (e | e | l)
    · exact hy.count e
    · exact hz.count e
    · exact hl l

theorem combine_int {s : ℕ} (σ : Fin s → W → Bool) (τ : Fin s → W' → Bool)
    (hy : ∀ k, Y.Ok (σ k)) (hz : ∀ k, Z.Ok (τ k))
    (hyc : ∀ e, (univ.filter fun k => σ k (Y.eqn e).1 = true).card =
      (univ.filter fun k => σ k (Y.eqn e).2 = true).card)
    (hzc : ∀ e, (univ.filter fun k => τ k (Z.eqn e).1 = true).card =
      (univ.filter fun k => τ k (Z.eqn e).2 = true).card)
    (hl : ∀ l, (univ.filter fun k => σ k (link l).1 = true).card =
      (univ.filter fun k => τ k (link l).2 = true).card) :
    ∃ υ : Fin s → W ⊕ W' → Bool, (∀ k, (combine Y Z link).Ok (υ k)) ∧
      (∀ e, (univ.filter fun k => υ k ((combine Y Z link).eqn e).1 = true).card =
        (univ.filter fun k => υ k ((combine Y Z link).eqn e).2 = true).card) ∧
      (∀ k w, υ k (Sum.inl w) = σ k w) ∧ (∀ k w, υ k (Sum.inr w) = τ k w) := by
  refine ⟨fun k => Sum.elim (σ k) (τ k),fun k => (combine_ok Y Z link _).2 ⟨hy k,hz k⟩,
    ?_,fun _ _ => rfl,fun _ _ => rfl⟩
  rintro (e | e | l)
  · exact hyc e
  · exact hzc e
  · exact hl l

theorem combine_card_le [Fintype W] [Fintype C] [Fintype E]
    [Fintype W'] [Fintype C'] [Fintype E'] [Fintype L] :
    Fintype.card (Tab (W ⊕ W') (C ⊕ C') (E ⊕ E' ⊕ L) × Fin 3) ≤
      Fintype.card (Tab W C E × Fin 3) + Fintype.card (Tab W' C' E' × Fin 3) + 6 * Fintype.card L := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_bool,Fintype.card_fin]
  omega

end FracDenom.Sectors
