/- Transfer of CNF constraints and half quotas to exactly-one triples and equal counts.
   A clause chooses one true literal; three implication triples enforce the choice. -/
import FracDenom.SectorProg
import FracDenom.Signal

open Finset
namespace FracDenom.ClauseSystem

variable {V C Q : Type} (lit : C → Fin 3 → V × Bool) (quota : Q → V)

abbrev Wire (V C Q : Type) := V ⊕ (C × Fin 3 × Bool) ⊕ Q ⊕ Unit
abbrev Triple (C Q : Type) := C ⊕ (C × Fin 3) ⊕ Q ⊕ Unit

abbrev old (v : V) : Wire V C Q := Sum.inl v
abbrev sel (c : C) (i : Fin 3) : Wire V C Q := Sum.inr (Sum.inl (c,i,false))
abbrev slack (c : C) (i : Fin 3) : Wire V C Q := Sum.inr (Sum.inl (c,i,true))
abbrev neg (q : Q) : Wire V C Q := Sum.inr (Sum.inr (Sum.inl q))
abbrev zero : Wire V C Q := Sum.inr (Sum.inr (Sum.inr ()))

def sys : Sectors.Sys (Wire V C Q) (Triple C Q) Q where
  lit
    | Sum.inl c => fun i => (sel c i,true)
    | Sum.inr (Sum.inl (c,i)) =>
      ![(sel c i,true),(old (lit c i).1,!(lit c i).2),(slack c i,true)]
    | Sum.inr (Sum.inr (Sum.inl q)) => ![(old (quota q),true),(neg q,true),(zero,true)]
    | Sum.inr (Sum.inr (Sum.inr ())) => ![(zero,true),(zero,true),(zero,false)]
  eqn q := (old (quota q),neg q)

lemma zero_false (τ : Wire V C Q → Bool) (h : (sys lit quota).Ok τ) : τ zero = false := by
  have hh := (SectorProg.triple_iff τ (zero,true) (zero,true) (zero,false)).1 (h (Sum.inr (Sum.inr (Sum.inr ()))))
  cases he : τ zero <;> simp_all [Sectors.Holds]

lemma quota_neg (τ : Wire V C Q → Bool) (h : (sys lit quota).Ok τ) (q : Q) :
    τ (neg q) = !(τ (old (quota q))) := by
  have hh := (SectorProg.triple_iff τ (old (quota q),true) (neg q,true) (zero,true)).1 (h (Sum.inr (Sum.inr (Sum.inl q))))
  have hz := zero_false lit quota τ h
  cases h1 : τ (old (quota q)) <;> cases h2 : τ (neg q) <;> simp_all [Sectors.Holds]

lemma sound (τ : Wire V C Q → Bool) (h : (sys lit quota).Ok τ) :
    Signal.Sat3 lit (τ ∘ old) := by
  intro c
  obtain ⟨i,hi,_⟩ := h (Sum.inl c)
  change τ (sel c i) = true at hi
  have hh := (SectorProg.triple_iff τ (sel c i,true)
    (old (lit c i).1,!(lit c i).2) (slack c i,true)).1 (h (Sum.inr (Sum.inl (c,i))))
  refine ⟨i,?_⟩
  cases he : τ (old (lit c i).1) <;> cases hl : (lit c i).2 <;> simp_all [Sectors.Holds]

noncomputable def extend (σ : V → Bool) (h : Signal.Sat3 lit σ) : Wire V C Q → Bool
  | Sum.inl v => σ v
  | Sum.inr (Sum.inl (c,i,false)) => decide (i = Classical.choose (h c))
  | Sum.inr (Sum.inl (c,i,true)) =>
    !(decide (i = Classical.choose (h c))) && decide (σ (lit c i).1 = (lit c i).2)
  | Sum.inr (Sum.inr (Sum.inl q)) => !(σ (quota q))
  | Sum.inr (Sum.inr (Sum.inr ())) => false

@[simp] lemma extend_old (σ : V → Bool) (h : Signal.Sat3 lit σ) (v : V) :
    extend lit quota σ h (old v) = σ v := rfl

lemma extend_ok (σ : V → Bool) (h : Signal.Sat3 lit σ) :
    (sys lit quota).Ok (extend lit quota σ h) := by
  intro t
  rcases t with c | ⟨c,i⟩ | q | ⟨⟩
  · refine ⟨Classical.choose (h c),?_,fun i hi => ?_⟩
    · simp [Sectors.Holds,sys,extend]
    · simpa [Sectors.Holds,sys,extend] using hi
  · apply (SectorProg.triple_iff _ _ _ _).2
    have hchoose := Classical.choose_spec (h c)
    by_cases hi : i = Classical.choose (h c)
    · subst i
      simp [Sectors.Holds,extend,hchoose]
    · cases he : σ (lit c i).1 <;> cases hl : (lit c i).2 <;>
        simp [Sectors.Holds,extend,hi,he,hl]
  · apply (SectorProg.triple_iff _ _ _ _).2
    cases he : σ (quota q) <;> simp [Sectors.Holds,extend,he]
  · apply (SectorProg.triple_iff _ _ _ _).2
    simp [Sectors.Holds,extend]

variable [Fintype C] [Fintype Q]

lemma sum_true_compl {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (b : Ω → Bool) :
    (∑ o ∈ univ.filter (fun o => b o = true), p o) +
      (∑ o ∈ univ.filter (fun o => !b o = true), p o) = ∑ o, p o := by
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  cases b o <;> simp

omit [Fintype C] [Fintype Q] in
lemma quota_sound {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {τ : Ω → Wire V C Q → Bool}
    (h : (sys lit quota).Meets p τ) (q : Q) :
    ∑ o ∈ univ.filter (fun o => τ o (old (quota q)) = true), p o = 1 / 2 := by
  have he := h.count q
  change ∑ o ∈ univ.filter (fun o => τ o (old (quota q)) = true), p o =
    ∑ o ∈ univ.filter (fun o => τ o (neg q) = true), p o at he
  have hc : ∑ o ∈ univ.filter (fun o => τ o (neg q) = true), p o =
    ∑ o ∈ univ.filter (fun o => !(τ o (old (quota q))) = true), p o := by
    rw [Finset.sum_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : p o = 0
    · simp [ho]
    · rw [quota_neg lit quota _ (h.ok o ho) q]
      cases τ o (old (quota q)) <;> simp
  rw [hc] at he
  have hsum := sum_true_compl p (fun o => τ o (old (quota q)))
  rw [h.total] at hsum
  linarith

omit [Fintype C] [Fintype Q] in
theorem complete {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → V → Bool)
    (h0 : ∀ o, 0 ≤ p o) (h1 : ∑ o, p o = 1) (hs : ∀ o, Signal.Sat3 lit (σ o))
    (hq : ∀ q, ∑ o ∈ univ.filter (fun o => σ o (quota q) = true), p o = 1 / 2) :
    (sys lit quota).Meets p (fun o => extend lit quota (σ o) (hs o)) := by
  refine ⟨h0,h1,fun o _ => extend_ok lit quota _ _,fun q => ?_⟩
  change ∑ o ∈ univ.filter (fun o => σ o (quota q) = true), p o =
    ∑ o ∈ univ.filter (fun o => !(σ o (quota q)) = true), p o
  have hsum := sum_true_compl p (fun o => σ o (quota q))
  rw [h1,hq q] at hsum
  rw [hq q]
  linarith

end FracDenom.ClauseSystem
