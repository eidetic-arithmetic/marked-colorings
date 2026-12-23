/-
Exact realization of integer bag tables, including the number
of copies of every event on any one bag.
-/
import FracDenom.TreeArrange

open Finset SimpleGraph
namespace FracDenom.Tree

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {n t : ℕ}
    {B : V → Finset V} {rk : V → ℕ} {par : V → V}
    {w : V → Finset V → ℕ} {L : V → Fin n → Finset V}

def sectionAt (L : V → Fin n → Finset V) (i : Fin n) : Finset V :=
  univ.filter fun v => v ∈ L v i

variable (hE : Elim G t univ B rk)
    (hp : ∀ v, rk v ≠ 0 → rk (par v) < rk v ∧ X B v ⊆ B (par v))
    (he : ∀ v, rk v ≠ 0 → ∀ i, L v i ∩ X B v = L (par v) i ∩ X B v)

include hE hp he in
theorem section_mem (v x : V) (i : Fin n) (h : x ∈ B v) :
    x ∈ sectionAt L i ↔ x ∈ L v i := by
  induction v using WellFounded.induction (InvImage.wf rk Nat.lt_wfRel.wf) with
  | h u ih =>
    by_cases e : x = u
    · simp [e,sectionAt]
    have h₀ := (hE.sub u (mem_univ _) x h e).2
    have hn : rk u ≠ 0 := by omega
    have h₁ : x ∈ X B u := mem_erase.mpr ⟨e,h⟩
    have h₂ := hp u hn
    rw [ih (par u) h₂.1 (h₂.2 h₁)]
    have h₃ : (x ∈ L u i ∩ X B u) ↔ (x ∈ L (par u) i ∩ X B u) := by rw [he u hn i]
    simpa only [mem_inter,h₁,and_true] using h₃.symm

include hE hp he in
theorem section_independent (hi : ∀ v i, G.IsIndepSet (L v i : Set V)) (i : Fin n) :
    G.IsIndepSet (sectionAt L i : Set V) := by
  have forward (x y : V) (hx : x ∈ sectionAt L i) (hy : y ∈ sectionAt L i)
      (e : G.Adj x y) (hr : rk x < rk y) : False :=
    hi y i ((section_mem hE hp he y x i (hE.adj x (mem_univ _) y (mem_univ _) e hr)).mp hx)
      ((section_mem hE hp he y y i (hE.mem y (mem_univ _))).mp hy) e.ne e
  intro x hx y hy hn e
  rcases lt_trichotomy (rk x) (rk y) with h|h|h
  · exact forward x y hx hy e h
  · exact hn (hE.inj x (mem_univ _) y (mem_univ _) h)
  exact forward y x hy hx e.symm h

include hE hp in
theorem MatchRows.realize (h : MatchRows B rk par w)
    (hs : ∀ v S, w v S ≠ 0 → S ⊆ B v ∧ G.IsIndepSet (S : Set V))
    (ht : ∀ v, ∑ S, w v S = n) :
    ∃ J : Fin n → Finset V, (∀ i, G.IsIndepSet (J i : Set V)) ∧
      ∀ v (P : Finset V → Prop) [DecidablePred P],
        (univ.filter fun i => P (J i ∩ B v)).card = ∑ S ∈ univ.filter P, w v S := by
  obtain ⟨L,hL,hw,he⟩ := h.lists (fun v e => (hp v e).1) ht
  refine ⟨sectionAt L,section_independent hE hp he (fun v i => (hs _ _ (hL v i)).2),?_⟩
  have h₁ (v : V) (i : Fin n) : sectionAt L i ∩ B v = L v i := by
    ext x
    rw [mem_inter]
    constructor
    · exact fun g => (section_mem hE hp he v x i g.2).mp g.1
    intro hx
    have hh := (hs v _ (hL v i)).1 hx
    exact ⟨(section_mem hE hp he v x i hh).mpr hx,hh⟩
  intro v P _
  simpa only [h₁] using hw v P

end FracDenom.Tree
