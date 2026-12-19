/-
Outdegree at most one bounds the number of symbols a vertex can
lose to its outneighbor. Apply this to the two matchings of corners.
-/
import FracDenom.LadderKernel

open Finset
namespace FracDenom.Ladder
open Theta (Slots Assigned Port)

variable {α Ω : Type} [Fintype Ω] {R : α → α → Prop} {B : α → Prop}
    {a : ℕ} {L : α → Finset Ω}

theorem select (hb : ∀ x y, R x y → (B x ↔ ¬ B y))
    (hu : ∀ x y z, R x y → R x z → y = z) (hl : ∀ x, 2*a ≤ (L x).card) :
    ∃ C : α → Finset Ω, (∀ x, C x ⊆ L x) ∧ (∀ x, (C x).card = a) ∧
      ∀ x y, R x y → Disjoint (C x) (C y) := by
  classical
  obtain ⟨C,h⟩ := process hb L a univ
  refine ⟨C,h.allowed,?_,h.proper⟩
  intro x
  apply le_antisymm (h.small x)
  by_contra! hn
  obtain ⟨y,hy⟩ : ∃ y, ∀ z, R x z → z = y := by
    by_cases he : ∃ y, R x y
    · obtain ⟨y,e⟩ := he
      exact ⟨y,fun z f => hu x z y f e⟩
    exact ⟨x,fun z f => (he ⟨z,f⟩).elim⟩
  have hs : L x ⊆ C x ∪ C y := by
    intro u h'
    by_cases e : u ∈ C x
    · exact mem_union_left _ e
    obtain ⟨z,hz,hc⟩ := h.lost x hn u (mem_univ _) h' e
    exact mem_union_right _ ((hy z hz) ▸ hc)
  have h' := (hl x).trans ((card_le_card hs).trans (card_union_le ..))
  have := h.small y
  omega

theorem list_assignment (H : SimpleGraph α) (M : α → α → Prop)
    (hs : ∀ x y, M x y ↔ M y x)
    (step : ∀ {x y z}, H.Adj x y → H.Adj y z → x ≠ z → (M x y ↔ ¬ M y z))
    (hl : ∀ x, 2*a ≤ (L x).card) :
    ∃ C : α → Finset Ω, (∀ x, C x ⊆ L x) ∧ (∀ x, (C x).card = a) ∧
      ∀ x y, H.Adj x y → Disjoint (C x) (C y) := by
  classical
  obtain ⟨f⟩ := even_alternating H M step
  let B := fun x => f x = 0
  let R := fun x y => H.Adj x y ∧ (M x y ↔ B x)
  have h (x y) (e : H.Adj x y) : B x ↔ ¬ B y := by
    have hh := f.valid e
    unfold B
    omega
  have hu (x y z) (e : R x y) (g : R x z) : y = z := by
    by_contra hn
    have he := step e.1.symm g.1 hn
    have ha := e.2
    have hb := g.2
    rw [hs y x] at he
    tauto
  obtain ⟨C,hC,hc,he⟩ := select (R := R) (L := L)
    (fun x y e => h x y e.1) hu hl
  have all (x y) (e : H.Adj x y) : Disjoint (C x) (C y) := by
    by_cases ha : M x y ↔ B x
    · exact he x y ⟨e,ha⟩
    have hb := h x y e
    exact (he y x ⟨e.symm,by rw [hs y x]; tauto⟩).symm
  exact ⟨C,hC,hc,all⟩

theorem matching_lists (G H : SimpleGraph α)
    (hg : ∀ x y z, G.Adj x y → G.Adj x z → y = z)
    (hh : ∀ x y z, H.Adj x y → H.Adj x z → y = z) (hl : ∀ x, 2*a ≤ (L x).card) :
    ∃ C : α → Finset Ω, (∀ x, C x ⊆ L x) ∧ (∀ x, (C x).card = a) ∧
      ∀ x y, (G ⊔ H).Adj x y → Disjoint (C x) (C y) := by
  refine list_assignment _ G.Adj (fun x y => ⟨fun h => h.symm,fun h => h.symm⟩) ?_ hl
  intro x y z e f hn
  refine ⟨fun a b => hn (hg y x z a.symm b),fun b => ?_⟩
  by_contra a
  exact hn (hh y x z ((show _ ∨ _ from e).resolve_left a).symm ((show _ ∨ _ from f).resolve_left b))

variable {V : Type} {G : SimpleGraph V} {t : Slots V}

theorem two_matchings (ht : Assigned G t) (A : V → Port → Finset Ω) (hl : ∀ v p, 2*a ≤ (A v p).card) :
    ∃ E : V → Port → Finset Ω, (∀ v p, E v p ⊆ A v p) ∧ (∀ v p, (E v p).card = a) ∧
      (∀ v p, Disjoint (E v p) (E v (mate p))) ∧
      ∀ x y, G.Adj x y → Disjoint (E x (t x y)) (E y (t y x)) := by
  obtain ⟨C,hC,hc,all⟩ := list_assignment (wires G t) (fun x y => x.1 = y.1)
    (fun _ _ => eq_comm) (alternate ht) (L := fun x => A x.1 x.2) (fun x => hl x.1 x.2)
  exact ⟨fun v p => C (v,p),fun _ _ => hC _,fun _ _ => hc _,
    fun _ _ => all _ _ (.inl ⟨rfl,rfl⟩),fun _ _ e => all _ _ (.inr ⟨e,rfl,rfl⟩)⟩

end FracDenom.Ladder
