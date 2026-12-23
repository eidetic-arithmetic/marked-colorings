/-
A final shift limits the load at the first terminal to two.
At least one of the two complementary demands can use this shift.
-/
import FracDenom.DyadCompile

open SimpleGraph
namespace FracDenom.Dyad
open Seam

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    {f : V ↪ W} {g : W ↪ U} {u v : V} {a b n x y : ℕ}

theorem light (h : ∀ z, z ≤ 3*a+b → Code a b z n) (hx : x ≤ 3*a+b)
    (G : SimpleGraph V) (ho : 3 ≤ Fintype.card V) (e : u ≠ v) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (f : V ↪ W),
      Insert a b x (n+3) G u v H f ∧ (a ≤ x → deg H (f u) ≤ deg G u + 2) := by
  by_cases hl : a ≤ x
  · have hp : 3 ≤ Fintype.card (Plus V 3) := by rw [Fintype.card_sum,Fintype.card_fin]; omega
    obtain ⟨W,i,H,f,t⟩ := (h (x-a) (by omega)).compile (graph G e (n := 3) liftGraph) hp
      ((link e 3).injective.ne (by decide : (2 : Face 3) ≠ 3))
    refine ⟨W,i,H,(old V 3).trans f,⟨t.order,?_,lift_tile.one (by decide) ho e t.layout,
      lift_thin.next e (by decide) (by decide) t.degree,?_⟩,?_⟩
    · have c := t.cost
      rw [Fintype.card_sum,Fintype.card_fin] at c
      omega
    · intro Ω _ _ k m hn hk
      have h' := (t.reads Ω k m hn hk).shift e hn hk
      rwa [show m*(x-a) + m*a = m*x by rw [← mul_add,Nat.sub_add_cancel hl]] at h'
    intro _
    have hd : deg liftGraph 0 ≤ 2 := (Seam.degree _).trans (by decide)
    have hr := (common_degree G e liftGraph (n := 3) (zero (e := e))).trans
      (Nat.add_le_add_left hd _)
    exact (t.degree.other _ ((link e 3).injective.ne (by decide : (2 : Face 3) ≠ 0))
      ((link e 3).injective.ne (by decide : (3 : Face 3) ≠ 0))).trans hr
  obtain ⟨W,i,H,f,t⟩ := ((h x hx).grow (m := n+3) (by omega)).compile G ho e
  exact ⟨W,i,H,f,t,fun e => (hl e).elim⟩

abbrev starter := edge (2 : Fin 3) 1

theorem starter_zero : deg starter 0 = 0 := by
  show (starter.neighborSet 0).ncard = 0
  have h : starter.neighborSet 0 = ∅ := by ext i; simp [starter,edge_adj]
  rw [h,Set.ncard_empty]

theorem starter_degree : DegLE starter 1 := by
  intro i
  have h : ∀ i : Fin 3, ∃ j, ∀ l, starter.Adj i l → l = j := by
    simp only [starter,edge_adj]; decide
  obtain ⟨j,hj⟩ := h i
  exact (Set.ncard_le_ncard (show starter.neighborSet i ⊆ {j} from fun l h => hj l h)).trans
    (by simp)

omit [Fintype W] [Fintype U] in
theorem center {f : Fin 3 ↪ W} (h : Budget starter 0 2 H f)
    (p : Budget H (f 0) (f 1) K g) (hh : a ≤ x → deg H (f 0) ≤ deg starter 0 + 2)
    (hp : a ≤ y → deg K (g (f 0)) ≤ deg H (f 0) + 2) (he : x+y = 3*a+b) :
    deg K (g (f 0)) ≤ 7 ∧ deg K (g (f 1)) ≤ 6 := by
  constructor
  · have h₁ := h.all 0
    have h₂ := p.all (f 0)
    rw [starter_zero] at h₁ hh
    omega
  exact (p.all _).trans (Nat.add_le_add_right
    ((h.other 1 (by decide) (by decide)).trans (starter_degree 1)) _)

theorem load {f : Fin 3 ↪ W} (h : Budget starter 0 2 H f)
    (p : Budget H (f 0) (f 1) K g) (ha : deg K (g (f 0)) ≤ 7)
    (hb : deg K (g (f 1)) ≤ 6) : DegLE (K ⊔ edge (g (f 0)) (g (f 1))) 10 ∧
      deg (K ⊔ edge (g (f 0)) (g (f 1))) (g (f 0)) ≤ 8 ∧
      deg (K ⊔ edge (g (f 0)) (g (f 1))) (g (f 1)) ≤ 8 := by
  let a := g (f 0)
  let b := g (f 1)
  have ext₁ : (K ⊔ edge a b).neighborSet a ⊆ insert b (K.neighborSet a) := by
    intro w hw
    rcases hw with hw|hw
    · exact Or.inr hw
    left
    rw [edge_adj] at hw
    grind
  have ext₂ : (K ⊔ edge a b).neighborSet b ⊆ insert a (K.neighborSet b) := by
    intro w hw
    rcases hw with hw|hw
    · exact Or.inr hw
    left
    rw [edge_adj] at hw
    grind
  have h₁ : deg (K ⊔ edge a b) a ≤ 8 :=
    (Set.ncard_le_ncard ext₁).trans ((Set.ncard_insert_le ..).trans (Nat.add_le_add_right ha _))
  have h₂ : deg (K ⊔ edge a b) b ≤ 8 :=
    (Set.ncard_le_ncard ext₂).trans ((Set.ncard_insert_le ..).trans
      (Nat.add_le_add_right (hb.trans (by decide : 6 ≤ 7)) _))
  refine ⟨?_,h₁,h₂⟩
  intro w
  by_cases hw : a = w
  · subst w; exact h₁.trans (by decide)
  by_cases hw' : b = w
  · subst w; exact h₂.trans (by decide)
  have sub : (K ⊔ edge a b).neighborSet w ⊆ K.neighborSet w := by
    rintro r (h|h)
    · exact h
    rw [edge_adj] at h
    grind
  apply (Set.ncard_le_ncard sub).trans
  by_cases hg : ∃ i, g i = w
  · obtain ⟨i,rfl⟩ := hg
    apply (p.other i (fun e => hw (congrArg g e)) (fun e => hw' (congrArg g e))).trans
    by_cases hf : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hf
      exact (h.all j).trans ((Nat.add_le_add_right (starter_degree j) _).trans (by decide))
    exact h.new _ (not_exists.mp hf)
  exact p.new _ (not_exists.mp hg)

end FracDenom.Dyad
