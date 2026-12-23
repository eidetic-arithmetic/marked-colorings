/-
If one switch sees just one common symbol, close it with one fresh
symbol at its right end alone. All other marked counts survive.
-/
import FracDenom.BranchForce

open SimpleGraph Finset
namespace FracDenom.Branch

variable {Ω V W : Type} {G : SimpleGraph V} {x y : V} {s : ℕ}

theorem replace_lists [DecidableEq V] [DecidableEq Ω] (f : Fold G Ω s)
    (h : f.joint x y = 1) :
    ∃ u : Fold (G ⊔ edge x y) (Ω ⊕ Unit) s,
      ∀ a, a ≠ y → u.colors a = (f.colors a).disjSum ∅ := by
  let c (v : V) := if v = y then (f.colors v \ f.colors x).disjSum {()}
    else (f.colors v).disjSum (∅ : Finset Unit)
  have hl (v : V) (o : Ω) : Sum.inl o ∈ c v ↔ o ∈ f.colors v ∧ (v = y → o ∉ f.colors x) := by
    unfold c
    split <;> simp_all
  have hr (v : V) (a : Unit) : Sum.inr a ∈ c v ↔ v = y := by
    unfold c
    cases a
    split <;> simp_all
  have sep : ∀ ⦃a b⦄, (G ⊔ edge x y).Adj a b → Disjoint (c a) (c b) := by
    intro a b e
    apply Finset.disjoint_left.mpr
    rintro (o|o) ha hb
    · obtain ⟨ha₁,hx⟩ := (hl ..).mp ha
      obtain ⟨hb₁,hy⟩ := (hl ..).mp hb
      rcases e with he|he
      · exact Finset.disjoint_left.mp (f.separate he) ha₁ hb₁
      rcases ((edge_adj ..).mp he).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hy rfl ha₁
      · exact hx rfl hb₁
    · exact e.ne (((hr ..).mp ha).trans ((hr ..).mp hb).symm)
  refine ⟨⟨c,?_,sep⟩,?_⟩
  · intro v
    by_cases hv : v = y
    · subst v
      have hh := card_sdiff_add_card_inter (f.colors y) (f.colors x)
      rw [inter_comm,show (f.colors x ∩ f.colors y).card = 1 from h,f.size] at hh
      simp only [c,ite_true,card_disjSum,card_singleton,hh]
    · simp [c,hv,f.size]
  · intro a ha
    change c a = _
    simp [c,ha]

theorem replace_one [DecidableEq V] [DecidableEq Ω] (f : Fold G Ω s)
    (h : f.joint x y = 1) :
    ∃ u : Fold (G ⊔ edge x y) (Ω ⊕ Unit) s, ∀ a b, a ≠ y → b ≠ y →
      u.joint a b = f.joint a b := by
  obtain ⟨u,hu⟩ := replace_lists f h
  refine ⟨u,fun a b ha hb => ?_⟩
  simp [Fold.joint,hu _ ha,hu _ hb,disjSum_empty,← map_inter]

variable [Fintype V] [DecidableEq V] {P : Panel W V} {R : Rule W} {d g : ℕ}

theorem Panel.Realizes.spare_on (h : P.Realizes R d g) (b w : W) (hne : w ≠ b)
    (σ : Fin s → W → Bool) (hs : R s σ) {A : Set W} (ha : Silent A σ)
    (hb : (univ.filter fun i => σ i b = true).card = 1) :
    Occurs (P.graph (insert b A)) (P.left w) (Direct.single (P.right w)) s (3*s+1)
      (fun _ => (univ.filter fun i => σ i w = true).card) := by
  obtain ⟨f,hf⟩ := h.complete σ hs ha
  obtain ⟨u,hu⟩ := replace_one (x := P.left b) (y := P.right b) f ((hf.read b).trans hb)
  rw [h.toggle]
  refine ⟨_,inferInstance,inferInstance,u,by simp [mul_comm],fun _ => ?_⟩
  exact (hu _ _ (h.separate w b) (h.injective.ne hne)).trans (hf.read _)

theorem Panel.Realizes.spare (h : P.Realizes R d g) (b w : W) (hne : w ≠ b)
    (σ : Fin s → W → Bool) (hs : R s σ) (hb : (univ.filter fun i => σ i b = true).card = 1) :
    Occurs (P.graph {b}) (P.left w) (Direct.single (P.right w)) s (3*s+1)
      (fun _ => (univ.filter fun i => σ i w = true).card) := by
  simpa using h.spare_on b w hne σ hs (A := ∅) (by simp [Silent]) hb

end FracDenom.Branch
