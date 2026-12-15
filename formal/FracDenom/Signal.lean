/-
The signal graph with two kinds of clause gadget.

A 3-CNF with some two-literal clauses becomes a graph with palette vertices `T, F, D`, two
literal vertices per variable (adjacent to each other and to `D`) and one gadget per clause.
A three-literal clause `u ∨ v ∨ t` is the five-vertex gadget `R(u, v, h), R(h, t, T)` with a
fresh Boolean `h` (checked by `decide` in `gadget_sound`, `gadget_complete`); a two-literal clause `u ∨ v` is the
two-vertex gadget `R(u, v, T)`: an adjacent pair `p, q` with `p ~ u`, `q ~ v` and both adjacent
to `T`.  In a proper colouring with `T = 0`, `p` and `q` take the colours `1, 2` in some order,
which is impossible exactly when `u` and `v` are both false (both coloured `1`).

Palette-fixed proper colourings are exactly the satisfying assignments, extended
(`sat_of_proper`, `colOf_proper`).  The edge list `edgesU` has `3 |Var| + 11 |Cl| + 5 |Cl₂|`
entries.
-/
import FracDenom.Labeled

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Signal

/-! ### The clause gadget -/

/-- The local constraints of the clause gadget on colors, with `T = 0` and `D = 2`. -/
def GOk (u v t h p1 q1 p2 q2 : Fin 3) : Prop :=
  h ≠ 2 ∧ p1 ≠ q1 ∧ p1 ≠ u ∧ p1 ≠ h ∧ q1 ≠ v ∧ q1 ≠ h ∧ p2 ≠ q2 ∧ p2 ≠ h ∧ p2 ≠ 0 ∧
    q2 ≠ t ∧ q2 ≠ 0

instance (u v t h p1 q1 p2 q2 : Fin 3) : Decidable (GOk u v t h p1 q1 p2 q2) := by
  unfold GOk; infer_instance

/-- Soundness of the gadget: a proper coloring makes some literal true (color `0`). -/
lemma gadget_sound : ∀ u v t h p1 q1 p2 q2 : Fin 3, u ≠ 2 → v ≠ 2 → t ≠ 2 →
    GOk u v t h p1 q1 p2 q2 → u = 0 ∨ v = 0 ∨ t = 0 := by decide

/-- Completion colors of the gadget. -/
def gtab : Fin 3 → Fin 3 → Fin 3 → Fin 5 → Fin 3 :=
  ![![![![0, 1, 2, 1, 2], ![0, 1, 2, 1, 2], ![0, 0, 0, 0, 0]],
      ![![0, 1, 2, 1, 2], ![0, 1, 2, 1, 2], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]],
    ![![![0, 2, 1, 1, 2], ![0, 2, 1, 1, 2], ![0, 0, 0, 0, 0]],
      ![![1, 0, 2, 2, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]],
    ![![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]]]

/-- Completeness of the gadget: a satisfied clause extends. -/
lemma gadget_complete : ∀ u v t : Fin 3, u ≠ 2 → v ≠ 2 → t ≠ 2 → (u = 0 ∨ v = 0 ∨ t = 0) →
    GOk u v t (gtab u v t 0) (gtab u v t 1) (gtab u v t 2) (gtab u v t 3) (gtab u v t 4) := by
  decide

/-! ### The two-literal gadget -/

/-- The local constraints of the two-literal gadget, with `T = 0`. -/
def G2Ok (u v p q : Fin 3) : Prop := p ≠ q ∧ p ≠ u ∧ q ≠ v ∧ p ≠ 0 ∧ q ≠ 0

instance (u v p q : Fin 3) : Decidable (G2Ok u v p q) := by unfold G2Ok; infer_instance

lemma gadget2_sound : ∀ u v p q : Fin 3, u ≠ 2 → v ≠ 2 → G2Ok u v p q → u = 0 ∨ v = 0 := by
  decide

/-- Completion colours of the two-literal gadget. -/
def g2tab : Fin 3 → Fin 3 → Fin 2 → Fin 3 :=
  ![![![1, 2], ![1, 2], ![1, 2]], ![![2, 1], ![1, 2], ![1, 2]], ![![1, 2], ![1, 2], ![1, 2]]]

lemma gadget2_complete : ∀ u v : Fin 3, u ≠ 2 → v ≠ 2 → (u = 0 ∨ v = 0) →
    G2Ok u v (g2tab u v 0) (g2tab u v 1) := by decide

/-! ### The construction -/

section Construction

variable {Var Cl Cl₂ J : Type} [Fintype Var] [DecidableEq Var] [Fintype Cl] [DecidableEq Cl]
  [Fintype Cl₂] [DecidableEq Cl₂] [Fintype J] [DecidableEq J]
variable (lit : Cl → Fin 3 → Var × Bool) (lit₂ : Cl₂ → Fin 2 → Var × Bool)

/-- A satisfying assignment of a family of three-literal clauses (the CNF predicate used for
the Tseitin forms in `Circuit.lean`). -/
def Sat3 (σ : Var → Bool) : Prop := ∀ c, ∃ k, σ (lit c k).1 = (lit c k).2

/-- A satisfying assignment of both clause families. -/
def Sat (σ : Var → Bool) : Prop :=
  (∀ c, ∃ k, σ (lit c k).1 = (lit c k).2) ∧ ∀ c, ∃ k, σ (lit₂ c k).1 = (lit₂ c k).2

/-- Vertices of the signal graph. -/
abbrev U (Var Cl Cl₂ : Type) := Fin 3 ⊕ (Var × Bool) ⊕ (Cl × Fin 5) ⊕ (Cl₂ × Fin 2)

instance : DecidableEq (U Var Cl Cl₂) := instDecidableEqSum

instance : Fintype (U Var Cl Cl₂) := instFintypeSum _ _

/-- Palette vertex. -/
abbrev pal (k : Fin 3) : U Var Cl Cl₂ := Sum.inl k

/-- Literal vertex. -/
abbrev litV (l : Var × Bool) : U Var Cl Cl₂ := Sum.inr (Sum.inl l)

/-- Gadget vertex of a three-literal clause. -/
abbrev gad (c : Cl) (i : Fin 5) : U Var Cl Cl₂ := Sum.inr (Sum.inr (Sum.inl (c, i)))

/-- Gadget vertex of a two-literal clause. -/
abbrev gad₂ (c : Cl₂) (i : Fin 2) : U Var Cl Cl₂ := Sum.inr (Sum.inr (Sum.inr (c, i)))

/-- Edges of the signal graph (one orientation each). -/
def E (x y : U Var Cl Cl₂) : Prop :=
  (∃ v, x = litV (v, true) ∧ y = litV (v, false)) ∨
  (∃ l, x = litV l ∧ y = pal 2) ∨
  (∃ c, x = gad c 0 ∧ y = pal 2) ∨
  (∃ c, x = gad c 1 ∧ (y = gad c 2 ∨ y = litV (lit c 0) ∨ y = gad c 0)) ∨
  (∃ c, x = gad c 2 ∧ (y = litV (lit c 1) ∨ y = gad c 0)) ∨
  (∃ c, x = gad c 3 ∧ (y = gad c 4 ∨ y = gad c 0 ∨ y = pal 0)) ∨
  (∃ c, x = gad c 4 ∧ (y = litV (lit c 2) ∨ y = pal 0)) ∨
  (∃ c, x = gad₂ c 0 ∧ (y = gad₂ c 1 ∨ y = litV (lit₂ c 0) ∨ y = pal 0)) ∨
  (∃ c, x = gad₂ c 1 ∧ (y = litV (lit₂ c 1) ∨ y = pal 0))

lemma E_ne {x y : U Var Cl Cl₂} (h : E lit lit₂ x y) : x ≠ y := by
  rcases h with ⟨v, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ |
    ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩
  all_goals first
    | (intro h'; simp at h')
    | (rcases h with rfl | rfl | rfl <;> intro h' <;> simp at h')

/-- No edge meets the palette vertex `pal 1`. -/
lemma pal1_not_E {x y : U Var Cl Cl₂} (h : E lit lit₂ x y) : x ≠ pal 1 ∧ y ≠ pal 1 := by
  rcases h with ⟨v, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ |
    ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · rcases h with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
  · rcases h with rfl | rfl <;> exact ⟨by simp, by simp⟩
  · rcases h with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
  · rcases h with rfl | rfl <;> exact ⟨by simp, by simp⟩
  · rcases h with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
  · rcases h with rfl | rfl <;> exact ⟨by simp, by simp⟩

/-- Properness of a vertex colouring. -/
def Proper (col : U Var Cl Cl₂ → Fin 3) : Prop := ∀ x y, E lit lit₂ x y → col x ≠ col y

/-- From a proper colouring with the palette fixed, the induced assignment satisfies. -/
lemma sat_of_proper {col : U Var Cl Cl₂ → Fin 3} (hp : Proper lit lit₂ col)
    (hpal : ∀ k, col (pal k) = k) :
    Sat lit lit₂ (fun v => decide (col (litV (v, true)) = 0)) ∧
      ∀ l : Var × Bool, col (litV l) = 0 ↔ decide (col (litV (l.1, true)) = 0) = l.2 := by
  have hD : ∀ l : Var × Bool, col (litV l) ≠ 2 := fun l h =>
    hp _ _ (Or.inr (Or.inl ⟨l, rfl, rfl⟩)) (by rw [h, hpal])
  have hlit : ∀ l : Var × Bool, col (litV l) = 0 ↔ decide (col (litV (l.1, true)) = 0) = l.2 := by
    rintro ⟨v, s⟩
    cases s
    · have hne := hp _ _ (Or.inl ⟨v, rfl, rfl⟩)
      have h1 := hD (v, true)
      have h2 := hD (v, false)
      simp only [decide_eq_false_iff_not]
      constructor
      · intro h0 h0'; exact hne (h0'.trans h0.symm)
      · intro h0
        revert hne h1 h2 h0
        generalize col (litV (v, true)) = a
        generalize col (litV (v, false)) = b
        revert a b; decide
    · simp
  have hE : ∀ x y, E lit lit₂ x y → col x ≠ col y := hp
  have hT : col (pal 0) = 0 := hpal 0
  refine ⟨⟨fun c => ?_, fun c => ?_⟩, hlit⟩
  · have g := gadget_sound (col (litV (lit c 0))) (col (litV (lit c 1))) (col (litV (lit c 2)))
      (col (gad c 0)) (col (gad c 1)) (col (gad c 2)) (col (gad c 3)) (col (gad c 4))
      (hD _) (hD _) (hD _)
    have h0 : col (gad c 0) ≠ 2 := by
      have := hE _ _ (Or.inr (Or.inr (Or.inl ⟨c, rfl, rfl⟩))); rwa [hpal] at this
    have := g ⟨h0,
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl rfl⟩)))),
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inr (Or.inl rfl)⟩)))),
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inr (Or.inr rfl)⟩)))),
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl rfl⟩))))),
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inr rfl⟩))))),
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl rfl⟩)))))),
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inr (Or.inl rfl)⟩)))))),
      by have := hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, rfl, Or.inr (Or.inr rfl)⟩)))))); rwa [hT] at this,
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, Or.inl rfl⟩))))))),
      by have := hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, rfl, Or.inr rfl⟩))))))); rwa [hT] at this⟩
    rcases this with h | h | h
    · exact ⟨0, ((hlit _).1 h)⟩
    · exact ⟨1, ((hlit _).1 h)⟩
    · exact ⟨2, ((hlit _).1 h)⟩
  · have g := gadget2_sound (col (litV (lit₂ c 0))) (col (litV (lit₂ c 1)))
      (col (gad₂ c 0)) (col (gad₂ c 1)) (hD _) (hD _)
    have := g ⟨
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, rfl, Or.inl rfl⟩)))))))),
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, rfl, Or.inr (Or.inl rfl)⟩)))))))),
      hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, rfl, Or.inl rfl⟩)))))))),
      by have := hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, rfl, Or.inr (Or.inr rfl)⟩)))))))); rwa [hT] at this,
      by have := hE _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨c, rfl, Or.inr rfl⟩)))))))); rwa [hT] at this⟩
    rcases this with h | h
    · exact ⟨0, ((hlit _).1 h)⟩
    · exact ⟨1, ((hlit _).1 h)⟩

/-- The canonical colouring of a satisfying assignment. -/
def colOf (σ : Var → Bool) : U Var Cl Cl₂ → Fin 3
  | Sum.inl k => k
  | Sum.inr (Sum.inl (v, s)) => if σ v = s then 0 else 1
  | Sum.inr (Sum.inr (Sum.inl (c, i))) =>
      gtab (if σ (lit c 0).1 = (lit c 0).2 then 0 else 1)
        (if σ (lit c 1).1 = (lit c 1).2 then 0 else 1)
        (if σ (lit c 2).1 = (lit c 2).2 then 0 else 1) i
  | Sum.inr (Sum.inr (Sum.inr (c, i))) =>
      g2tab (if σ (lit₂ c 0).1 = (lit₂ c 0).2 then 0 else 1)
        (if σ (lit₂ c 1).1 = (lit₂ c 1).2 then 0 else 1) i

lemma colOf_litV (σ : Var → Bool) (l : Var × Bool) :
    colOf lit lit₂ σ (litV l) = if σ l.1 = l.2 then 0 else 1 := rfl

lemma colOf_pal (σ : Var → Bool) (k : Fin 3) : colOf lit lit₂ σ (pal k) = k := rfl

lemma colOf_proper {σ : Var → Bool} (hσ : Sat lit lit₂ σ) : Proper lit lit₂ (colOf lit lit₂ σ) := by
  intro x y hxy
  have hb : ∀ l : Var × Bool, colOf lit lit₂ σ (litV l) ≠ 2 := fun l => by
    rw [colOf_litV]; split_ifs <;> decide
  have hg : ∀ c, GOk (colOf lit lit₂ σ (litV (lit c 0))) (colOf lit lit₂ σ (litV (lit c 1)))
      (colOf lit lit₂ σ (litV (lit c 2))) (colOf lit lit₂ σ (gad c 0)) (colOf lit lit₂ σ (gad c 1))
      (colOf lit lit₂ σ (gad c 2)) (colOf lit lit₂ σ (gad c 3)) (colOf lit lit₂ σ (gad c 4)) := by
    intro c
    apply gadget_complete _ _ _ (hb _) (hb _) (hb _)
    obtain ⟨k, hk⟩ := hσ.1 c
    simp only [colOf_litV]
    fin_cases k <;> simp at hk <;> simp [hk]
  have hg2 : ∀ c, G2Ok (colOf lit lit₂ σ (litV (lit₂ c 0))) (colOf lit lit₂ σ (litV (lit₂ c 1)))
      (colOf lit lit₂ σ (gad₂ c 0)) (colOf lit lit₂ σ (gad₂ c 1)) := by
    intro c
    apply gadget2_complete _ _ (hb _) (hb _)
    obtain ⟨k, hk⟩ := hσ.2 c
    simp only [colOf_litV]
    fin_cases k <;> simp at hk <;> simp [hk]
  rcases hxy with ⟨v, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ |
    ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩
  · simp only [colOf_litV]; cases σ v <;> simp
  · exact hb l
  · exact (hg c).1
  · rcases h with rfl | rfl | rfl
    · exact (hg c).2.1
    · exact (hg c).2.2.1
    · exact (hg c).2.2.2.1
  · rcases h with rfl | rfl
    · exact (hg c).2.2.2.2.1
    · exact (hg c).2.2.2.2.2.1
  · rcases h with rfl | rfl | rfl
    · exact (hg c).2.2.2.2.2.2.1
    · exact (hg c).2.2.2.2.2.2.2.1
    · exact (hg c).2.2.2.2.2.2.2.2.1
  · rcases h with rfl | rfl
    · exact (hg c).2.2.2.2.2.2.2.2.2.1
    · exact (hg c).2.2.2.2.2.2.2.2.2.2
  · rcases h with rfl | rfl | rfl
    · exact (hg2 c).1
    · exact (hg2 c).2.1
    · exact (hg2 c).2.2.2.1
  · rcases h with rfl | rfl
    · exact (hg2 c).2.2.1
    · exact (hg2 c).2.2.2.2

/-! ### The edge list -/

/-- Index of the edges of the signal graph. -/
abbrev EIdx (Var Cl Cl₂ : Type) :=
  Var ⊕ (Var × Bool) ⊕ Cl ⊕ (Cl × Fin 3) ⊕ (Cl × Fin 2) ⊕ (Cl × Fin 3) ⊕ (Cl × Fin 2) ⊕
    (Cl₂ × Fin 3) ⊕ (Cl₂ × Fin 2)

/-- The edges of the signal graph. -/
def edgeOf : EIdx Var Cl Cl₂ → U Var Cl Cl₂ × U Var Cl Cl₂
  | Sum.inl v => (litV (v, true), litV (v, false))
  | Sum.inr (Sum.inl l) => (litV l, pal 2)
  | Sum.inr (Sum.inr (Sum.inl c)) => (gad c 0, pal 2)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i)))) =>
      (gad c 1, ![gad c 2, litV (lit c 0), gad c 0] i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i))))) =>
      (gad c 2, ![litV (lit c 1), gad c 0] i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i)))))) =>
      (gad c 3, ![gad c 4, gad c 0, pal 0] i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i))))))) =>
      (gad c 4, ![litV (lit c 2), pal 0] i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i)))))))) =>
      (gad₂ c 0, ![gad₂ c 1, litV (lit₂ c 0), pal 0] i)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, i)))))))) =>
      (gad₂ c 1, ![litV (lit₂ c 1), pal 0] i)

/-- The edges of the signal graph, as a finite set. -/
noncomputable def edgesU : Finset (U Var Cl Cl₂ × U Var Cl Cl₂) := univ.image (edgeOf lit lit₂)

lemma mem_edgesU {x y : U Var Cl Cl₂} (h : E lit lit₂ x y) : (x, y) ∈ edgesU lit lit₂ := by
  unfold edgesU
  rw [Finset.mem_image]
  rcases h with ⟨v, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ |
    ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩
  · exact ⟨Sum.inl v, Finset.mem_univ _, rfl⟩
  · exact ⟨Sum.inr (Sum.inl l), Finset.mem_univ _, rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, rfl⟩
  · rcases h with rfl | rfl | rfl
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 0)))), Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 1)))), Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 2)))), Finset.mem_univ _, rfl⟩
  · rcases h with rfl | rfl
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 0))))), Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 1))))), Finset.mem_univ _, rfl⟩
  · rcases h with rfl | rfl | rfl
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 0)))))),
        Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 1)))))),
        Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 2)))))),
        Finset.mem_univ _, rfl⟩
  · rcases h with rfl | rfl
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 0))))))),
        Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 1))))))),
        Finset.mem_univ _, rfl⟩
  · rcases h with rfl | rfl | rfl
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 0)))))))),
        Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 1)))))))),
        Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, 2)))))))),
        Finset.mem_univ _, rfl⟩
  · rcases h with rfl | rfl
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, 0)))))))),
        Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, 1)))))))),
        Finset.mem_univ _, rfl⟩

lemma card_edgesU : (edgesU lit lit₂).card ≤
    3 * Fintype.card Var + 11 * Fintype.card Cl + 5 * Fintype.card Cl₂ := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  ring

end Construction

end FracDenom.Signal
