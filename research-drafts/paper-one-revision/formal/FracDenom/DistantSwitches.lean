/-
One physical edge per unordered pair of labels. All such edges form a
matching, with one additional terminal reserved at every label.
-/
import FracDenom.DistantCell

open SimpleGraph
namespace FracDenom.Distant.Mount

variable {V W U : Type} [Fintype U] [DecidableEq U] {p k g d : ℕ}
    (B : Mount V W U p k g d) (F : SimpleGraph V)

def tip (x : V) := (x,B.port none)
def pin (x y : V) := (x,B.port (some (B.slot x y)))

theorem tip_injective : Function.Injective B.tip := fun _ _ h => congrArg Prod.fst h

theorem pin_injective : Function.Injective (Function.uncurry B.pin) := by
  rintro ⟨x,y⟩ ⟨v,w⟩ he
  have h : x = v := congrArg (Prod.fst : V × U → V) he
  subst v
  exact Prod.ext rfl ((B.slot x).injective (Option.some.inj (B.port.injective (congrArg Prod.snd he))))

theorem free (v x y : V) : B.tip v ≠ B.pin x y :=
  fun h => nomatch (B.port.injective (congrArg Prod.snd h))

def tests : SimpleGraph (V × U) where
  Adj x y := F.Adj x.1 y.1 ∧ x.2 = B.port (some (B.slot x.1 y.1)) ∧ y.2 = B.port (some (B.slot y.1 x.1))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def net := pieces V B.Q ⊔ B.tests F

theorem test (x y : V × U) :
    (B.tests F).Adj x y ↔ ∃ v w, F.Adj v w ∧ B.pin v w = x ∧ B.pin w v = y := by
  constructor
  · intro e
    exact ⟨_,_,e.1,Prod.ext rfl e.2.1.symm,Prod.ext rfl e.2.2.symm⟩
  · rintro ⟨v,w,e,rfl,rfl⟩
    exact ⟨e,rfl,rfl⟩

theorem single (x y : V) :
    B.net (F ⊔ edge x y) = B.net F ⊔ edge (B.pin x y) (B.pin y x) := by
  apply le_antisymm
  · intro a b he
    rcases he with he|he
    · exact Or.inl (Or.inl he)
    obtain ⟨v,w,e,rfl,rfl⟩ := (B.test ..).mp he
    rcases e with e|e
    · exact Or.inl (Or.inr ⟨e,rfl,rfl⟩)
    refine Or.inr ((edge_adj ..).mpr ⟨?_,fun h => e.ne (congrArg Prod.fst h)⟩)
    rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · refine sup_le ?_ ((edge_le_iff _).mpr ?_)
    · intro a b he
      exact he.imp id fun h => ⟨Or.inl h.1,h.2⟩
    by_cases he : x = y
    · exact Or.inl (by rw [he])
    exact Or.inr (Or.inr ⟨Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,he⟩),rfl,rfl⟩)

theorem read_test (x y : V) : (B.net F).Adj (B.pin x y) (B.pin y x) ↔ F.Adj x y := by
  constructor
  · rintro (e|e)
    · have he : x = y := e.1
      exact (e.2.ne (by rw [he])).elim
    · exact e.1
  exact fun e => Or.inr ⟨e,rfl,rfl⟩

theorem no_tip (x y : V) : ¬ (B.net F).Adj (B.tip x) (B.tip y) := by
  rintro (e|e)
  · exact e.2.ne rfl
  · exact nomatch (B.port.injective e.2.1)

theorem across : Across V (Set.range B.port) (B.tests F) := by
  refine ⟨fun e => e.1.ne,fun e => ⟨_,e.2.1.symm⟩,?_⟩
  intro x y z e f
  have h : y.1 = z.1 := (B.slot x.1).injective (Option.some.inj (B.port.injective (e.2.1.symm.trans f.2.1)))
  exact Prod.ext h (by rw [e.2.2,f.2.2,h])

theorem across_extra (a b : V) :
    Across V (Set.range B.port) (B.tests F ⊔ edge (B.tip a) (B.tip b)) := by
  have he {x y : V × U} (e : (edge (B.tip a) (B.tip b)).Adj x y) :
      x.2 = B.port none ∧ y.2 = B.port none := by
    rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
  constructor
  · intro x y e
    rcases e with h|h
    · exact (B.across F).different h
    · exact fun h₁ => h.ne (Prod.ext h₁ ((he h).1.trans (he h).2.symm))
  · intro x y e
    rcases e with h|h
    · exact (B.across F).uses h
    · exact ⟨_,(he h).1.symm⟩
  · intro x y z e f
    rcases e with e|e <;> rcases f with f|f
    · exact (B.across F).unique e f
    · exact nomatch (B.port.injective ((he f).1.symm.trans e.2.1))
    · exact nomatch (B.port.injective ((he e).1.symm.trans f.2.1))
    · rw [edge_adj] at e f
      grind

theorem apart : ∀ u ∈ Set.range B.port, ∀ v ∈ Set.range B.port, u ≠ v → Girth.Far B.Q g u v := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
  exact B.far i j (fun h => e (congrArg B.port h))

theorem wide_net : g ≤ (B.net F).egirth := (B.across F).wide B.wide B.apart

theorem wide_edge (a b : V) : g ≤ (B.net F ⊔ edge (B.tip a) (B.tip b)).egirth := by
  rw [net,sup_assoc]
  exact (B.across_extra F a b).wide B.wide B.apart

variable [Finite V]

theorem degree_net : DegLE (B.net F) (d+1) := (B.across F).degree B.degree

theorem degree_edge (a b : V) : DegLE (B.net F ⊔ edge (B.tip a) (B.tip b)) (d+1) := by
  rw [net,sup_assoc]
  exact (B.across_extra F a b).degree B.degree

end FracDenom.Distant.Mount
