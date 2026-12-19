/-
Disjoint copies of a graph with distant terminals. Adding an
arbitrary matching across copies at these terminals preserves girth.
-/
import FracDenom.GirthWedge
import FracDenom.GirthAdd

open SimpleGraph
namespace FracDenom.Distant
open Girth

variable {U V : Type} {Q : SimpleGraph U} {g d : ℕ}

def pieces (V : Type) (Q : SimpleGraph U) : SimpleGraph (V × U) where
  Adj x y := x.1 = y.1 ∧ Q.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def place (v : V) : U ↪ V × U := ⟨Prod.mk v,fun _ _ he => congrArg Prod.snd he⟩

theorem pieces_wide (V : Type) (hg : g ≤ Q.egirth) : g ≤ (pieces V Q).egirth := by
  classical
  apply le_egirth.mpr
  intro x w hw
  cases w with
  | nil => exact (hw.ne_nil rfl).elim
  | @cons _ y _ e w =>
    let r (z : V × U) := if z.1 = y.1 then z.2 else y.2
    have hr : Side Q (pieces V Q) (place y.1) r := by
      constructor
      intro a b ha
      by_cases hx : a.1 = y.1
      · right
        have hb := ha.1.symm.trans hx
        simp only [r,hx,hb,ite_true]
        exact ⟨ha.2,Prod.ext hx.symm rfl,Prod.ext hb.symm rfl⟩
      · left; simp [r,← ha.1,hx]
    apply hr.long hg _ hw.isTrail
    simp only [r,e.1,ite_true]
    exact e.2.ne

structure Across (V : Type) (port : Set U) (M : SimpleGraph (V × U)) : Prop where
  different : ∀ {x y}, M.Adj x y → x.1 ≠ y.1
  uses : ∀ {x y}, M.Adj x y → x.2 ∈ port
  unique : ∀ {x y z}, M.Adj x y → M.Adj x z → y = z

variable {port : Set U} {M : SimpleGraph (V × U)}
    (h : Across V port M)

include h in
theorem Across.degree [Finite U] [Finite V] (hd : DegLE Q d) : DegLE (pieces V Q ⊔ M) (d+1) := by
  classical
  intro x
  rw [neighborSet_sup]
  have hm : (M.neighborSet x).Subsingleton := fun _ hy _ hz => h.unique hy hz
  have hs : (pieces V Q).neighborSet x ⊆ place x.1 '' Q.neighborSet x.2 :=
    fun y he => ⟨y.2,he.2,Prod.ext he.1 rfl⟩
  have hi := (Set.toFinite (Q.neighborSet x.2))
  have ht : (Q.neighborSet x.2).Finite := by
    exact hi
  let _ := hm.finite.fintype
  exact (Set.ncard_union_le ..).trans (Nat.add_le_add
    ((Set.ncard_le_ncard hs (ht.image _)).trans ((Set.ncard_image_le ht).trans (hd _)))
    (Set.ncard_le_one_iff_subsingleton.mpr hm))

include h

theorem Across.delay (hp : ∀ u ∈ port, ∀ v ∈ port, u ≠ v → Far Q g u v)
    {x y z : V × U} (e : M.Adj x y)
    (w : (pieces V Q ⊔ M).Walk z y) (hw : s(x,y) ∉ w.edges)
    (hx : x.1 = z.1) (q : Q.Walk x.2 z.2) : g ≤ q.length + w.length := by
  induction w with
  | nil => exact (h.different e hx).elim
  | @cons z b y a w ih =>
    rw [Walk.edges_cons,List.mem_cons,not_or] at hw
    rcases a with a|a
    · have hl := ih e hw.2 (hx.trans a.1) (q.concat a.2)
      rw [Walk.length_concat] at hl
      rw [Walk.length_cons]
      omega
    · have hz : x.2 ≠ z.2 := by
        intro hz
        have he := Prod.ext hx hz
        subst z
        have hb := h.unique e a
        exact hw.1 (by rw [hb])
      exact (hp _ (h.uses e) _ (h.uses a) hz q).trans (Nat.le_add_right ..)

theorem Across.wide (hg : g ≤ Q.egirth)
    (hp : ∀ u ∈ port, ∀ v ∈ port, u ≠ v → Far Q g u v) :
    g ≤ (pieces V Q ⊔ M).egirth := by
  apply protect (pieces_wide V hg)
  intro x y e he w hw
  simpa using h.delay hp (e.resolve_left he) w hw rfl .nil

end FracDenom.Distant
