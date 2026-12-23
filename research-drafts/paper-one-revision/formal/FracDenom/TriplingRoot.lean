/-
Only the three designated groups can occur outside the six-letter palette. At the root only one can.
-/
import FracDenom.TriplingEntry

open Finset SimpleGraph
namespace FracDenom.Tripling


open Triples SixRoutes PaletteCore
open EdgeGrid (pairs)
open Doubling (Groups)
open scoped Classical
variable {n k m t d : ℕ} {V Ω : Type} {G : SimpleGraph V} {x y r : V}
variable {C Z U T e f : Finset (Fin n)} {a b z : Fin n} {J Q : Finset (Finset (Fin n))}
variable {D R M N : Finset Ω} {P : Fin n → Finset Ω} {o : Ω}
variable {u v : Bool}
variable {w : Test C} {i j : Row C}
variable {A : V → Test C → Bool → Finset Ω}
variable {B : Fold (graph C G r) Ω t}

variable [Fintype Ω]

section
variable {I : Type} {W H L E : Finset I} {K : Finset (Finset I)}
    {F : Finset I → Finset Ω} {Y : I → Finset Ω}

theorem subgroups (p : Anchor W k F H K D Y) (h : L ⊆ W) (d : Disjoint L H) :
    Groups L k Y := by
  have t : L ⊆ W \ H := fun _ i => mem_sdiff.mpr ⟨h i,disjoint_left.mp d i⟩
  exact ⟨fun _ i => p.groups.size _ (t i),fun _ i _ j n => p.groups.apart (t i) (t j) n⟩

theorem outside_triple (p : Anchor W k F H K D Y) (j : E ∈ K) {a : I}
    (i : a ∈ W) (l : a ∉ H) :
    ∃ T ∈ tri W, (∀ x, x ∈ T → x = a ∨ x ∈ E) ∧ Y a ⊆ F T :=
  ⟨_,p.extend j (mem_sdiff.mpr ⟨i,l⟩),fun _ h => mem_insert.mp h,
     p.found j (mem_sdiff.mpr ⟨i,l⟩)⟩

theorem outside_name (p : Anchor W k F H K D Y) (n : o ∉ D) :
    ∃ a, a ∉ H ∧ o ∈ Y a := by
  obtain ⟨a,i,j⟩ := p.other n
  exact ⟨a,(mem_sdiff.mp i).2,j⟩

end

theorem Ready.groups (p : Ready B k U J D P w) : Groups w.val k P := by
  exact subgroups (p.home r) (subset_univ _) p.free

theorem Ready.three (p : Ready B k U J D P w) : (w.val.biUnion P).card = 3*k := by
  rw [p.groups.total,size w.property]

theorem Ready.rule (p : Ready B k U J D P w) (j : e ∈ J) (h : o ∈ view B w D x u e)
    (i : a ∉ U) (l : o ∈ P a) :
    a ∈ w.val ∧ (x = r → u = false → a = key w) := by
  obtain ⟨f,b,d⟩ := p.route.next j
  obtain ⟨T,g,aT,wT⟩ := outside_triple (p.home x) b (mem_univ a) i
  have t : Disjoint e T := by
    refine disjoint_left.mpr fun y m l => ?_
    exact (aT y l).elim (fun h => i (h ▸ down (p.route.sub j) m)) (disjoint_left.mp d m)
  have z := (mem_sdiff.mp h).1
  have v := wT l
  constructor
  · by_contra n
    have s : Disjoint w.val T := by
      refine disjoint_left.mpr fun y m l => ?_
      exact (aT y l).elim (fun h => n (h ▸ m))
        (fun h => disjoint_left.mp p.free m (down (p.route.sub b) h))
    exact disjoint_left.mp (p.attach j g t (x:=x) (u:=u) (.inl s)) z v
  intro m k'
  by_contra n
  have s : key w ∉ T := fun q => (aT _ q).elim (Ne.symm n)
    (fun y => disjoint_left.mp p.free (key_in w) (down (p.route.sub b) y))
  exact disjoint_left.mp (p.attach j g t (.inr ⟨m,k',s⟩)) z v

theorem Ready.allowed (p : Ready B k U J D P w) (x : V) (u : Bool) (j : e ∈ J) :
    view B w D x u e ⊆ w.val.biUnion P := by
  intro o i
  obtain ⟨a,m,l⟩ := outside_name (p.home x) (mem_sdiff.mp i).2
  exact mem_biUnion.mpr ⟨a,(p.rule j i m l).1,l⟩

theorem Ready.root (p : Ready B k U J D P w) (j : e ∈ J) :
    view B w D r false e = P (key w) := by
  apply eq_of_subset_of_card_le _ (by rw [p.groups.size _ (key_in _)]; exact p.enough _ _ j)
  intro o i
  obtain ⟨a,m,l⟩ := outside_name (p.home r) (mem_sdiff.mp i).2
  rw [← (p.rule j i m l).2 rfl rfl]
  exact l

end FracDenom.Tripling
