/-
Every six-letter coloring has a persistent route of pairs with small intersection.
-/
import FracDenom.SixRoutesCore

open Finset
namespace FracDenom.SixRoutes

open Triples FourPairs
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end between)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {w c r : V} {J R : Finset (Finset V)} {l m : Finset V}
variable {Ω : Type} {D R' N : Finset Ω} {F F' : Finset V → Finset Ω} {k : ℕ} {o : Ω}


noncomputable def good (U : Finset V) (D : Finset Ω) (k : ℕ) (F : Finset V → Finset Ω) :=
  (pairs U).filter (fun e => (core U D F e).card + 2 ≤ 2*k)

theorem pair_ne (h : {x,y} ∈ pairs U) : x ≠ y := by
  have q := size h
  rintro rfl
  simp at q

theorem Lists.law (p : Lists U k F) (D : Finset Ω) (s : U.card = 6) :
    Law U (good U D k F) := by
  refine ⟨s,filter_subset ..,?_⟩
  intro a b c x i j l d h m
  by_contra n
  have v (e) (k' : e ∈ pairs U) (n' : e ∉ good U D k F) :
      2*k ≤ (core U D F e).card+1 := by
    by_contra! r
    exact n' (mem_filter.mpr ⟨k',by omega⟩)
  have na : a ≠ c := fun w => disjoint_left.mp d (mem_insert_self ..) (by simp [w])
  have nb : b ≠ x := fun w =>
    disjoint_left.mp d (mem_insert_of_mem (mem_singleton_self _)) (by simp [w])
  have g := three (down i (by simp)) (down j (by simp)) (down l (by simp))
    (pair_ne i) na (pair_ne j)
  have t := three (down j (by simp)) (down l (by simp)) (down l (by simp))
    (pair_ne j) nb (pair_ne l)
  have u := middle (p.joint D g (show ({a,b} : Finset V) ⊆ {a,b,c} by simp [insert_subset_iff])
      (show ({b,c} : Finset V) ⊆ {a,b,c} from subset_insert ..))
    (p.joint D t (by simp [insert_subset_iff]) (subset_insert ..))
    (v _ i h) (v _ l n) (p.apart D s i l d)
  exact m (mem_filter.mpr ⟨j,u⟩)

theorem Lists.route (p : Lists U k F) (D : Finset Ω) (s : U.card = 6) :
    ∃ J, Route U J ∧ ∀ e ∈ J, (core U D F e).card + 2 ≤ 2*k := by
  obtain ⟨J,u,v⟩ := (p.law D s).route
  exact ⟨J,v,fun _ i => (mem_filter.mp (u i)).2⟩

def Live (J : Finset (Finset V)) (T : Finset V) := ∃ e ∈ J, e ⊆ T

theorem Route.opposite (p : Route U J) (t : T ∈ tri U) (h : Live J T) :
    Live J (U \ T) := by
  obtain ⟨e,k,g⟩ := h
  have r := complement p.six t
  have d : U \ T ⊆ U \ e := sdiff_subset_sdiff Subset.rfl g
  exact p.active k (mem_powersetCard.mpr ⟨d,size r⟩)

theorem Route.behind (p : Route U J) (h : e ∈ J) (t : T ∈ tri U)
    (d : Disjoint e T) : Live J T := by
  exact p.active h (mem_powersetCard.mpr ⟨fun _ i =>
    mem_sdiff.mpr ⟨down t i,disjoint_right.mp d i⟩,size t⟩)

end FracDenom.SixRoutes
