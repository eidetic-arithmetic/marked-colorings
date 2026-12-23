/-
The array on k marked positions and one distinguished position has fold k.
-/
import FracDenom.ControllerSupply
import FracDenom.ControllerNecessary

open Finset
namespace FracDenom.Controller

open Witness Merger
open scoped Classical
variable {X I : Type} [Fintype I]
variable {M : Marks X I} {U : Finset X}
variable {x y : X} {v w : X → I} {i j k : I} {f : Frame X I}


structure Design (U : Finset X) (x : X) (M : Marks X I) where
  rate : 3 ≤ Fintype.card I
  target : x ∈ U
  region : M.src ⊆ U.erase x
  width : 2 ≤ M.src.card
  a : I
  b : I
  diff : a ≠ b
  aux : Extra M

abbrev Pool (M : Marks X I) := Ordinary M ⊕ Fin (M.src.card-2)

theorem pool (hc : 3 ≤ Fintype.card I) (h : 2 ≤ M.src.card) :
    Fintype.card (Pool M ⊕ I) + 2 = Fintype.card I * M.src.card + Fintype.card I := by
  rw [Fintype.card_sum,Fintype.card_sum,budget,Fintype.card_fin,Nat.mul_sub,
    mul_one,mul_comm M.src.card]
  have := Nat.mul_le_mul_right M.src.card (show 1 ≤ Fintype.card I by omega)
  rw [one_mul] at this
  omega

theorem separate {V W : Type} {A B : Finset V} {C D : Finset W}
    (h : Disjoint A B) (e : Disjoint C D) :
    Disjoint (A.disjSum C) (B.disjSum D) := by
  apply disjoint_left.mpr
  rintro (i|i) a b
  · exact disjoint_left.mp h (inl_mem_disjSum.mp a) (inl_mem_disjSum.mp b)
  exact disjoint_left.mp e (inr_mem_disjSum.mp a) (inr_mem_disjSum.mp b)

theorem several (h : ∀ z ∈ M.src, v z ≠ w z) :
    Disjoint (ordinary M v) (ordinary M w) ∧ Disjoint (present M v) (present M w) := by
  constructor
  · apply disjoint_left.mpr
    exact fun z hv hw => h _ z.1.property
      ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  apply disjoint_left.mpr
  exact fun z hv hw => h _ z.property ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)

variable (r : Design U x M)

noncomputable def Design.base (v : X → I) :=
  (ordinary M v).disjSum (r.aux.names (present M v))

noncomputable def Design.lists (v : X → I) :=
  (r.base v).disjSum (supply M r.a r.b (v x) (present M v))

theorem Design.base_disjoint (h : ∀ z ∈ M.src, v z ≠ w z) :
    Disjoint (r.base v) (r.base w) :=
  separate (several h).1 (r.aux.safe _ _ (several h).2)

theorem Design.system : System U M.src.card r.lists := by
  refine ⟨r.rate,pool r.rate r.width,?_,?_,?_⟩
  · intro v
    rw [Design.lists,card_disjSum,Design.base,card_disjSum,r.aux.count,
      add_assoc,supply_size r.width r.diff,original]
  · intro v w h
    have hd (z) (hz : z ∈ M.src) := h z (mem_erase.mp (r.region hz)).2
    exact separate (r.base_disjoint hd) (supply_safe _ _ (h _ r.target) (several hd).2)
  intro v w h
  have hv (z : M.src) := h z (mem_erase.mp (r.region z.property)).2
  have ho : ordinary M v = ordinary M w :=
    filter_congr fun z _ => by rw [hv z.1]
  have hp : present M v = present M w := filter_congr fun z _ => by rw [hv z]
  rw [Design.lists,Design.lists,Design.base,Design.base,ho,hp,h _ r.target]

end FracDenom.Controller
