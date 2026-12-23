/-
At the distinguished site one can discard a short letter or promote a short letter to a full one.
-/
import FracDenom.OrbitConverse

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}


noncomputable def loseFrame (p : Band) (a : ℕ) : Site p → ListAt p a := panel 1 0
noncomputable def lose (p : Band) (a : ℕ) := (loseFrame p a 0).val.erase 0

theorem lose_short (a : ℕ) (i : Site p) :
    0 ∈ (loseFrame p a i).val ↔ i ∈ arc (p.h-1) 0 := by
  simpa [loseFrame,stage,tile,point,span] using
    reads p.rank (1 : Equiv.Perm (Name p a)) 0 i 0

theorem lose_size (p : Band) (a : ℕ) : (lose p a).card + 1 = fold p a := by
  have he : 0 ∈ (loseFrame p a 0).val := (lose_short a _).mpr
    (self_mem (by have := p.rank; omega) _)
  rw [lose,card_erase_add_one he,(loseFrame p a 0).property]

theorem lose_free (p : Band) (a : ℕ) :
    ∃ X : ListAt p a, 0 ∈ X.val ∧ Disjoint (lose p a) X.val := by
  have ho := lose_size p a
  have ht : fold p a ≤ (lose p a)ᶜ.card := by
    rw [card_compl,show Fintype.card (Name p a) = size p a from ZMod.card _]
    have := width p a
    omega
  have hu : {0} ⊆ (lose p a)ᶜ := by simp [lose]
  obtain ⟨Y,hy,hv,he⟩ := exists_subsuperset_card_eq hu (by rw [card_singleton]; omega) ht
  exact ⟨⟨Y,he⟩,singleton_subset_iff.mp hy,
    Finset.disjoint_left.mpr fun _ ht hs => (mem_compl.mp (hv hs)) ht⟩

theorem lose_disjoint (a : ℕ) (e : Neighbors (0:Site p) i) :
    Disjoint (lose p a) (loseFrame p a i).val :=
  (proper_panel p.rank 1 0 e).mono_left (erase_subset ..)

noncomputable def gainFrame (p : Band) (a : ℕ) : Site p → ListAt p a := panel 1 (p.q-p.n)
noncomputable def gain (p : Band) (a : ℕ) := insert (↑(p.q-p.n)) (gainFrame p a 0).val

theorem gain_short (a : ℕ) (i : Site p) :
    ↑(p.q-p.n) ∈ (gainFrame p a i).val ↔ i ∈ (arc p.h 0).erase 0 := by
  have he : point (↑(p.q-p.n) : Site p) 0 = 1 := by
    simp [point,Nat.cast_sub p.smaller.le,p.mod_q]
  rw [erase_front p.left.den,zero_add]
  simpa [gainFrame,stage,tile,span,he] using
    reads p.rank (1 : Equiv.Perm (Name p a)) (p.q-p.n) i (↑(p.q-p.n))

theorem gain_size (p : Band) (a : ℕ) : (gain p a).card = fold p a+1 := by
  rw [gain,card_insert_of_notMem (by rw [gain_short]; simp),(gainFrame p a 0).property]

theorem gain_disjoint (a : ℕ) (e : Neighbors (0:Site p) i) :
    Disjoint (gain p a) (gainFrame p a i).val := by
  refine disjoint_insert_left.mpr ⟨?_,proper_panel p.rank 1 _ e⟩
  rw [gain_short]
  exact fun h => misses e (self_mem p.left.den _) (mem_erase.mp h).2

end FracDenom.Orbit
