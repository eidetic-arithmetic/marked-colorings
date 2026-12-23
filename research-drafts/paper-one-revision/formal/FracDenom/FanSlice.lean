/-
Place each generator in exactly one of the three sectors.
In every sector the sum of the local coordinates is the
original scale.
-/
import FracDenom.FanAxes
import FracDenom.FanMid

open Finset
namespace FracDenom.Fan

def Input (M : ℕ) (T : Finset Pair) :=
  ∀ u ∈ T, 0 < u.1 ∧ u.1 ≤ M ∧ u.2 ≤ 3*u.1

variable {N : ℕ} {T : Finset Pair}

theorem slice (f : Pair → Pair) (a b : ℕ) (h : Input N T)
    (e : ∀ u ∈ T, linear a b (f u) = u) :
    ∃ A, small N A ∧ #A ≤ #T ∧ (span A).map (linear a b) = span T := by
  refine ⟨T.image f,?_,card_image_le,?_⟩
  · intro u t
    obtain ⟨p,g,rfl⟩ := mem_image.mp t
    have v : (f p).1+(f p).2 = p.1 := congrArg Prod.fst (e p g)
    rw [v]
    exact ⟨(h _ g).1,(h _ g).2.1⟩
  rw [← span_image,image_image,Function.comp_def,image_congr (g := id) (fun p g => e p g),image_id]

theorem Input.parts (h : Input N T) :
    ∃ A B C, small N A ∧ small N B ∧ small N C ∧ #A+#B+#C ≤ #T ∧
      combine (span A) (span B) (span C) = span T := by
  let X := T.filter (fun p => p.2 < p.1)
  let W := T.filter (fun p => ¬p.2 < p.1)
  let Y := W.filter (fun p => 2*p.1 < p.2)
  let Z := W.filter (fun p => ¬2*p.1 < p.2)
  have x : Input N X := fun _ g => h _ (mem_filter.mp g).1
  have w : Input N W := fun _ g => h _ (mem_filter.mp g).1
  have y : Input N Y := fun _ g => w _ (mem_filter.mp g).1
  have z : Input N Z := fun _ g => w _ (mem_filter.mp g).1
  obtain ⟨C,a,b,c⟩ := slice (fun p => (p.1-p.2,p.2)) 0 1 x (by
    intro p e
    have := (mem_filter.mp e).2
    simp [linear,Prod.ext_iff]
    omega)
  obtain ⟨B,f,g,i⟩ := slice (fun p => (p.2-2*p.1,3*p.1-p.2)) 3 2 y (by
    intro p e
    have := (mem_filter.mp e).2
    have := (y _ e).2.2
    simp [linear,Prod.ext_iff]
    omega)
  obtain ⟨A,r,s,t⟩ := slice (fun p => (p.2-p.1,2*p.1-p.2)) 2 1 z (by
    intro p e
    have := (mem_filter.mp e).2
    have := (mem_filter.mp (mem_filter.mp e).1).2
    simp [linear,Prod.ext_iff]
    omega)
  have u : #X+#W = #T := two_parts _ _
  have v : #Y+#Z = #W := two_parts _ _
  refine ⟨A,B,C,r,f,a,by omega,?_⟩
  have j : X ∪ W = T := filter_union_filter_not_eq _ _
  have k : Y ∪ Z = W := filter_union_filter_not_eq _ _
  rw [combine,mid,high,low,c,i,t,sup_comm (span Z),← span_union,k,
    sup_comm (span W),← span_union,j]

end FracDenom.Fan
