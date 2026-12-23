/-
In the last case the two names are excluded by different sets of forced occurrences.
-/
import FracDenom.EdgeGridSeal

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}
variable [Fintype Ω] {F : I → Finset V → Finset Ω}
variable {α β : ℕ} {l : Ω → Option (V ⊕ I)}
variable {E : I → Finset V} {j k : I}

omit [Fintype V] [Fintype Ω] in
theorem Shield.tip (q : Shield F E o j) (hc : 3 ≤ Fintype.card I)
    (n : Separate E a b) (x : a ≠ d) (y : b ≠ d)
    (u : ∀ r, o ∈ F r {a,d}) (v : ∀ r, o ∈ F r {b,d}) : d ∈ E j := by
  obtain ⟨s,g,_⟩ := Witness.third hc j j
  by_contra t
  exact n j ((pair_meet.mp (q g (card_pair x) (u s))).resolve_right t)
    ((pair_meet.mp (q g (card_pair y) (v s))).resolve_right t)

omit [Fintype I] [Fintype Ω] in
theorem Triple.size (q : Triple P R M T a b d r u₁ u₂) : (zeros P).card = 3 := by
  rw [q.zero,card_insert_of_notMem (by simp [q.ab,q.ad]),card_pair q.bd]

theorem Reduced.triple_sealed (p : Reduced t F l α β 2 P R M T)
    (q : Triple P R M T a b d r u₁ u₂) (m : Matching E) (n : Separate E a b) : Sealed F E := by
  refine p.seal m (m.miss q.size.ge) q.size.le
    (fun _ _ w _ _ h => p.triple_cross q w (by tauto)) ?_
  intro o ho j k u v
  rw [q.names,mem_insert,mem_singleton] at ho
  rcases ho with ho|ho
  · subst o
    have g : {a,b} ⊆ zeros P := by rw [q.zero]; simp [insert_subset_iff]
    have c (x) (hx : x ∈ ({a,b} : Finset V)) (y) (hy : y ∈ ordinary P) :
        u₁ ∈ F r {x,y} := by
      have xd : x ≠ d := by
        rintro rfl
        simp [q.ad.symm,q.bd.symm] at hx
      exact p.triple_cross q ⟨g hx,ordinary_mem.mp hy⟩ (.inr (.inr (.inr ⟨rfl,xd,rfl⟩)))
    have z := n.miss (Z:={a,b}) (by simp) (by simp)
    have w := p.many m q.size.le
    have h := Disjoint.mono_left g (ordinary_sep P)
    exact (u.row z w h c).trans (v.row z w h c).symm
  subst o
  exact m.only
    (u.tip p.array.size n q.ad q.bd (p.triple_tip q) (p.triple_tip q.swap))
    (v.tip p.array.size n q.ad q.bd (p.triple_tip q) (p.triple_tip q.swap))

end FracDenom.EdgeGrid
