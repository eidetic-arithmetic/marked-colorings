/-
A partial assignment outside the six letters. Only separation from the selected rows is needed.
-/
import FracDenom.PaletteCoreOutside

open Finset
namespace FracDenom.PaletteCore

open Triples TripleLoad FourPairs SixRoutes
open EdgeGrid (pairs between in_pair second)
open Doubling (Groups)
open scoped Classical
variable {V Ω : Type} {U W T S H Z e f g l : Finset V}
variable {J Q : Finset (Finset V)} {a b x y z w : V} {k : ℕ}
variable {F F' : Finset V → Finset Ω} {P B : V → Finset Ω} {D R N M : Finset Ω} {o : Ω}
variable {L : Ω → Finset (Finset V)} {d : V → ℕ}
variable [Fintype Ω]


structure Reserve (W : Finset V) (k : ℕ) (F : Finset V → Finset Ω)
    (U : Finset V) (J : Finset (Finset V)) (D : Finset Ω)
    (S : Finset V) (P : V → Finset Ω) [Fintype Ω] : Prop
    extends Sheet W k F U J D where
  sub : S ⊆ W \ U
  groups : Groups S k P
  clean : Disjoint D (S.biUnion P)
  avoid : ∀ ⦃x⦄, x ∈ W \ U → ∀ ⦃e⦄, e ∈ J →
    ∀ ⦃y⦄, y ∈ S → x ≠ y → Disjoint (F (insert x e)) (P y)

theorem Partial.initial (p : Partial W k F U J D H P) :
    Reserve W k F U J D (W \ H) P := by
  have g : W \ H ⊆ W \ U := sdiff_subset_sdiff Subset.rfl p.sub
  refine ⟨p.toSheet,g,p.groups,disjoint_left.mpr ?_,?_⟩
  · intro o i j
    obtain ⟨T,t,_,l⟩ := p.cover i
    obtain ⟨z,u,v⟩ := mem_biUnion.mp j
    exact disjoint_left.mp (p.avoid u (p.on t)
      (fun h => (mem_sdiff.mp (g u)).2 (down t h))) l v
  intro x a e i y b n
  exact p.avoid b (p.extend i a) fun h =>
    (mem_insert.mp h).elim n.symm (fun v => (mem_sdiff.mp (g b)).2 (down (p.route.sub i) v))

theorem Partial.missing (p : Partial W k F U J D H P) :
    ((W \ U) \ (W \ H)).card ≤ 2 ∧ (H = U ∨ Linked J) := by
  have h : (W \ U) \ (W \ H) ⊆ H \ U := by
    intro x i
    obtain ⟨l,n⟩ := mem_sdiff.mp i
    obtain ⟨m,w⟩ := mem_sdiff.mp l
    exact mem_sdiff.mpr ⟨by_contra fun k => n (mem_sdiff.mpr ⟨m,k⟩),w⟩
  have := card_le_card h
  have := card_sdiff_add_card_eq_card p.sub
  have := p.route.six
  have := p.cap
  exact ⟨by omega,p.extra⟩

noncomputable def remainder (D : Finset Ω) (S : Finset V) (P : V → Finset Ω) :=
  univ \ (D ∪ S.biUnion P)

theorem Reserve.room (p : Reserve W k F U J D S P) :
    (remainder D S P).card = ((W \ U) \ S).card*k := by
  have h := card_sdiff_add_card_eq_card (subset_univ (D ∪ S.biUnion P))
  rw [card_univ,card_union_of_disjoint p.clean,p.groups.total] at h
  have b := p.budget
  rw [← card_sdiff_add_card_eq_card p.inside,p.route.six,
    ← card_sdiff_add_card_eq_card p.sub,add_mul,add_mul] at b
  have := p.pool
  unfold remainder
  omega

theorem Reserve.leftover (p : Reserve W k F U J D S P) (i : x ∈ (W \ U) \ S)
    (j : e ∈ J) : F (insert x e) \ D ⊆ remainder D S P := by
  intro o l
  obtain ⟨a,b⟩ := mem_sdiff.mp l
  obtain ⟨u,v⟩ := mem_sdiff.mp i
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,fun r => ?_⟩
  obtain ⟨y,m,n⟩ := mem_biUnion.mp ((mem_union.mp r).resolve_left b)
  exact disjoint_left.mp (p.avoid u j m (fun w => v (w.symm ▸ m))) a n

end FracDenom.PaletteCore
