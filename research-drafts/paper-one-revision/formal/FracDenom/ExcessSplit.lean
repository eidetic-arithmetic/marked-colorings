/-
Every assignment above the excess cutoff splits into two
assignments with smaller excesses, with a stronger bound on one.
-/
import FracDenom.ExcessRecord

open Finset SimpleGraph
namespace FracDenom.Excess
open Tables Tables.Across LPBasis

variable {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    {G : SimpleGraph V} [Fintype G.edgeSet] {a : M → V} {x : Record M} {r d : ℕ}

theorem separate (hg : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r)
    (hx : x ∈ laws G a) (hd : Across.size x = 2*x.1+d) (hb : bound r (Fintype.card M) < d) :
    ∃ u v : Record M, ∃ j, u+v = x ∧ u ∈ laws G a ∧ v ∈ laws G a ∧
      Across.size u = 2*u.1+j ∧ Across.size v = 2*v.1+(d-j) ∧
      0 < j ∧ j ≤ rayBound (rows r (Fintype.card M)) ∧ j < d := by
  obtain ⟨p⟩ := hg.nonempty
  let P := insert p (univ.image a)
  have hp : p ∈ P := mem_insert_self ..
  have hsize : P.card ≤ Fintype.card M + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq card_univ) 1)
  obtain ⟨C⟩ := small hg hr (show P.Nonempty from ⟨p,hp⟩)
  let o : C.sites := ⟨p,C.keep hp⟩
  let b (i : M) : C.sites := ⟨a i,C.keep (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))⟩
  exact C.piece o b hsize hx hd hb

/-- A universal inclusion test against any additive target. -/
theorem test_all (hg : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r)
    (D : AddSubmonoid (Record M)) :
    laws G a ≤ D ↔ ∀ x ∈ laws G a,
      Across.size x ≤ 2*x.1+bound r (Fintype.card M) → x ∈ D := by
  refine ⟨fun h _ hx _ => h hx,?_⟩
  intro ht x hx
  generalize he : Across.size x - 2*x.1 = d
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases hb : d ≤ bound r (Fintype.card M)
    · exact ht x hx (by omega)
    obtain ⟨u,v,j,hz,hu,hv,hs,hg',hj,_,hk⟩ :=
      separate hg hr hx (show Across.size x = 2*x.1+d by omega) (by omega)
    rw [← hz]
    exact D.add_mem (ih _ hk hu (by omega)) (ih (d-j) (by omega) hv (by omega))

theorem generate (hg : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r)
    (a : M → V) :
    AddSubmonoid.closure {x ∈ laws G a | Across.size x ≤ 2*x.1+bound r (Fintype.card M)}
      = laws G a := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ h => h.1) ?_
  exact (test_all hg hr _).mpr fun _ hx he => AddSubmonoid.subset_closure ⟨hx,he⟩

end FracDenom.Excess
