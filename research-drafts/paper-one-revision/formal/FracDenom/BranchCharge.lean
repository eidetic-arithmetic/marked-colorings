/-
Only the boundary vertices require high-girth replacements.
The total number of remaining contacts is linear in the forest.
-/
import FracDenom.BranchBase

open Finset SimpleGraph
namespace FracDenom.Branch.Wood
open Girth Canopy

variable {B : Type} {d : ℕ} (T : Wood B) (G : SimpleGraph B)

theorem outside (h : T.Bounded d) (x : T.X) :
    ((T.graph G).neighborSet (.inr x)).ncard ≤ d+3 := by
  let a : Set T.Site := Sum.inl '' (↑(T.ask x) : Set B)
  let b : Set T.Site := Sum.inr '' {y | T.down x y}
  let c : Set T.Site := Sum.inr '' {y | T.down y x}
  have ha : a.ncard ≤ d := (Set.ncard_image_le (finite_toSet _)).trans
    ((Set.ncard_coe_finset _).le.trans (h x))
  have hb : b.ncard ≤ 2 := (Set.ncard_image_le (Set.toFinite _)).trans (T.cap x)
  have hc : c.ncard ≤ 1 := (Set.ncard_image_le (Set.toFinite _)).trans
    (Set.ncard_le_one_iff_subsingleton.mpr fun _ e _ f => T.parent e f)
  have hf : (a ∪ b ∪ c).Finite := (((finite_toSet _).image _).union
    ((Set.toFinite _).image _)).union ((Set.toFinite _).image _)
  have hs : (T.graph G).neighborSet (.inr x) ⊆ a ∪ b ∪ c := by
    rintro (z|z) hz
    · exact Or.inl (Or.inl ⟨z,hz,rfl⟩)
    · rcases (show T.down x z ∨ T.down z x from hz) with e|e
      · exact Or.inl (Or.inr ⟨z,e,rfl⟩)
      · exact Or.inr ⟨z,e,rfl⟩
  change _ ≤ d+2+1
  exact (Set.ncard_le_ncard hs hf).trans ((Set.ncard_union_le ..).trans
    (Nat.add_le_add ((Set.ncard_union_le ..).trans (Nat.add_le_add ha hb)) hc))

variable [Fintype B]

def core : Finset T.Site := univ.map ⟨Sum.inl,Sum.inl_injective⟩

@[simp] theorem card_core : T.core.card = Fintype.card B := by simp [core]

theorem inside (b : B) : Sum.inl b ∈ T.core := mem_map.mpr ⟨b,mem_univ _,rfl⟩

theorem omit_aux (x : T.X) : Sum.inr x ∉ T.core := by simp [core]

theorem base (h : T.Bounded d) (g : ℕ) : Base (T.graph G) T.core (d+3) g := by
  constructor
  · rintro (z|z) hz
    · exact (hz (T.inside z)).elim
    · exact T.outside G h z
  let r : {v : T.Site | v ∉ T.core} → ℕ := fun v => Sum.elim (fun _ => 0) T.rank v.val
  apply by_rank _ r
  rintro ⟨a|a,ha⟩ ⟨b|b,hb⟩ ⟨c|c,hc⟩ e f hr hs <;>
    try first | exact (ha (T.inside _)).elim | exact (hb (T.inside _)).elim | exact (hc (T.inside _)).elim
  have he := (show T.down a b ∨ T.down b a from e).resolve_left
    (fun h => (T.step h).not_ge hr)
  have hf := (show T.down a c ∨ T.down c a from f).resolve_left
    (fun h => (T.step h).not_ge hs)
  exact Subtype.ext (congrArg Sum.inr (T.parent he hf))

theorem count (h : T.Bounded d) :
    ∑ v ∈ T.core, ((T.graph G).neighborSet v).ncard ≤
      (∑ b, (G.neighborSet b).ncard) + Fintype.card T.X*d := by
  classical
  have point (a : B) :
      ((T.graph G).neighborSet (.inl a)).ncard ≤ (G.neighborSet a).ncard +
        ∑ x, if a ∈ T.ask x then 1 else 0 := by
    rw [← card_nbr,← card_nbr,sum_boole]
    let D := (univ : Finset T.X).filter (fun x => a ∈ T.ask x)
    have e : nbr (T.graph G) (.inl a) = (nbr G a).disjSum D := by
      ext z
      cases z <;> simp [D,graph,Attach]
    simp [e,D]
  have sum : ∑ a, ∑ x, (if a ∈ T.ask x then 1 else 0 : ℕ) ≤ Fintype.card T.X*d := by
    rw [sum_comm]
    simpa using (sum_le_sum (s := univ) (f := fun x => (T.ask x).card)
      (g := fun _ => d) fun x _ => h x)
  rw [core,sum_map]
  exact (sum_le_sum (s := univ) (fun a _ => point a)).trans
    (by rw [sum_add_distrib]; exact Nat.add_le_add_left sum _)

end FracDenom.Branch.Wood
