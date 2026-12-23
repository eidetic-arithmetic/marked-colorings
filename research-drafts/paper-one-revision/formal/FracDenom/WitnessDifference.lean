/-
Compare the marked entries of a point to the pile in the reference row.
-/
import FracDenom.WitnessEven

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


omit [Fintype I] [Fintype X] in
theorem difference (P Q : Finset X) :
    ((P \ Q) ∪ (Q \ P)).card % 2 = 1 ↔ P.card % 2 ≠ Q.card % 2 := by
  have d : Disjoint (P \ Q) (Q \ P) :=
    Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [card_union_of_disjoint d]
  have a := card_sdiff_add_card_inter P Q
  have b := card_sdiff_add_card_inter Q P
  rw [inter_comm Q P] at b
  omega

theorem Low.parity (p : Low L W m f) (a : Spread (marks W f) f)
    (h : i ≠ j) (e : held (marks W f) v ⊆ pile (marks W f) f i ∪ pile (marks W f) f j) :
    if (held (marks W f) v).card % 2 ≠ (pile (marks W f) f j).card % 2
    then L v = m+1 else L v ≤ m := by
  let P := held (marks W f) v
  let Q := pile (marks W f) f j
  let S := P \ Q ∪ Q \ P
  have hs (x : X) (hx : x ∈ S) : Hit (tag W f {x}) i j := by
    rcases mem_union.mp hx with hx|hx
    · exact .inl (mem_pile.mp ((mem_union.mp (e (mem_sdiff.mp hx).1)).resolve_right
        (mem_sdiff.mp hx).2))
    exact .inr (mem_pile.mp (mem_sdiff.mp hx).1)
  have he (x : X) : x ∈ P ↔ if x ∈ S then tag W f {x} = some i else tag W f {x} = some j := by
    split
    next hx =>
      rcases mem_union.mp hx with hx|hx
      · exact iff_of_true (mem_sdiff.mp hx).1
          (mem_pile.mp ((mem_union.mp (e (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2))
      exact iff_of_false (mem_sdiff.mp hx).2 (fun u =>
        h (exclusive (mem_pile.mpr u) (mem_sdiff.mp hx).1))
    next hx =>
      rw [← mem_pile]
      change x ∈ P ↔ x ∈ Q
      simp only [S,mem_union,mem_sdiff] at hx
      grind
  have hv := p.point h S he
  rw [p.count a h hs] at hv
  unfold S at hv
  rw [difference] at hv
  convert hv using 1

end FracDenom.Witness
