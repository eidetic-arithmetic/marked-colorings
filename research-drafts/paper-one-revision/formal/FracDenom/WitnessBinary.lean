/-
Every pair of rows meets an even number of labels on a three-part division at a distributed minimum.
-/
import FracDenom.WitnessSpread

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


variable {d : Option I}

theorem Triple.twoHits (p : Triple a b d) (h : i ≠ j) (ha : Hit a i j)
    (hb : Hit b i j) (hd : Hit d i j) : a=b := by
  obtain ⟨r,hr,hs⟩ := third p.1 i j
  have hn : d ≠ some r := by
    rcases hd with he|he <;> simp [he,hr.symm,hs.symm]
  rcases ha with e|e <;> rcases hb with g|g
  · exact e.trans g.symm
  · exact (hn (p.missing e g h hr hs)).elim
  · exact (hn (p.missing e g h.symm hs hr)).elim
  exact e.trans g.symm

theorem Low.toggle (p : Low L W m f) (a : Spread (marks W f) f)
    (e : Disjoint S T) (h : i ≠ j) (hs : Hit (tag W f S) i j) :
    Hit (tag W f (S ∪ T)) i j ↔ ¬Hit (tag W f T) i j := by
  have q := p.join e
  refine ⟨fun hd ht => ?_,fun hn => ((q.2 i j h).2.1 hn).mpr hs⟩
  have e₁ := q.twoHits h hs ht hd
  have e₂ := q.rotate.twoHits h ht hd hs
  rcases hs with he|he
  · exact p.no_triple a e he (e₁.symm.trans he) (e₂.symm.trans (e₁.symm.trans he))
  exact p.no_triple a e he (e₁.symm.trans he) (e₂.symm.trans (e₁.symm.trans he))

theorem Low.count (p : Low L W m f) (a : Spread (marks W f) f)
    (h : i ≠ j) (e : ∀ x ∈ S, Hit (tag W f {x}) i j) :
    Hit (tag W f S) i j ↔ S.card % 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [Hit,p.empty]
  | @insert x T hx ih =>
    have hs := e x (mem_insert_self ..)
    have ht := ih fun y hy => e y (mem_insert_of_mem hy)
    have q := p.toggle a (disjoint_singleton_left.mpr hx) h hs
    rw [singleton_union,ht] at q
    rw [q,card_insert_of_notMem hx]
    omega

end FracDenom.Witness
