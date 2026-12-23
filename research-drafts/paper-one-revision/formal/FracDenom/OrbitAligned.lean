/-
One short letter per output alphabet. The inputs can align their short letters independently.
-/
import FracDenom.OrbitCensus

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

def graph (p : Band) (D : I → ℕ) : SimpleGraph (Extra p × Tuples p D) where
  Adj X Y := X.1 ≠ Y.1 ∧ Near X.1 Y.1 ∧ Apart X.2 Y.2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.1.symm,fun k => (e.2.2 k).symm⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

theorem aligned (hp : 2 ≤ p.h) {a : ℕ} (x y : Name p a) :
    uses (fun i => (panel (Equiv.swap 0 x) 0 i).val) y = p.h-1 ↔ y = x := by
  obtain ⟨v,hv⟩ := census hp (fun i => (panel (Equiv.swap 0 x) 0 i).val)
    (fun i => (panel (Equiv.swap 0 x) 0 i).property)
    (proper_panel hp _ _) (ZMod.card _)
  have he : uses (fun i => (panel (Equiv.swap 0 x) 0 i).val) x = p.h-1 := by
    have hh (i) : x ∈ (panel (Equiv.swap 0 x) 0 i).val ↔ i ∈ Rings.arc (p.h-1) 0 := by
      have hm := reads hp (Equiv.swap 0 x) 0 i 0
      simpa [stage,tile,point,span] using hm
    simp only [uses,hh,filter_mem_eq_inter,univ_inter]
    exact Rings.arc_card (by have := p.left.room; omega) _
  exact (rare_rule hp hv y).trans (by rw [(rare_rule hp hv x).mp he])

theorem count (hp : 2 ≤ p.h) (F : Fold (graph p D) Ω (fold p b)) (hn : Fintype.card Ω = size p b)
    (hc : Maps C) (hr : Legal R) :
    ∃ u : Ω, ∀ o, uses (fun i => F.colors (C i,row R i)) o = if o = u then p.h-1 else p.h :=
  census hp _ (fun _ => F.size _) (fun _ _ h => F.separate
    ⟨(hc h).ne,hc h,fun k => hr k h⟩) hn

theorem meeting (hp : 2 ≤ p.h) (F : Fold (graph p D) Ω (fold p b)) (hn : Fintype.card Ω = size p b)
    (o : Ω) : Transversal (p := p) (D := D) (fun y X => o ∈ F.colors (y,X)) := by
  refine ⟨hp,?_,?_⟩
  · intro x y X Y hn hd hx hy
    exact Finset.disjoint_left.mp (F.separate (show (graph p D).Adj (x,X) (y,Y) from
      ⟨hn.ne,hn,hd⟩)) hx hy
  intro C R hc hr
  obtain ⟨u,hu⟩ := count hp F hn hc hr
  have hv : traceOf (fun y X => o ∈ F.colors (y,X)) C R =
      univ.filter (fun i => o ∈ F.colors (C i,row R i)) := by ext; simp [trace_mem]
  rw [hv]
  change p.h ≤ uses (fun i => F.colors (C i,row R i)) o + 1
  rw [hu]; split <;> omega

end FracDenom.Orbit
