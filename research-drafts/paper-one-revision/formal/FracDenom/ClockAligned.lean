/-
One short letter per output alphabet. The inputs can align their short letters independently.
-/
import FracDenom.ClockCensus

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h : ℕ} {I : Type} {D : I → ℕ} {k l : I} {i j : Site h}
variable {R S : Series h D} {A : Extra h → Tuples h D → Prop} {C : Site h → Extra h}
variable {x : Option I → ℕ}
variable {Ω : Type} {b : ℕ} [Fintype Ω] [DecidableEq Ω]

def graph (h : ℕ) (D : I → ℕ) : SimpleGraph (Extra h × Tuples h D) where
  Adj X Y := X.1 ≠ Y.1 ∧ Near X.1 Y.1 ∧ Apart X.2 Y.2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.1.symm,fun k => (e.2.2 k).symm⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

theorem Near.ne {m : ℕ} {x y : Site m} (v : Near x y) (hp : 0 < m) : x ≠ y := by
  rintro rfl
  rcases v with he|he <;> exact gap_ne hp (by linear_combination -he)

theorem aligned (hp : 3 ≤ h) {a : ℕ} (x y : Name h a) :
    uses (fun i => (panel (Equiv.swap 0 x) 0 i).val) y = h-1 ↔ y = x := by
  obtain ⟨v,hv⟩ := census hp (fun i => (panel (Equiv.swap 0 x) 0 i).val)
    (fun i => (panel (Equiv.swap 0 x) 0 i).property)
    (proper_panel hp _ _) (ZMod.card _)
  have he : uses (fun i => (panel (Equiv.swap 0 x) 0 i).val) x = h-1 := by
    have hh (i) : x ∈ (panel (Equiv.swap 0 x) 0 i).val ↔ i ∈ Rings.arc (h-1) 0 := by
      have hm := reads hp (Equiv.swap 0 x) 0 i 0
      simpa [stage,tile,point,span] using hm
    simp only [uses,hh,filter_mem_eq_inter,univ_inter]
    exact Rings.arc_card (by unfold period; omega) _
  exact (rare_rule hp hv y).trans (by rw [(rare_rule hp hv x).mp he])

theorem count (hp : 3 ≤ h) (F : Fold (graph h D) Ω (fold h b)) (hn : Fintype.card Ω = size h b)
    (hc : Maps C) (hr : Legal R) :
    ∃ u : Ω, ∀ o, uses (fun i => F.colors (C i,row R i)) o = if o = u then h-1 else h :=
  census hp _ (fun _ => F.size _) (fun i => F.separate
    ⟨(hc i).ne (by omega),hc i,fun k => hr k i⟩) hn

theorem meeting (hp : 3 ≤ h) (F : Fold (graph h D) Ω (fold h b)) (hn : Fintype.card Ω = size h b)
    (o : Ω) : Transversal (h := h) (D := D) (fun y X => o ∈ F.colors (y,X)) := by
  refine ⟨hp,?_,?_⟩
  · intro x y X Y hn hd hx hy
    exact Finset.disjoint_left.mp (F.separate (show (graph h D).Adj (x,X) (y,Y) from
      ⟨hn.ne (by omega),hn,hd⟩)) hx hy
  intro C R hc hr
  obtain ⟨u,hu⟩ := count hp F hn hc hr
  have hv : traceOf (fun y X => o ∈ F.colors (y,X)) C R =
      univ.filter (fun i => o ∈ F.colors (C i,row R i)) := by ext; simp [trace_mem]
  rw [hv]
  change h ≤ uses (fun i => F.colors (C i,row R i)) o + 1
  rw [hu]; split <;> omega

end FracDenom.OddPal
