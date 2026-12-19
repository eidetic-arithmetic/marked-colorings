/-
The actual extension spectrum at a specified excess. A frame
chooses just the old vertices and counts the failures per edge.
-/
import FracDenom.StretchCuts
import FracDenom.StretchBlocks

open SimpleGraph Finset
namespace FracDenom.Stretch
open Excess Tables
open Ladder (Trip)

variable {V M Ω : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    {G : SimpleGraph V} {a : M → V} {k d t D : ℕ} {z : Record M}

variable [Fintype Ω] [Fintype G.edgeSet]

def RecordAt (G : SimpleGraph V) [Fintype G.edgeSet] (a : M → V) (t d : ℕ) (z : Record M) :=
  z ∈ Across.laws (graph G t) (Sum.inl ∘ a) ∧ Across.size z = 2*z.1+d

omit [DecidableEq M] in
theorem pointed (ht : Odd t) (hd : Fintype.card Ω = 2*k+d)
    [DecidableEq Ω] (F : Fold (graph G t) Ω k) :
    ∃ w : Cuts V, Flat k d w ∧ Covers G (t*d) w ∧
      Tables.observe a w = Tables.observe (Sum.inl ∘ a) F.mult := by
  let U : Lists V Ω k := F.pull Sum.inl (fun _ _ h => False.elim h)
  refine ⟨U.mult,⟨(count_mult _).trans hd,load_mult _⟩,?_,Tables.same (fun _ => rfl)⟩
  intro x y h
  let f (i) : State Ω k := ⟨F.colors i,F.size i⟩
  have hp := restrict (R := apart) sym (Odd.pos ht) (f := f) (fun _ _ e => F.separate e) h
  have he := (ordinary hd _ _).mp hp
  rw [cost_mult]
  rwa [show miss 1 (U.colors x) (U.colors y) = miss t (U.colors x) (U.colors y) by
    simpa only [one_mul] using (scaled ht (U.colors x) (U.colors y) 1).symm]

theorem RecordAt.read (ht : Odd t) (hz : RecordAt G a t d z) :
    Frame G a (t*d) d z := by
  obtain ⟨hz,hm⟩ := hz
  obtain ⟨Ω,i,j,F,hf,he⟩ := Across.mem.mp hz
  obtain ⟨w,hw,hc,hu⟩ := pointed (a := a) ht (hf.trans hm) F
  exact ⟨w,hw,hc,hu.trans he⟩

theorem Frame.fill (ht : Odd t) (hz : Frame G a (t*d) d z) :
    RecordAt G a t d z := by
  have hs := hz.size
  obtain ⟨w,hw,hc,hu⟩ := hz
  obtain ⟨U,rfl⟩ := hw.expand
  let f (i) : State (Fin (2*z.1+d)) z.1 := ⟨U.colors i,U.size i⟩
  have he : ∀ ⦃i j⦄, G.Adj i j → Trip apart t (f i) (f j) := by
    intro i j h
    apply (ordinary (Fintype.card_fin _) _ _).mpr
    have hm := hc h
    rw [cost_mult] at hm
    simpa [f,miss,Nat.odd_iff.mp ht] using hm
  obtain ⟨g,hg,hi⟩ := extend sym t f he
  let F : Fold (graph G t) _ z.1 :=
    ⟨fun v => (g v).val,fun v => (g v).property,fun _ _ h => hg h⟩
  refine ⟨Across.mem.mpr ⟨Fin (2*z.1+d),inferInstance,inferInstance,F,(Fintype.card_fin _).trans hs.symm,?_⟩,hs⟩
  rw [← hu]
  apply Tables.same
  intro i
  change (g (.inl (a i))).val = _
  rw [hi]

theorem record_iff (ht : Odd t) :
    RecordAt G a t d z ↔ Frame G a (t*d) d z :=
  ⟨RecordAt.read ht,Frame.fill ht⟩

omit [Fintype G.edgeSet] [DecidableEq M] in
theorem Frame.sum {N : ℕ} {f : Fin N → Record M} (hf : ∀ i, Frame G a D 0 (f i)) :
    Frame G a (N*D) 0 (∑ i, f i) := by
  induction N with
  | zero =>
    simp only [zero_mul,univ_eq_empty,sum_empty]
    exact ⟨0,⟨by simp [count],fun i => by simp [load]⟩,fun _ _ _ => by simp [cost],
      by ext; simp [Tables.observe]⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ,Nat.succ_mul,add_comm (n*D)]
    exact (hf 0).add (ih fun i => hf i.succ)

end FracDenom.Stretch
