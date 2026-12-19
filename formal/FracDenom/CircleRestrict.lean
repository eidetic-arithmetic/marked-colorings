/-
Restriction preserves the signal as an actual set of symbols, with
all signals living on one subpalette of size 3t.
-/
import FracDenom.CircleGraph

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V Ω : Type} {p k s t n : ℕ} [NeZero p] {F : SimpleGraph V} [Fintype Ω] [DecidableEq Ω]
    (h : Ratio p k) (f : Fold (graph p k F) Ω (k*t)) (hn : Fintype.card Ω = p*t)

def read (f : Fold (graph p k F) Ω s) (v : V) :=
  signal (cut f v 0) (cut f v 1)

omit [Fintype Ω] in
lemma read_separate {v w : V} (e : F.Adj v w) : Disjoint (read f v) (read f w) :=
  (f.separate (Link.conflict e).adj).mono inter_subset_left inter_subset_right

include h

omit [Fintype Ω] [DecidableEq Ω] in
theorem graph_lower (hv : Nonempty V) (hf : HasFold (graph p k F) s n) : p*s ≤ k*n := by
  classical
  obtain ⟨Ω,i,rfl,⟨g⟩⟩ := hf
  exact lower h (cut g hv.some 0)

include hn

omit [DecidableEq Ω] in
theorem agree (v : V) : Agree (cut f v 0) (cut f v 1) := by
  classical
  obtain ⟨c,hc⟩ := decode h (cut f v 1) hn
  exact fun i hi => hc.copy h i ((cut f v 0).size i)
    (fun _ a => f.separate (Link.same v i hi a).adj)

omit [DecidableEq Ω] in
theorem common {v w : V} (e : F.Reachable v w) : Agree (cut f v 0) (cut f w 0) := by
  classical
  obtain ⟨path⟩ := e
  induction path with
  | nil => exact fun _ _ => rfl
  | @cons v w u a _ ih =>
    obtain ⟨c,hc⟩ := decode h (cut f w 0) hn
    intro i hi
    exact (hc.copy h i ((cut f v 0).size i)
      (fun _ b => f.separate (Link.outside a i hi b).adj)).trans (ih i hi)

theorem check_size (v : V) : (read f v).card = t := by
  obtain ⟨c,hc⟩ := decode h (cut f v 2) hn
  apply signal_size h hc
  · exact hc.copy h _ ((cut f v 0).size _) (fun _ a => f.separate (Link.checkX v a).adj)
  · exact hc.copy h _ ((cut f v 1).size _) (fun _ a => f.separate (Link.checkY v a).adj)

theorem palette (hc : F.Connected) :
    ∃ P : Finset Ω, P.card = 3*t ∧ ∀ v, read f v ⊆ P := by
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨c,hd⟩ := decode h (cut f v 0) hn
  refine ⟨pool c,pool_size h hd,fun w => ?_⟩
  obtain ⟨a,ha⟩ := decode h (cut f w 0) hn
  obtain ⟨b,hb⟩ := decode h (cut f w 1) hn
  rw [pool_same h hd ha (common h f hn (hc v w))]
  exact signal_inside h hn ha hb (agree h f hn w) (f.separate (Link.extra w).adj)

theorem restrict (hc : F.Connected) :
    ∃ (P : Finset Ω) (g : Fold F P t), P.card = 3*t ∧
      ∀ v, (g.colors v).map (Function.Embedding.subtype _) = read f v := by
  obtain ⟨P,hP,hc⟩ := palette h f hn hc
  let g : Fold F P t := {
    colors := fun v => (read f v).subtype (· ∈ P)
    size := fun v => by
      rw [card_subtype,filter_true_of_mem (fun _ ho => hc v ho),check_size h f hn]
    separate := fun v w e => by
      apply Finset.disjoint_left.mpr
      intro o ho ho'
      exact Finset.disjoint_left.mp (read_separate f e)
        (show o.1 ∈ read f v by simpa using ho) (show o.1 ∈ read f w by simpa using ho') }
  refine ⟨P,g,hP,fun v => ?_⟩
  ext o
  simp [g]
  exact fun a => hc v a

omit hn [Fintype Ω] [DecidableEq Ω] in
theorem tight_restrict (hc : F.Connected) (hf : HasFold (graph p k F) (k*t) (p*t)) :
    HasFold F t (3*t) := by
  classical
  obtain ⟨Ω,i,hn,⟨g⟩⟩ := hf
  obtain ⟨P,r,hP,-⟩ := restrict h g hn hc
  exact ⟨P,inferInstance,(Fintype.card_coe _).trans hP,⟨r⟩⟩

end FracDenom.Rings
