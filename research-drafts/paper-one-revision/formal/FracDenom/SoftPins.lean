/-
The ceiling in an equality class is a target, not a prescription
for how often the original bit has to occur on the observed trials.
Only private addition occurrences have to use nearby integers.
-/
import FracDenom.Round

namespace FracDenom.Rounding
open SectorProg Direct

variable {U : Type} [Fintype U] [DecidableEq U] (P : Count.Prog U)

def unpinned : Count.Prog U := {P with fulls := [], zeros := []}

variable {P} {u : U → ℝ} {n : U → ℕ} {s d : ℕ}

/-- Prescribe all original counts inside a one-sided band.
The real values need only satisfy the homogeneous equations. -/
theorem window (h : (unpinned P).Sol (s : ℝ) u) (hd : 1 ≤ d)
    (hf : ∀ v ∈ P.fulls, n v = s) (hz : ∀ v ∈ P.zeros, n v = 0)
    (hn : ∀ v, n v ≤ ⌈u v⌉₊ ∧ ⌈u v⌉₊ ≤ n v + d) :
    Occurs (graph (sys P)) alpha (fun v => beta (wv v)) s (3*s+d) n := by
  have hb (w : PW P) : 0 ≤ wireVal P u w ∧ wireVal P u w ≤ s :=
    by rcases w with v | ⟨⟩ | ⟨k,i⟩
       · exact h.2 v
       · exact ⟨le_rfl,Nat.cast_nonneg _⟩
       · exact h.2 (![(P.adds.get k).1,(P.adds.get k).2.1,(P.adds.get k).2.2] i)
  have he (i : PE P) : target P u ((sys P).eqn i).1 = target P u ((sys P).eqn i).2 :=
    by rcases i with i | ⟨k,i⟩
       · exact target_eq h (Sum.inl i)
       · rfl
  have hok (t : Fin s) : (sys P).Ok (sample P u n t) := by
    refine (ok_iff P _).mpr ⟨rfl,fun k => ?_,fun i => ?_,fun i => ?_⟩
    · exact add_trial t.val (a := first P u k) (b := second P u k) rfl
    · simp only [sample,hf _ (List.get_mem _ i),decide_eq_true_eq]
      exact t.isLt
    · simp only [sample,hz _ (List.get_mem _ i),decide_eq_false_iff_not]
      omega
  have original' (v : U) : freq (s := s) (sample P u n) (wv v) = n v := by
    simp only [freq,sample,decide_eq_true_eq]
    exact card_initial ((hn v).1.trans (Nat.ceil_le.mpr (h.2 v).2))
  have band (w : PW P) : freq (s := s) (sample P u n) w ≤ target P u w ∧
      target P u w ≤ freq (s := s) (sample P u n) w + d := by
    rcases w with v | j
    · rw [original']
      exact hn v
    have hnear (v) := Near.floor (h.2 v).1
    have hv : Near (wireVal P u (.inr j)) (freq (s := s) (sample P u n) (.inr j)) := by
      rcases j with ⟨⟩ | ⟨k,i⟩
      · exact counts h hnear wf
      · exact counts h hnear (wa k i)
    obtain ⟨hl,hh⟩ := hv.band (hb _).1
    exact ⟨hl,hh.trans (Nat.add_le_add_left hd _)⟩
  obtain ⟨Ω,i,j,f,hf',e⟩ := repair_core (sys P) (sample P u n) (target P u) d
    hok he (fun w => Nat.ceil_le.mpr (hb w).2) (fun w => (band w).1) (fun w => (band w).2)
  exact ⟨Ω,i,j,f,hf',fun v => (e (wv v)).trans (original' v)⟩

end FracDenom.Rounding
