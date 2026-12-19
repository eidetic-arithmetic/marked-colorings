/-
A sweep certificate for a lattice drawing. Include a degenerate segment for
each vertex. After sorting on the smaller x coordinate, comparisons can
stop at the first gap. No trust in the sorting procedure is needed.
-/
import FracDenom.PlanarEmbed

namespace FracDenom.PlanarEmbed.Sweep
variable {V : Type} [DecidableEq V] (p : V → ℤ × ℤ)

def lo (e : V × V) := min (p e.1).1 (p e.2).1
def hi (e : V × V) := max (p e.1).1 (p e.2).1

def along (e : V × V) : List (V × V) → Bool
  | [] => true
  | f :: fs => decide (hi p e < lo p f) || (
      ((e.1 == f.1 || e.1 == f.2 || e.2 == f.1 || e.2 == f.2) ||
        decide (max (p e.1).2 (p e.2).2 < min (p f.1).2 (p f.2).2) ||
        decide (max (p f.1).2 (p f.2).2 < min (p e.1).2 (p e.2).2) ||
        segDisjointInt (p e.1) (p e.2) (p f.1) (p f.2)) && along e fs)

def ahead (e : V × V) : List (V × V) → Bool
  | [] => true
  | f :: _ => decide (lo p e ≤ lo p f)

def check : List (V × V) → Bool
  | [] => true
  | e :: es => ahead p e es &&
    along p e es && check es

def seg (e : V × V) :=
  ClosedSeg (intToReal (p e.1)) (intToReal (p e.2))

def Apart (e f : V × V) : Prop :=
  e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
    Disjoint (seg p e) (seg p f)

variable {p}

omit [DecidableEq V] in
lemma Apart.symm {e f : V × V} (h : Apart p e f) : Apart p f e :=
  fun a b c d => (h a.symm c.symm b.symm d.symm).symm

omit [DecidableEq V] in
private lemma apart_x {e f : V × V} (h : hi p e < lo p f) : Apart p e f := by
  simp only [hi, lo, max_lt_iff, lt_min_iff] at h
  intro _ _ _ _
  exact seg_disjoint_of_fst_lt (by simp only [intToReal]; exact_mod_cast h.1.1)
    (by simp only [intToReal]; exact_mod_cast h.2.1)
    (by simp only [intToReal]; exact_mod_cast h.1.2)
    (by simp only [intToReal]; exact_mod_cast h.2.2)

omit [DecidableEq V] in
private lemma apart_y {e f : V × V}
    (h : max (p e.1).2 (p e.2).2 < min (p f.1).2 (p f.2).2) : Apart p e f := by
  simp only [max_lt_iff, lt_min_iff] at h
  intro _ _ _ _
  exact seg_disjoint_of_snd_lt (by simp only [intToReal]; exact_mod_cast h.1.1)
    (by simp only [intToReal]; exact_mod_cast h.2.1)
    (by simp only [intToReal]; exact_mod_cast h.1.2)
    (by simp only [intToReal]; exact_mod_cast h.2.2)

private lemma head_le {e : V × V} {es : List (V × V)} (h : check p (e :: es)) :
    ∀ f ∈ es, lo p e ≤ lo p f := by
  induction es generalizing e with
  | nil => simp
  | cons a as ih =>
    rw [check, ahead, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h.1.1
    · exact h.1.1.trans (ih (e := a) h.2 f hf)

private lemma along_sound {e : V × V} {es : List (V × V)}
    (hs : check p es) (h : along p e es) : ∀ f ∈ es, Apart p e f := by
  induction es with
  | nil => simp
  | cons a as ih =>
    rw [along, Bool.or_eq_true] at h
    intro f hf
    rcases h with h | h
    · have hl := of_decide_eq_true h
      rcases List.mem_cons.mp hf with rfl | hf
      · exact apart_x hl
      · exact apart_x (hl.trans_le (head_le hs f hf))
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h.1 with ((((((h | h) | h) | h) | h) | h) | h)
      · exact fun w => absurd h w
      · exact fun _ w => absurd h w
      · exact fun _ _ w => absurd h w
      · exact fun _ _ _ w => absurd h w
      · exact apart_y h
      · exact (apart_y h).symm
      · exact fun _ _ _ _ => segDisjointInt_sound h
    · rw [check, Bool.and_eq_true] at hs
      exact ih hs.2 h.2 _ hf

lemma check_sound {es : List (V × V)} (h : check p es)
    {e f : V × V} (he : e ∈ es) (hf : f ∈ es) : Apart p e f := by
  induction es with
  | nil => simp at he
  | cons a as ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | hme <;> rcases List.mem_cons.mp hf with rfl | hmf
    · exact fun h => absurd rfl h
    · exact along_sound h.2 h.1.2 _ hmf
    · exact (along_sound h.2 h.1.2 _ hme).symm
    · exact ih h.2 hme hmf

theorem embedding {G : SimpleGraph V} {es : List (V × V)}
    (h : check p es) (hv : ∀ v : V, (v,v) ∈ es)
    (he : ∀ u v : V, G.Adj u v → (u,v) ∈ es ∨ (v,u) ∈ es) :
    IsStraightLineEmbedding G (fun v => intToReal (p v)) := by
  have point (v : V) : intToReal (p v) ∈ seg p (v,v) :=
    ⟨0, le_rfl, zero_le_one, by simp [segPoint]⟩
  have edge {u v : V} (hG : G.Adj u v) {x y : V} (hm : (x,y) ∈ es) :
      Apart p (u,v) (x,y) := by
    rcases he u v hG with h' | h'
    · exact check_sound h h' hm
    · intro a b c d
      unfold seg
      rw [closedSeg_symm]
      exact check_sound h h' hm c d a b
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    by_contra hne
    have hd := check_sound h (hv u) (hv v) hne hne hne hne
    exact Set.disjoint_left.mp hd (point u) (by change intToReal (p u) = intToReal (p v) at huv; rw [huv]; exact point v)
  · intro u v w hG a b hw
    exact Set.disjoint_left.mp (edge hG (hv w) a.symm a.symm b.symm b.symm) hw (point w)
  · intro u v x y hG hG' a b c d
    rcases he x y hG' with h' | h'
    · exact edge hG h' a b c d
    · rw [closedSeg_symm (intToReal (p x))]
      exact edge hG h' b a d c

end FracDenom.PlanarEmbed.Sweep
