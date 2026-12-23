/-
The maximum cost over all choices of count data, or over all prescribed
membership words. Both have the same slope and the same uniform bound.
-/
import FracDenom.WordUpper

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
inductive Reading where
  | counts
  | word

namespace Reading
noncomputable section
open Corner
variable {V I : Type} {G : SimpleGraph V} {a : V} {b : I → V} {s n : ℕ}
    {w : Fin s → I → Bool} (r : Reading)

def Fits (G : SimpleGraph V) (a : V) (b : I → V) (w : Fin s → I → Bool) (n : ℕ) : Prop :=
  match r with
  | .word => WordOccurs G a b w n
  | .counts => Occurs G a b s n (Direct.freq w)

def cost (G : SimpleGraph V) (a : V) (b : I → V) (w : Fin s → I → Bool) :=
  sInf {n | r.Fits G a b w n}

theorem of_word (h : WordOccurs G a b w n) : r.Fits G a b w n := by
  cases r
  · exact h.occurs
  · exact h

lemma constant (u : I → Bool) :
    r.Fits G a b (s := s) (fun _ => u) n ↔ Occurs G a b s n (Corner.counts u s) := by
  cases r
  · change Occurs G a b s n (Direct.freq (fun _ : Fin s => u)) ↔ _
    have he : Direct.freq (s := s) (fun _ => u) = Corner.counts u s := by
      funext i; cases hi : u i <;> simp [Corner.counts,Direct.freq,hi]
    rw [he]
  · exact WordOccurs.constant

lemma cost_le (ho : r.Fits G a b w n) : r.cost G a b w ≤ n :=
  Nat.sInf_le (s := {m | r.Fits G a b w m}) ho

variable [Fintype V] [DecidableEq V]

lemma realizes (h : FreeMarks G a b) (w : Fin s → I → Bool) :
    r.Fits G a b w (r.cost G a b w) := by
  obtain ⟨n,ho,-⟩ := word_upper h w
  exact Nat.sInf_mem (s := {m | r.Fits G a b w m}) ⟨n,r.of_word ho⟩

lemma cost_bound (h : FreeMarks G a b) (w : Fin s → I → Bool) :
    (r.cost G a b w : ℝ) ≤ ∑ i, rate G a b (w i) + ((Fintype.card V - 1 : ℕ) : ℝ) := by
  obtain ⟨n,ho,hn⟩ := word_upper h w
  exact (show (r.cost G a b w : ℝ) ≤ n by exact_mod_cast r.cost_le (r.of_word ho)).trans hn

variable [Fintype I] [DecidableEq I]

def worst (G : SimpleGraph V) (a : V) (b : I → V) (s : ℕ) : ℕ :=
  univ.sup' univ_nonempty (fun w : Fin s → I → Bool => r.cost G a b w)

lemma cost_le_worst (G : SimpleGraph V) (a : V) (b : I → V) (w : Fin s → I → Bool) :
    r.cost G a b w ≤ r.worst G a b s := le_sup' _ (mem_univ w)

lemma achieves (G : SimpleGraph V) (a : V) (b : I → V) (s : ℕ) :
    ∃ w : Fin s → I → Bool, r.worst G a b s = r.cost G a b w := by
  obtain ⟨w,-,hw⟩ := exists_mem_eq_sup' univ_nonempty
    (fun w : Fin s → I → Bool => r.cost G a b w)
  exact ⟨w,hw⟩

theorem lower (h : FreeMarks G a b) (s : ℕ) :
    (s : ℝ) * peak G a b ≤ r.worst G a b s := by
  by_cases hs : s = 0
  · subst s; simp
  obtain ⟨u,hu⟩ := exists_peak G a b
  have hp := price h (Nat.pos_of_ne_zero hs)
    ((r.constant u).mp (r.realizes h (fun _ : Fin s => u)))
  rw [hu,mul_comm] at hp
  exact hp.trans (by exact_mod_cast r.cost_le_worst G a b (fun _ : Fin s => u))

theorem bound (h : FreeMarks G a b) (s : ℕ) :
    (s : ℝ) * peak G a b ≤ r.worst G a b s ∧
    (r.worst G a b s : ℝ) ≤ s * peak G a b + ((Fintype.card V - 1 : ℕ) : ℝ) := by
  refine ⟨r.lower h s,?_⟩
  obtain ⟨w,hw⟩ := r.achieves G a b s
  rw [hw]
  obtain ⟨n,ho,hn⟩ := Corner.upper h w
  exact (show (r.cost G a b w : ℝ) ≤ n by exact_mod_cast r.cost_le (r.of_word ho)).trans hn

theorem count_max (h : FreeMarks G a b) (s : ℕ) :
    (∀ z : I → ℕ, (∀ i, z i ≤ s) → ∃ n ≤ counts.worst G a b s, LeastPalette G a b s z n) ∧
    ∃ z : I → ℕ, (∀ i, z i ≤ s) ∧ LeastPalette G a b s z (counts.worst G a b s) := by
  have hp (w : Fin s → I → Bool) :
      LeastPalette G a b s (Direct.freq w) (counts.cost G a b w) :=
    ⟨counts.realizes h w,fun _ ho => counts.cost_le (w := w) ho⟩
  constructor
  · intro z hz
    obtain ⟨w,rfl⟩ := word_of_counts z hz
    exact ⟨_,counts.cost_le_worst G a b w,hp w⟩
  · obtain ⟨w,hw⟩ := counts.achieves G a b s
    exact ⟨_,Direct.freq_le w,hw.symm ▸ hp w⟩

end
end Reading
end FracDenom
