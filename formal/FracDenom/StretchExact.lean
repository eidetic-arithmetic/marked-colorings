/-
Sharpness of the cut bound is detected by one rational span
test among its optimal packings.
-/
import FracDenom.StretchSigns

open SimpleGraph Finset
namespace FracDenom.Stretch
open Tables

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a c : ℝ}
    {r d t l D : ℕ} {w u v : Cuts V}

theorem reorient (hu : u+v = t • w) (h : Covers G D w) :
    count (u+reverse v) = t * count w ∧ Covers G (t*D) (u+reverse v) := by
  have hn : count (u+reverse v) = count (u+v) := by
    have h' (s : Cuts V) : count (u+s) = count u + count s := by simp [count,sum_add_distrib]
    rw [h',h',rev_count]
  rw [hu] at hn
  refine ⟨hn.trans ?_,fun i j h' => ?_⟩
  · simp [count,Finset.mul_sum]
  have he : cost (u+reverse v) 1 i j = cost (u+v) 1 i j := by
    have hl (s : Cuts V) : cost (u+s) 1 i j = cost u 1 i j + cost s 1 i j :=
      by simp [cost,sum_add_distrib]
    rw [hl,hl,rev_cost]
  rw [he,hu]
  simpa [cost,Finset.mul_sum] using Nat.mul_le_mul_left t (h h')

def Oriented (G : SimpleGraph V) (a : ℝ) :=
  ∃ (w : Cuts V) (D : ℕ), 0 < D ∧ Covers G D w ∧ (count w:ℝ) = a * D ∧ Spans w

variable [Fintype G.edgeSet]

theorem necessary (hl : Two.Loop G l) (ht : Odd t) (he : rho G t = a*t) :
    Oriented G a := by
  obtain ⟨d,z,hd,hz,hf⟩ := (optimum hl ht (Empty.elim : Empty → V)).2
  obtain ⟨w,hw,hu,hv⟩ := (hz.read ht).count
  refine ⟨w,_,Nat.mul_pos ht.pos hd,hu,?_,hw.spans hd⟩
  rw [← hv,hf,he,Nat.cast_mul,mul_assoc]

theorem sufficient (hl : Two.Loop G l) (ha : CutRate G a) (h : Oriented G a) :
    ∃ t, Odd t ∧ rho G t = a*t := by
  obtain ⟨w,D,hD,hw,hc,hs⟩ := h
  obtain ⟨m,t,u,v,hm,ht,he,hf⟩ := hs.orient D
  obtain ⟨hn,hg⟩ := reorient he hw
  let d := 2*m*D
  have hd : 0 < d := by unfold d; positivity
  rw [show 2*m*t*D = t*d by unfold d; ring] at hg
  obtain ⟨i,hi⟩ := hl
  let y := u+reverse v
  let k := load y i
  have hh : Flat k d y :=
    ⟨hf i,fun j => by have h₁ := hf i; have h₂ := hf j; unfold k y; omega⟩
  let a' : Empty → V := Empty.elim
  let z : Record Empty := (k,Tables.observe a' y)
  have hz : Frame G a' (t*d) d z := ⟨y,hh,hg,rfl⟩
  have hm' := (Frame.fill ht hz).limit (l := l)
  have hloop : Two.Loop G l := ⟨i,hi⟩
  specialize hm' hloop ht
  have hsize : Across.size z = count (u+reverse v) := observed_count a' y k
  rw [hsize,hn,Nat.cast_mul,hc] at hm'
  refine ⟨t,ht,le_antisymm (sub_nonneg.mp (ha.lower hloop ht)) ?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
  refine le_trans (le_of_eq ?_) hm'
  unfold d
  push_cast
  ring

theorem Law.orientation (h : Law G r a c) (hl : Two.Loop G l) :
    c = 0 ↔ Oriented G a := by
  rw [h.sharp hl]
  exact ⟨fun ⟨_,ht,he⟩ => necessary hl ht he, sufficient hl h.slope⟩

theorem Law.exact (h : Law G r a c) (hl : Two.Loop G l) (ht : Odd t) (hb : small r 0 < t) :
    rho G t = a*t ↔ Oriented G a := by
  rw [← h.orientation hl]
  have := h.deficit _ ht hb
  constructor <;> intro <;> linarith

end FracDenom.Stretch
