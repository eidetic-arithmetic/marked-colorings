/-
The largest palette with exactly d spare symbols. The error
from the cut bound cannot increase along any shift admitting
enough balanced optimal cuts.
-/
import FracDenom.StretchExact

open SimpleGraph Finset
namespace FracDenom.Stretch
open Tables

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {t u d l P j r : ℕ} {a : ℝ} {z : Record Empty}

abbrev Bare (G : SimpleGraph V) [Fintype G.edgeSet] (t d : ℕ) :=
  RecordAt G (Empty.elim : Empty → V) t d

def Step (G : SimpleGraph V) (a : ℝ) (P : ℕ) :=
  ∃ z : Record Empty, Frame G Empty.elim P 0 z ∧ (Across.size z:ℝ) = a*P

omit [Fintype G.edgeSet] in
theorem Step.scale (h : Step G a P) (n : ℕ) : Step G a (n*P) := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨n • z,by simpa using hz.copies n,?_⟩
  change ((total Empty (n • z) : ℕ):ℝ) = _
  rw [map_nsmul,smul_eq_mul]
  change ((n*Across.size z:ℕ):ℝ) = _
  rw [Nat.cast_mul,Nat.cast_mul,he]; ring

noncomputable def maximum (G : SimpleGraph V) [Fintype G.edgeSet] (t d : ℕ) :=
  sSup {n : ℕ | ∃ z : Record Empty, Bare G t d z ∧ Across.size z = n}

theorem attain (hl : Two.Loop G l) (ht : Odd t) (d : ℕ) :
    (∃ z, Bare G t d z ∧ Across.size z = maximum G t d) ∧
      ∀ z, Bare G t d z → Across.size z ≤ maximum G t d := by
  let S := {n : ℕ | ∃ z, Bare G t d z ∧ Across.size z = n}
  have hb : BddAbove S := by
    refine ⟨(2*l+1)*(t*d),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,_,hw,he⟩ := (hz.read ht).count
    exact he.trans_le (hw.limit hl)
  have hn : S.Nonempty := by
    let w : Cuts V := fun S => if S = ∅ then d else 0
    let z : Record Empty := (0,Tables.observe (Empty.elim : Empty → V) w)
    have hw : Flat 0 d w := by
      constructor
      · simp [w,count]
      intro v
      simp [load,w]
    refine ⟨_,z,Frame.fill ht ⟨w,hw,?_,rfl⟩,rfl⟩
    intro i j hij
    apply le_trans _ (Nat.le_mul_of_pos_left d ht.pos)
    simp [cost,w,wrong]
  exact ⟨Nat.sSup_mem hn hb,fun z hz => le_csSup hb ⟨z,hz,rfl⟩⟩

noncomputable def defect (G : SimpleGraph V) [Fintype G.edgeSet] (a : ℝ) (t d : ℕ) :=
  a*t*d - maximum G t d

theorem forward (hl : Two.Loop G l) (ht : Odd t) (hj : Even j)
    (hs : Step G a (j*d)) :
    defect G a (t+j) d ≤ defect G a t d := by
  obtain ⟨y,hy,he⟩ := (attain hl ht d).1
  obtain ⟨q,hq,hc⟩ := hs
  have hh := (attain hl (ht.add_even hj) d).2 _ (assemble ht (ht.add_even hj) hy hq (add_mul ..).symm)
  change total Empty (y+q) ≤ _ at hh
  rw [map_add] at hh
  have hl' : (Across.size y:ℝ)+Across.size q ≤ maximum G (t+j) d := by exact_mod_cast hh
  rw [hc,he,Nat.cast_mul] at hl'
  unfold defect
  rw [Nat.cast_add]
  linarith
end FracDenom.Stretch
