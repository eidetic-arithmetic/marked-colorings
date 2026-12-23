/-
The transformed price is affine on all sufficiently large odd
arguments. The reverse inequality works from the start.
-/
import FracDenom.StretchPrice

open SimpleGraph Finset
namespace FracDenom.Stretch
open Tables

variable {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    {G : SimpleGraph V} [Fintype G.edgeSet] {w : Cuts V} {z : Record M} {a : M → V}
    {r P t u l d : ℕ}

def total (M : Type) [Fintype M] [DecidableEq M] : Record M →+ ℕ where
  toFun := Across.size
  map_zero' := by simp [Across.size]
  map_add' _ _ := by simp [Across.size,sum_add_distrib]

theorem concatenate (hu : Odd u) (ht : Odd t) (hle : t ≤ u)
    (hz : Frame G a P 0 z) {x : Record M} (hx : RecordAt G a t d x) :
    RecordAt G a u (P*d) (P • x + ((u-t)*d) • z) := by
  have ht' := (hx.read ht).copies P
  have hu' := hz.copies ((u-t)*d)
  rw [mul_zero] at hu'
  rw [Nat.mul_left_comm] at ht'
  apply assemble ht hu (Frame.fill ht ht') hu'
  rw [mul_assoc (u-t),mul_comm d,← add_mul,Nat.add_sub_of_le hle]

theorem gain (hl : Two.Loop G l) (ht : Odd t) (hu : Odd u) (hle : t ≤ u)
    (hz : Frame G a P 0 z) :
    rho G t * P + (u-t:ℕ)* (Across.size z : ℝ) ≤ rho G u * P := by
  obtain ⟨d,x,hd,hx,he⟩ := (optimum hl ht a).2
  have hh := (concatenate hu ht hle hz hx).limit hl hu
  change ((total M (P • x + ((u-t)*d) • z) : ℕ) : ℝ) ≤ _ at hh
  rw [map_add,map_nsmul,map_nsmul,smul_eq_mul,smul_eq_mul] at hh
  change ((P*Across.size x+(u-t)*d*Across.size z:ℕ):ℝ) ≤ _ at hh
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,he] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
  linarith

theorem upper (hl : Two.Loop G l) (hc : G.Connected)
    (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r)
    (ht : Odd t) (hu : Odd u) (hle : t ≤ u) (hb : small r 0 < t)
    (hw : Leader G (period r 0) w) :
    rho G u * period r 0 ≤ rho G t * period r 0 + (u-t:ℕ)*(count w:ℝ) := by
  obtain ⟨d,x,hd,hx,he⟩ := (optimum hl hu (Empty.elim : Empty → V)).2
  obtain ⟨y,f,hy,hf,hz⟩ := replicate hc hr ht hu hle hd (by simpa using hb) hx
  rw [Fintype.card_empty] at hy hf hz
  have hh := hf.limit hl ht
  have hq : ∑ i, total Empty (f i) ≤ (u-t)*d*count w := by
    simpa using sum_le_sum (s := univ) (f := fun i => total Empty (f i)) (g := fun _ => count w)
      (fun i _ => hw.ceiling (hz i))
  have ha := congrArg (total Empty) hy
  rw [map_nsmul,smul_eq_mul,map_add,map_sum] at ha
  have hu' : period r 0 * Across.size x ≤ Across.size y + (u-t)*d*count w :=
    ha.trans_le (Nat.add_le_add_left hq _)
  have h : (period r 0:ℝ)*Across.size x ≤
      Across.size y + ((u-t:ℕ):ℝ)*d*count w := by exact_mod_cast hu'
  rw [he] at h
  rw [Nat.cast_mul] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
  linarith

theorem affine (hl : Two.Loop G l) (hc : G.Connected)
    (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r)
    (ht : Odd t) (hu : Odd u) (hle : t ≤ u) (hb : small r 0 < t)
    (hw : Leader G (period r 0) w) :
    rho G u = rho G t + (u-t:ℕ)*((count w : ℝ)/period r 0) := by
  obtain ⟨z,hz,he⟩ := hw.offer (Empty.elim : Empty → V)
  have hg := gain hl ht hu hle hz
  rw [he] at hg
  have he' := le_antisymm (upper hl hc hr ht hu hle hb hw) hg
  have hp : (0:ℝ) < period r 0 := by exact_mod_cast period_pos r 0
  apply mul_right_cancel₀ hp.ne'
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne',he']

end FracDenom.Stretch
