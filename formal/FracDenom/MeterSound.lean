/-
Both digit registers are multiples of the same local unit. Reading
backwards removes both error terms without any division or rounding.
-/
import FracDenom.MeterRead

namespace FracDenom.Meter
open Reg

variable {h u v : ℕ} {s : ℝ} {f : Var h → ℝ}

def readout (f : Var h → ℝ) (a : ℕ) (i : Fin (h+1)) : ℝ :=
  (↑(a / 2^i.val) : ℝ)*f (i,T)

lemma read_step (i : Fin (h+1)) (hi : i.val < h) (a : ℕ)
    (ho : f (i,O) = 0) (ht : f (i,T) = f (pos h (i.val+1),T)) :
    let r := readout f a (pos h (i.val+1))
    r + r + f (term a i) = readout f a i := by
  simp only [readout,at_level _ hi,term_value a i ho,← ht,← add_mul,← Nat.cast_add,split]

theorem read_all (hu : u < 2^h) (hv : v < 2^h) (e : (prog h u v).Sol s f)
    (i : ℕ) (hi : i ≤ h) :
    let p := pos h i
    f (p,X) = readout f u p ∧ f (p,Y) = readout f v p ∧ f (p,D) = 0 ∧ f (p,E) = 0 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have he : pos h h = Fin.last h := Fin.ext (min_self _)
    have hx := e.1.2.2.2 (Fin.last h,X) (by simp [prog])
    have hy := e.1.2.2.2 (Fin.last h,Y) (by simp [prog])
    have hd := e.1.2.2.2 (Fin.last h,D) (by simp [prog])
    have he' := e.1.2.2.2 (Fin.last h,E) (by simp [prog])
    simp [he,hx,hy,hd,he',readout,Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hv]
  | of_succ i hi ih =>
    let p := pos h i
    have hp : p.val = i := at_level _ (by omega)
    have l := (law_iff f p).mp (adds_of_sol e p)
    have ho : f (p,O) = 0 := by linarith [l.1]
    obtain ⟨ht,hdx,hx,hdy,hy,hd,he⟩ := l.2.1 (hp ▸ hi : p.val < h)
    rw [ho,add_zero] at ht
    have hs := read_step p (by omega) u ho ht
    have hs' := read_step p (by omega) v ho ht
    rw [hp] at hs hs' hdx hdy hd he
    obtain ⟨ax,ay,ad,ae⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · rw [← hx,← hdx,ax]; exact hs
    · rw [← hy,← hdy,ay]; exact hs'
    · rw [← hd,ad,zero_add]
    · rw [← he,ae,zero_add]

theorem sound (hu : u ≤ v) (hv : 0 < v) (hl : v < 2^h) (e : (prog h u v).Sol s f) :
    f (0,Z) = u * (s / v) := by
  have hp : pos h 0 = 0 := rfl
  obtain ⟨hx,hy,hd,he⟩ := read_all (hu.trans_lt hl) hl e 0 (Nat.zero_le _)
  simp only [hp,readout,Fin.val_zero,pow_zero,Nat.div_one] at hx hy hd he
  obtain ⟨hm,hm'⟩ := ((law_iff f 0).mp (adds_of_sol e 0)).2.2 rfl
  have hy' := e.1.2.2.1 (0,Y) (by simp [prog])
  have ht : f (0,T) = s / v := by
    rw [eq_div_iff (by positivity : (v : ℝ) ≠ 0),mul_comm,← hy,hy']
  rw [← ht,← hx]
  linarith

end FracDenom.Meter
