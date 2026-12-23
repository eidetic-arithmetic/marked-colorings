/-
A common circuit evaluation over integers and reals. On exact
integer inputs both error chains vanish identically.
-/
import FracDenom.MeterRead

namespace FracDenom.Meter
open Reg

def dbl (a i : ℕ) := a / 2^(i+1) + a / 2^(i+1)

lemma dbl_le (a i : ℕ) : dbl a i ≤ a := by
  refine le_trans ?_ (Nat.div_le_self a (2^i))
  exact (Nat.le_add_right ..).trans_eq (split a i)

variable {h u v : ℕ} {R : Type} [Semiring R]

def run (h u v : ℕ) (t z m : R) (d e : ℕ → R) : Var h → R
  | (_,O) => 0
  | (_,T) => t
  | (i,X) => ↑(u / 2^i.val)*t
  | (i,Y) => ↑(v / 2^i.val)*t
  | (i,XX) => ↑(dbl u i.val)*t
  | (i,YY) => ↑(dbl v i.val)*t
  | (i,D) => d i.val
  | (i,E) => e i.val
  | (_,M) => m
  | (_,Z) => z

variable {t z m s : R} {d e : ℕ → R}

lemma run_adds (h : ℕ) (dstep : ∀ i, d (i+1) + d (i+1) = d i)
    (estep : ∀ i, e (i+1) + e (i+1) = e i)
    (hm : z + d 0 = m) (hm' : ↑u*t + e 0 = m) :
    Adds h u v (run h u v t z m d e) := by
  intro i
  apply (law_iff _ _).mpr
  refine ⟨zero_add _,?_,?_⟩
  · intro hi
    have ho : run h u v t z m d e (i,O) = 0 := rfl
    rw [term_value u i ho,term_value v i ho]
    simp only [run,at_level _ hi,add_zero,dstep,estep,
      dbl,← add_mul,← Nat.cast_add,split,and_self]
  · intro hi
    simp only [run,hi,pow_zero,Nat.div_one,hm,hm',and_self]

lemma run_bounds [Preorder R] (h : ℕ) (hu : u ≤ v) (hv : 1 ≤ v)
    (hb : ∀ a : ℕ, a ≤ v → ↑a*t ∈ Set.Icc 0 s)
    (hz : z ∈ Set.Icc 0 s) (hm : m ∈ Set.Icc 0 s)
    (hd : ∀ i, d i ∈ Set.Icc 0 s) (he : ∀ i, e i ∈ Set.Icc 0 s) :
    ∀ w, run h u v t z m d e w ∈ Set.Icc 0 s := by
  rintro ⟨i,j⟩
  cases j
  · simpa [run] using hb 0 (Nat.zero_le _)
  · simpa [run] using hb 1 hv
  · exact hb _ ((Nat.div_le_self ..).trans hu)
  · exact hb _ (Nat.div_le_self ..)
  · exact hb _ ((dbl_le ..).trans hu)
  · exact hb _ (dbl_le ..)
  · exact hd _
  · exact he _
  · exact hm
  · exact hz

theorem integral (hu : u ≤ v) (hv : 1 ≤ v) (hl : v < 2^h) (a : ℕ) :
    ∃ f : Var h → ℕ, (prog h u v).Sol (v*a) f ∧ f (0,Z) = u*a := by
  let f := run h u v a (u*a) (u*a) (fun _ => 0) (fun _ => 0)
  have ha : Adds h u v f := run_adds _ (fun _ => rfl) (fun _ => rfl) rfl (by simp)
  have ht : u*a ∈ Set.Icc 0 (v*a) := ⟨Nat.zero_le _,Nat.mul_le_mul_right _ hu⟩
  have hz (i : ℕ) : (fun _ : ℕ => 0) i ∈ Set.Icc (0 : ℕ) (v*a) := ⟨le_rfl,Nat.zero_le _⟩
  refine ⟨f,⟨⟨by simp [prog],adds_iff.mp ha,?_,?_⟩,
    run_bounds _ hu hv (fun b hb => by simpa using Nat.mul_le_mul_right a hb) ht ht hz hz⟩,rfl⟩
  · simp [prog,f,run]
  · simp [prog,f,run,Nat.div_eq_of_lt hl,Nat.div_eq_of_lt (hu.trans_lt hl)]

end FracDenom.Meter
