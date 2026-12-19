/-
A prescribed output z is paid for by two missing end pins.
Only one of the two errors is ever nonzero.
-/
import FracDenom.MeterWrite
import FracDenom.PairSets

namespace FracDenom.Meter
open Reg Rounding Direct SectorProg

variable {h u v s z d : ℕ}

noncomputable def chain (a : ℝ) (i : ℕ) := a / 2^i

lemma chain_step (a : ℝ) (i : ℕ) : chain a (i+1) + chain a (i+1) = chain a i := by
  unfold chain
  rw [pow_succ]
  field_simp
  ring

lemma chain_bound {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (i : ℕ) :
    chain a i ∈ Set.Icc 0 b := by
  exact ⟨div_nonneg ha (by positivity),
    (div_le_self ha (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hb⟩

theorem soft (hu : u ≤ v) (hv : 1 ≤ v) (hl : v < 2^h) (hz : z ≤ s)
    (he : |(z:ℝ) - u*((s:ℝ)/v)| ≤ 2^h * (d:ℝ)) :
    ∃ f : Var h → ℝ, (unpinned (prog h u v)).Sol (s:ℝ) f ∧ f (0,Z) = z ∧
      f (0,Y) = s ∧ ∀ w ∈ (prog h u v).zeros, f w ≤ d := by
  have hv' : (v : ℝ) ≠ 0 := by positivity
  let t : ℝ := (s:ℝ)/v
  let x := u*t
  let m := max (z : ℝ) x
  have hvt : (v:ℝ)*t = ↑s := mul_div_cancel₀ _ hv'
  have hb (a : ℕ) (ha : a ≤ v) : ↑a*t ∈ Set.Icc (0:ℝ) s :=
    ⟨by unfold t; positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha)
      (show 0 ≤ t by unfold t; positivity)).trans_eq hvt⟩
  have hx : x ∈ Set.Icc (0:ℝ) s := hb _ hu
  have hz' : (z:ℝ) ∈ Set.Icc (0:ℝ) s := ⟨by positivity,Nat.cast_le.mpr hz⟩
  have hm : m ∈ Set.Icc (0:ℝ) s := ⟨hz'.1.trans (le_max_left ..),max_le hz'.2 hx.2⟩
  have hd := chain_bound (sub_nonneg.mpr (le_max_left (z:ℝ) x))
    ((sub_le_self m hz'.1).trans hm.2)
  have he' := chain_bound (sub_nonneg.mpr (le_max_right (z:ℝ) x))
    ((sub_le_self m hx.1).trans hm.2)
  let f := run h u v t (↑z) m (chain (m-z)) (chain (m-x))
  have ha : Adds h u v f := run_adds _ (chain_step _) (chain_step _)
    (by simp [chain]) (by simp [chain,x])
  refine ⟨f,⟨⟨by simp [unpinned,prog],adds_iff.mp ha,by simp [unpinned],by simp [unpinned]⟩,
    run_bounds h hu hv hb hz' hm hd he'⟩,rfl,by simpa [f,run] using hvt,?_⟩
  have h0 : 0 ≤ (d:ℝ)*2^h := by positivity
  change |(z:ℝ) - x| ≤ 2^h * (d:ℝ) at he
  rw [mul_comm,abs_le] at he
  have hc : chain (m-z) h ≤ ↑d := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^h)).mpr
    exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith [he.1]))
  have hc' : chain (m-x) h ≤ ↑d := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^h)).mpr
    exact sub_le_iff_le_add.mpr (max_le (by linarith [he.2]) (by linarith))
  simp [prog,f,run,Nat.div_eq_of_lt hl,Nat.div_eq_of_lt (hu.trans_lt hl),hc,hc']

abbrev Wire (h u v : ℕ) := PW (prog h u v)
abbrev Test (h u v : ℕ) := PC (prog h u v)
abbrev Node (h u v : ℕ) := Direct.V (Wire h u v) (Test h u v)

noncomputable abbrev core (h u v : ℕ) := Direct.graph (sys (prog h u v))
abbrev ref (h u v : ℕ) : Node h u v := alpha
abbrev out (h u v : ℕ) : Node h u v := beta (wv (0,Z))

theorem spare (hu : u ≤ v) (hv : 1 ≤ v) (hl : v < 2^h) (hz : z ≤ s) (hd : 1 ≤ d)
    (he : |(z:ℝ) - u*((s:ℝ)/v)| ≤ 2^h * (d:ℝ)) :
    pairCount (core h u v) (ref h u v) (out h u v) s (3*s+d) z := by
  obtain ⟨f,hf,ho,hy,h0⟩ := soft hu hv hl hz he
  let n (w : Var h) := if w ∈ (prog h u v).zeros then 0 else ⌊f w⌋₊
  have hn (w : Var h) : n w ≤ ⌈f w⌉₊ ∧ ⌈f w⌉₊ ≤ n w + d := by
    unfold n
    split
    · rename_i hw
      exact ⟨Nat.zero_le _,(Nat.ceil_le.mpr (h0 w hw)).trans (by omega)⟩
    · obtain ⟨a,b⟩ := (Near.floor (hf.2 w).1).band (hf.2 w).1
      exact ⟨a,b.trans (Nat.add_le_add_left hd _)⟩
  have hh : h ≠ 0 := by rintro rfl; simp at hl; omega
  obtain ⟨Ω,i,j,g,hg,he'⟩ := window hf hd (by simp [prog,hy,hh])
    (fun w hw => ite_eq_left hw) hn
  refine ⟨Ω,i,j,g,hg,fun _ => (he' (0,Z)).trans ?_⟩
  simp [prog,ho]

end FracDenom.Meter
