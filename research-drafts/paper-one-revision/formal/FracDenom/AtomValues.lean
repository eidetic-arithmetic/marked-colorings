/-
All settings have the same fractional price. A tight fold
disappears exactly when its requested table is empty.
-/
import FracDenom.AtomTests

open SimpleGraph Finset
namespace FracDenom.Atoms
open Swing Interpolation

variable {T : AddSubmonoid ℕ} {t p d c L : ℕ} {E : Finset ℕ}
    {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : I → V}
    {R : Record (base c T) I}

theorem first_multiple (h : First T d) (L : ℕ) : ∃ k ∈ T, L < k := by
  refine ⟨(L+1)*d,?_,(Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ h.pos)⟩
  simpa using T.nsmul_mem h.mem (L+1)

omit [DecidableEq V] in
theorem no_list (h : First T d) (hc : 3 ≤ c)
    (k : Report G a (base c T) E R) (s : ℕ) :
    foldPrice G s = base c T s + Interpolation.bit (s ∈ E ∧ ∀ X, ¬R s X) := by
  classical
  rw [bit_of]
  exact k.price (basis_of_price (price hc h.pos h.mem) (room hc T)) _ Iff.rfl

theorem value (h : First T d) (hc : 3 ≤ c) (k : Report G a (base c T) E R) :
    fracChromaticNumber G = c ∧
    (∀ s, TightFold G s ↔ s ∈ T ∧ ∃ X, s ∈ E → R s X) ∧
    ∀ s, c*s ≤ foldPrice G s ∧ foldPrice G s ≤ c*s+2 := by
  classical
  have hl (s) : c*s ≤ foldPrice G s :=
    (Nat.le_add_right _ (gap T s)).trans (k.floor (foldPrice.has G s))
  obtain ⟨m,hm,hs⟩ := first_multiple h (E.sup id)
  have he : m ∉ E := fun e => hs.not_ge (le_sup (f := id) e)
  have hv : fracChromaticNumber G = c := by
    apply Swing.value G (Nat.zero_le _ |>.trans_lt hs) hl
    rw [no_list h hc k]
    simp [bit,he,base,gap_iff.mpr hm]
  refine ⟨hv,fun s => ?_,fun s => ⟨hl s,?_⟩⟩
  · rw [foldPrice.tight_iff,hv,← Nat.cast_mul,Nat.cast_inj,← k.fits,← foldPrice.le]
    have hh := k.floor (foldPrice.has G s)
    unfold base at hh ⊢
    rw [← gap_iff]
    omega
  rw [no_list h hc k,bit_of]
  unfold base
  have := gap_le T s
  split <;> omega

def multiples (p : ℕ) : AddSubmonoid ℕ where
  carrier := {s | p ∣ s}
  zero_mem' := dvd_zero _
  add_mem' := dvd_add

theorem multiples_first (hp : 0 < p) : First (multiples p) p :=
  ⟨hp,dvd_refl _,fun _ hs hm => Nat.le_of_dvd hs hm⟩

theorem periodic (hc : 8 ≤ c) (hl : L < p) (hh : Odd p ∨ 2*L < p) :
    Universal (base c (multiples p)) (Icc 1 L) := by
  refine (independent (multiples_first (by omega : 0 < p)) hc (by simp) ?_).mpr
    (fun t ht => Or.inl ((mem_Icc.mp ht).2.trans_lt hl))
  intro t ht _ he
  have hx := mem_Icc.mp ht
  have hm : p ∣ 2*t := he
  have hn := Nat.le_of_dvd (by omega : 0 < 2*t) hm
  rcases hh with hodd|hh
  · have hw : p ∣ t := hodd.coprime_two_left.symm.dvd_of_dvd_mul_left hm
    have := Nat.le_of_dvd hx.1 hw
    omega
  omega

end FracDenom.Atoms
