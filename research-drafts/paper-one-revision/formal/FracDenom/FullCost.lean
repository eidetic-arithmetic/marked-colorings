/-
The complete price window and the necessary size of every
realization with an empty positive part at some setting.
-/
import FracDenom.FullNamed

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings

variable {V M : Type} [Fintype V] [DecidableEq V] {p k s L n : ℕ} {G : SimpleGraph V} {a : M → V}

omit [Fintype V] [DecidableEq V] in
theorem Free.above (e : Free G a p k L) (h : Ratio p k) (hs : 0 < s) (hl : s ≤ k*L)
    (hn : p*s < k*n) : HasFold G s n := by
  have he := (Distant.extra_iff h).mpr hn
  have ht := (double_le h s).trans (((cost_bounds p k 1 s).1.trans
    (cost_bounds p k 1 s).2).trans he)
  obtain ⟨X,_,hx,_,_⟩ := Distant.two_sets (ht.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨f,_⟩ := e hs hl (by rw [Fintype.card_fin]; exact hn) (fun _ => X) (fun _ => hx)
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨f⟩⟩

theorem Free.upper (e : Free G a p k L) (h : Ratio p k) (hl : 0 < L) :
    fracChromaticNumber G ≤ (p:ℝ)/k + 1/(k*L) := by
  have hk := h.den
  have he := (e.above h (Nat.mul_pos hk hl) le_rfl (extra_strict h (k*L))).ratio (Nat.mul_pos hk hl)
  rw [extra_mul h] at he
  apply he.trans_eq
  push_cast
  field_simp

theorem size_of_rise (hk : 0 < k) (hl : 0 < L) (hr : Rise p k L (fracChromaticNumber G))
    (hN : 2 ≤ Fintype.card V) : Base3.forcingSize L ≤ 4*Fintype.card V := by
  obtain ⟨r,hr',⟨m,_,he⟩,hd⟩ := small_tight_fold G
  have hh : L ≤ r := hr.denominator hk hl (c := (m:ℤ)) hr' (by
    rw [eq_div_iff (by positivity),← he]
    simp)
  exact Base3.forcingSize_lower hN hl ((Nat.pow_le_pow_left hh _).trans hd)

namespace Setting
variable {I J : Type} [Fintype I] [DecidableEq M] [Fintype M] {D : Family J M}
    {A : ListOf p k D I} {T : Finset J} (e : Setting A T L G a)
include e

theorem test (h : Ratio p k) (hs : 0 < s) (hl : s ≤ k*L) :
    HasFold G s n ↔ p*s < k*n ∨ ∃ t, s = k*t ∧ n = p*t ∧ ∃ z, (t,z) ∈ D T := by
  constructor
  · intro hf
    rcases (e.floor h.den hf).eq_or_lt with he|he
    · obtain ⟨t,rfl,rfl⟩ := Distant.grid_eq h he
      exact Or.inr ⟨t,rfl,rfl,(e.multiple t).mp hf⟩
    · exact Or.inl he
  · rintro (he|⟨t,rfl,rfl,hz⟩)
    · exact Free.above e.spare h hs hl he
    · exact (e.multiple t).mpr hz

theorem empty (h : Ratio p k) (hl : 0 < L)
    (hn : ¬ ∃ t, 0 < t ∧ ∃ z, (t,z) ∈ D T) :
    Rise p k L (fracChromaticNumber G) ∧ Base3.forcingSize L ≤ 4*Fintype.card V := by
  have he : Rise p k L (fracChromaticNumber G) :=
    ⟨e.lower.lt_of_ne (Ne.symm (mt (e.live h).mp hn)),Free.upper e.spare h hl⟩
  have hc : 2 ≤ Fintype.card V := by
    have hm := e.floor h.den (HasFold.each G 1)
    rw [mul_one,one_mul] at hm
    exact (Nat.lt_of_mul_lt_mul_left ((mul_comm k 2).trans_lt (h.room.trans_le hm))).le
  exact ⟨he,size_of_rise h.den hl he hc⟩

end Setting
end FracDenom.Tables
