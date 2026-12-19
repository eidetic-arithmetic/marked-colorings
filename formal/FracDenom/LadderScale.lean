/-
At the threshold every coloring of the source extends on its own
palette whenever the fold is divisible by 2D+1. This gives the
exact replication factor, including for a prescribed named list.
-/
import FracDenom.LadderExact

open Finset
namespace FracDenom.Ladder
open Theta (Slots Assigned)

variable {D s k d n z : ℕ} {Ω V : Type} [DecidableEq Ω] [Fintype Ω]
    {G : SimpleGraph V} {t : Slots V}

theorem at_base (ht : Assigned G t) (f : Fold G Ω ((2*D+1)*d))
    (hn : Fintype.card Ω = 3*((2*D+1)*d)) :
    ∃ F : Fold (net D G t) Ω ((3*D+1)*d),
      ∀ v i, i ≤ 3*D → core (cell F v) i = f.colors v := by
  have hu : Fintype.card Ω = 2*((3*D+1)*d)+d := hn.trans (by ring)
  exact realize ht f hu (Nat.mul_le_mul_right _ (by omega)) (by exact le_of_eq (by ring)) le_rfl

theorem fold_iff (hd : 0 < D) (ht : Assigned G t) (d : ℕ) :
    HasFold (net D G t) ((3*D+1)*d) (3*((2*D+1)*d)) ↔
      HasFold G ((2*D+1)*d) (3*((2*D+1)*d)) := by
  classical
  constructor
  · rintro ⟨Ω,i,hn,⟨f⟩⟩
    obtain ⟨g,_⟩ := signal hd f (d := d) (hn.trans (by ring)) rfl
    exact ⟨Ω,i,hn,⟨g⟩⟩
  · rintro ⟨Ω,i,hn,⟨f⟩⟩
    obtain ⟨g,_⟩ := at_base ht f hn
    exact ⟨Ω,i,hn,⟨g⟩⟩

theorem exact_sizes (he : (3*D+1)*n = (6*D+3)*k) :
    ∃ d, k = (3*D+1)*d ∧ n = 3*((2*D+1)*d) := by
  have hl : 2*k ≤ n := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*D+1)
    nlinarith
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact ⟨d,by nlinarith,by nlinarith⟩

theorem cancel_gcd (t s z : ℕ) (ht : 0 < t) : t ∣ z*s ↔ t / Nat.gcd t s ∣ z := by
  have hp := Nat.gcd_pos_of_pos_left s ht
  have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left t s)
  have hn := Nat.mul_div_cancel' (Nat.gcd_dvd_right t s)
  constructor
  · intro he
    apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [hm,mul_left_comm,hn]
    exact he
  · intro he
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left t s) hp,mul_comm] at he
    exact he.trans (Nat.mul_dvd_mul_left z (Nat.gcd_dvd_right t s))

def repeatList (z : ℕ) (A : Finset Ω) := A ×ˢ (univ : Finset (Fin z))

omit [DecidableEq Ω] [Fintype Ω] in
theorem repeat_size (z : ℕ) (A : Finset Ω) : (repeatList z A).card = z*A.card := by
  simp [repeatList,mul_comm]

theorem replication (ht : Assigned G t) (f : Fold G Ω s)
    (hn : Fintype.card Ω = 3*s) (z : ℕ) :
    (∃ k, (3*D+1)*Fintype.card (Ω × Fin z) = (6*D+3)*k ∧
      ∃ F : Fold (net D G t) (Ω × Fin z) k, ∀ v i, i ≤ 3*D →
        core (cell F v) i = repeatList z (f.colors v)) ↔
      (2*D+1)/Nat.gcd (2*D+1) s ∣ z := by
  have h : Fintype.card (Ω × Fin z) = 3*(z*s) := by rw [Fintype.card_prod,Fintype.card_fin,hn]; ring
  rw [← cancel_gcd _ _ _ (by omega)]
  constructor
  · rintro ⟨k,he,_⟩
    obtain ⟨d,_,hh⟩ := exact_sizes he
    exact ⟨d,by omega⟩
  · rintro ⟨d,he⟩
    have hc (v) : (repeatList z (f.colors v)).card = (2*D+1)*d := by rw [repeat_size,f.size,he]
    let g : Fold G (Ω × Fin z) ((2*D+1)*d) :=
      ⟨fun v => repeatList z (f.colors v),hc,fun _ _ e =>
        disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp (f.separate e)
          (mem_product.mp h₁).1 (mem_product.mp h₂).1⟩
    rw [he] at h
    exact ⟨(3*D+1)*d,by rw [h]; ring,at_base ht g h⟩

end FracDenom.Ladder
