/-
The zero-price letters and zero-price rows.
-/
import FracDenom.EdgeGridThree

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

noncomputable def zeros {X : Type} [Fintype X] (f : X → ℕ) :=
  univ.filter (fun x => f x = 0)

section
variable {X : Type} [Fintype X] {f : X → ℕ} {u : X}

@[simp] theorem mem_zeros : u ∈ zeros f ↔ f u = 0 := by simp [zeros]

theorem zeros_le (f : X → ℕ) : Fintype.card X ≤ (∑ x, f x) + (zeros f).card := by
  have g := sum_le_sum (s:=univ) fun x _ =>
    show 1 ≤ f x + (if f x = 0 then 1 else 0) by split <;> omega
  rwa [sum_const,smul_eq_mul,mul_one,card_univ,sum_add_distrib,← card_filter] at g

theorem zeros_eq (e : Fintype.card X = (∑ x, f x) + (zeros f).card) (x : X) :
    f x ≤ 1 := by
  have g := (sum_eq_sum_iff_of_le (s:=univ) (fun y _ =>
    show 1 ≤ f y + (if f y = 0 then 1 else 0) by split <;> omega)).mp
      (by rwa [sum_const,smul_eq_mul,mul_one,card_univ,sum_add_distrib,← card_filter]) x (mem_univ x)
  omega

theorem zeros_sum (f : X → ℕ) : ∑ x ∈ zeros f, f x = 0 :=
  sum_eq_zero fun _ h => mem_zeros.mp h

end

theorem Cover.z_pos (p : Cover h P R M T) : 0 < (zeros P).card := by
  obtain ⟨b,q⟩ := p.zp
  exact card_pos.mpr ⟨b,mem_zeros.mpr q⟩

theorem Cover.y_pos (p : Cover h P R M T) : 0 < (zeros R).card := by
  obtain ⟨r,q⟩ := p.zr
  exact card_pos.mpr ⟨r,mem_zeros.mpr q⟩

theorem Cover.zero_grid (p : Cover h P R M T) :
    (zeros R).card*((pairs (zeros P)).card*h) ≤ ∑ o ∈ M, rows (box (T o) (zeros P)) (zeros R) := by
  simpa only [zeros_sum,mul_zero,zero_add] using p.grid (zeros P) (zeros R)

theorem Cover.zero_edge (p : Cover h P R M T) (he : e ∈ pairs (zeros P)) (hr : r ∈ zeros R) :
    h ≤ (hits M T r e).card := by
  obtain ⟨k,n⟩ := mem_powersetCard.mp he
  have w := p.cell r e n
  have g : ∑ b ∈ e, P b = 0 := sum_eq_zero fun _ l => mem_zeros.mp (k l)
  rwa [g,mem_zeros.mp hr,add_zero,zero_add] at w

theorem Cover.zero_pair (p : Cover h P R M T) (he : e ∈ pairs (zeros P)) :
    h ≤ (stock M T e).card + 1 := by
  obtain ⟨k,n⟩ := mem_powersetCard.mp he
  have w := p.floor n
  have g : ∑ b ∈ e, P b = 0 := sum_eq_zero fun _ l => mem_zeros.mp (k l)
  rwa [load,g,zero_add] at w

end FracDenom.EdgeGrid
