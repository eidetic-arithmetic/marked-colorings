/-
Assign each name to the unique row where it can have an active letter.
-/
import FracDenom.EdgeGridActive

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

noncomputable def crew (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (Z : Finset V) (r : I) :=
  M.filter (fun o => (active (T o) Z r).Nonempty)

noncomputable def seats (U : I → Finset (Finset V)) (Z : Finset V) (Y : Finset I) :=
  Y.filter (fun r => (active U Z r).Nonempty)

omit [Fintype V] [Fintype I] in
theorem Free.seats_le {U : I → Finset (Finset V)} (p : Free U) (Z : Finset V) (Y : Finset I) :
    (seats U Z Y).card ≤ 1 :=
  card_le_one.mpr fun _ h _ k => p.active_unique (mem_filter.mp h).2 (mem_filter.mp k).2

omit [Fintype V] [Fintype I] in
theorem crew_sum (M : Finset Ω) (T : Ω → I → Finset (Finset V)) (Z : Finset V) (Y : Finset I) :
    ∑ r ∈ Y, (crew M T Z r).card = ∑ o ∈ M, (seats (T o) Z Y).card := by
  simp only [crew,seats,card_filter]
  rw [sum_comm]

theorem Cover.crew_cap (p : Cover h P R M T) :
    ∑ r ∈ zeros R, (crew M T (zeros P) r).card ≤ M.card := by
  have k := sum_le_sum (s:=M) fun o ho => (p.free o ho).seats_le (zeros P) (zeros R)
  rw [crew_sum]
  simpa only [sum_const,smul_eq_mul,mul_one] using k

theorem Cover.every (p : Cover 2 P R M T) (hr : r ∈ zeros R) :
    zeros P ⊆ (crew M T (zeros P) r).biUnion (fun o => active (T o) (zeros P) r) := by
  intro b hb
  obtain ⟨o,ho,g⟩ := p.trigger (mem_zeros.mp hb) (mem_zeros.mp hr)
  have v : b ∈ active (T o) (zeros P) r := mem_filter.mpr ⟨hb,g⟩
  exact mem_biUnion.mpr ⟨o,mem_filter.mpr ⟨ho,b,v⟩,v⟩

theorem Cover.width (p : Cover 2 P R M T) (hr : r ∈ zeros R) :
    (zeros P).card ≤ (crew M T (zeros P) r).card*2 := by
  have b := (card_le_card (p.every hr)).trans (card_biUnion_le ..)
  have v := sum_le_sum (s:=crew M T (zeros P) r) fun o ho =>
    (p.free o (mem_filter.mp ho).1).active_le (zeros P) r
  rw [sum_const,smul_eq_mul] at v
  exact b.trans v

theorem Cover.lower (p : Cover 2 P R M T) :
    (zeros R).card ≤ M.card ∧ 2 ≤ (zeros P).card ∧
    (3 ≤ (zeros P).card → (zeros R).card*2 ≤ M.card) := by
  have g := sum_le_sum (s:=zeros R) fun r hr =>
    show 1 ≤ (crew M T (zeros P) r).card by have := p.z_pos; have := p.width hr; omega
  rw [sum_const,smul_eq_mul,mul_one] at g
  have b := g.trans p.crew_cap
  refine ⟨b,by have := p.cost_two.2; omega,fun q => ?_⟩
  have w := sum_le_sum (s:=zeros R) fun r hr =>
    show 2 ≤ (crew M T (zeros P) r).card by have := p.width hr; omega
  rw [sum_const,smul_eq_mul] at w
  exact w.trans p.crew_cap

end FracDenom.EdgeGrid
