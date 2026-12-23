/-
The frequency calculation turns winding into a common star.
-/
import FracDenom.OrbitRows

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y : Color p}
variable {S T U : Finset (Color p)}
variable {R : Site p → Finset (Color p)} {r : ℕ}


noncomputable def hits (R : Site p → Finset (Color p)) (L : Site p → Color p) :=
  univ.filter fun i => L i ∈ R i

theorem sees {L : Site p → Color p} : i ∈ hits R L ↔ L i ∈ R i := by simp [hits]

def Rows (R : Site p → Finset (Color p)) :=
  Cross R ∧ ∀ L, Maps L → p.h ≤ (hits R L).card+1

theorem Rows.rich (a : Rows R) {L : Site p → Color p} (l : Maps L) : Rich (hits R L) := by
  refine ⟨?_,a.2 _ l⟩
  intro i j he hi hj
  exact a.1 he _ (sees.mp hi) _ (sees.mp hj) (l he)

noncomputable def race (R : Site p → Finset (Color p)) (r z : ℕ) :=
  hits R (pivot p (r+z))

theorem count_rows (r : ℕ) (R : Site p → Finset (Color p)) :
    ∑ z ∈ range (p.q*p.n), (race R r z).card = p.q * ∑ i, (R i).card := by
  simp only [race,hits,card_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  simpa only [← card_filter,filter_mem_eq_inter,univ_inter] using
    frequency r i (fun x => if x ∈ R i then 1 else 0)

theorem Rows.motion (a : Rows R) (r : ℕ) : Motion (race R r) := by
  refine ⟨fun z => a.rich (pivot_maps _ _),?_⟩
  intro z
  refine ⟨focus p (r+z),fun i hi => ?_⟩
  rw [race,race,sees,sees,← add_assoc,solo _ _ hi]

theorem Rows.common (a : Rows R) (hw : wind (read ∘ race R r) (p.q*p.n) ≠ 0) :
    ∃ x, ∀ i y, y ∈ R i ↔ x ∈ arc p.m y := by
  have hv (z : ℕ) : ∃ i, AtMost i (race R r z) (race R r (z+1)) ∧
      phase 1 (-(p.n:Site p)-(r:Site p)) z i = 0 := by
    refine ⟨focus p (r+z),?_,?_⟩
    · intro j hj
      rw [race,race,sees,sees,← add_assoc,solo _ _ hj]
    have hi := at_focus p (r+z)
    unfold timing phase at hi
    unfold phase
    rw [Nat.cast_add] at hi
    linear_combination hi
  have hm := a.motion r
  have he : race R r (p.q*p.n) = race R r 0 := by
    rw [race,race,add_zero,funext (closed p r)]
  have hs (i : Site p) : (R i).Nonempty :=
    let ⟨z,hz⟩ := (hm.varies he hw i).1
    ⟨_,sees.mp hz⟩
  apply same_row a.1 hs
  have ht := hm.total (one p) (by rw [length_one]) he hw hv
  rw [count_rows,mul_one,mul_assoc,mul_comm p.n p.h,p.gap,mul_add,mul_one] at ht
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p.q) (Nat.add_right_cancel ht)

end FracDenom.Orbit
