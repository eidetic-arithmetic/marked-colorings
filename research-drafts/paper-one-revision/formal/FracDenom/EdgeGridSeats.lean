/-
The unique free name at a zero row, and the row assigned to each free name.
-/
import FracDenom.EdgeGridJoint

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

theorem Cover.crew_one (p : Cover 2 P R M T) (m : M.card = (zeros R).card) (hr : r ∈ zeros R) :
    (crew M T (zeros P) r).card = 1 := by
  have k (s) (hs : s ∈ zeros R) : 1 ≤ (crew M T (zeros P) s).card := by
    have := p.z_pos
    have := p.width hs
    omega
  symm
  exact (sum_eq_sum_iff_of_le k).mp (le_antisymm (sum_le_sum k) (by
    rw [sum_const,smul_eq_mul,mul_one]; exact p.crew_cap.trans m.le)) r hr

theorem Cover.seated (p : Cover 2 P R M T) (m : M.card = (zeros R).card)
    (ho : o ∈ M) : ∃ r ∈ zeros R, (active (T o) (zeros P) r).Nonempty := by
  have k : M.card*1 ≤ ∑ u ∈ M, (seats (T u) (zeros P) (zeros R)).card := by
    rw [← crew_sum]
    rw [sum_congr (s₁:=zeros R) rfl (fun _ h => p.crew_one m h),sum_const,smul_eq_mul,m]
  have h := all_max (M:=M) (n:=1) (f:=fun u => (seats (T u) (zeros P) (zeros R)).card)
    (fun u hu => (p.free u hu).seats_le _ _) k o ho
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (seats (T o) (zeros P) (zeros R)).card)
  exact ⟨r,mem_filter.mp hr⟩

noncomputable def group (M : Finset Ω) (i : Ω → I) (r : I) := M.filter (fun o => i o = r)

theorem Cover.assign (p : Cover 2 P R M T) (m : M.card = (zeros R).card) :
    ∃ i : Ω → I, (∀ r, (group M i r).card + R r = 1) ∧
      ∀ o ∈ M, zeros P ⊆ active (T o) (zeros P) (i o) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by have := p.size; omega)
  choose! i h g using fun o ho => p.seated m (o:=o) ho
  have he (r) (hr : r ∈ zeros R) : group M i r = crew M T (zeros P) r := by
    ext o
    simp only [group,crew,mem_filter]
    refine and_congr_right fun ho => ⟨fun y => y ▸ g o ho,
      fun k => (p.free o ho).active_unique (g o ho) k⟩
  refine ⟨i,fun r => ?_,fun o ho => ?_⟩
  · by_cases hr : r ∈ zeros R
    · rw [he r hr,p.crew_one m hr,mem_zeros.mp hr]
    have z : group M i r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro o k
      obtain ⟨u,d⟩ := mem_filter.mp k
      exact hr (d ▸ h o u)
    rw [z,card_empty]
    have := p.binary.2 r
    rw [mem_zeros] at hr
    omega
  intro b hb
  obtain ⟨a,ha,y⟩ := mem_biUnion.mp (p.every (h o ho) hb)
  have t := card_le_one.mp (p.crew_one m (h o ho)).le a ha o (mem_filter.mpr ⟨ho,g o ho⟩)
  exact t ▸ y

end FracDenom.EdgeGrid
