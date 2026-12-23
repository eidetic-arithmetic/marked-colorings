/-
A zero-price letter and row always see three incidences of some free name.
-/
import FracDenom.EdgeGridOne

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

omit [Fintype I] in
theorem Free.all_but_one {U : I → Finset (Finset V)} (p : Free U)
    (k : (atPoint U b r).card = 2) (w : s ≠ r) (n : x ≠ b) :
    (U s ∩ (star univ x).erase {x,b}).card ≤ 1 := by
  obtain ⟨e,f,d,h⟩ := card_eq_two.mp k
  have he : e ∈ atPoint U b r := by simp [h]
  have hf : f ∈ atPoint U b r := by simp [h]
  obtain ⟨l,a⟩ := mem_filter.mp he
  obtain ⟨m,c⟩ := mem_filter.mp hf
  obtain ⟨u,_,rfl⟩ := second (p.edge l) a
  obtain ⟨v,_,rfl⟩ := second (p.edge m) c
  have g : U s ∩ (star univ x).erase {x,b} ⊆ {{u,v}} := by
    intro y hy
    obtain ⟨q,i⟩ := mem_inter.mp hy
    obtain ⟨t,j⟩ := mem_erase.mp i
    have z := (mem_filter.mp j).2
    exact mem_singleton.mpr ((two_meet (p.edge q) (mt same_end.mpr d)
      (p.cross w q l) (p.cross w q m)).resolve_left fun b' => t (eq_edge (p.edge q) z b' n))
  exact (card_le_card g).trans (card_singleton _).le

theorem Cover.cost_two (p : Cover 2 P R M T) :
    M.card + (∑ r, R r) + 2 ≤ Fintype.card I + (zeros P).card ∧
    M.card + 2 ≤ (zeros R).card + (zeros P).card := by
  have g := zeros_le P
  rw [p.double] at g
  have := p.total
  have := zeros_le R
  omega

theorem Cover.unlit (p : Cover 2 P R M T) (q : P b = 0) (z : R r = 0)
    (j : ∀ o ∈ M, (atPoint (T o) b r).card ≤ 2) :
    M.card = Fintype.card I ∧ (∑ r, R r) = 0 ∧
    ∀ o ∈ M, (atPoint (T o) b r).card = 2 := by
  have g := p.through q r
  rw [z,mul_zero] at g
  have l := sum_le_sum j
  rw [sum_const,smul_eq_mul] at l
  have := p.size
  have := p.free_bound
  have := p.total
  exact ⟨by omega,by omega,all_max j (by omega)⟩

theorem Cover.trigger (p : Cover 2 P R M T) (q : P b = 0) (z : R r = 0) :
    ∃ o ∈ M, 2 < (atPoint (T o) b r).card := by
  by_contra! j
  obtain ⟨m,d,g⟩ := p.unlit q z j
  have k := p.cost_two.1
  have w := p.size
  obtain ⟨x,hx,n⟩ := exists_mem_ne (by omega : 1 < (zeros P).card) b
  obtain ⟨s,_,l⟩ := exists_mem_ne (by rw [card_univ]; omega : 1 < (univ : Finset I).card) r
  have u := single_le_sum (s:=univ) (f:=R) (fun _ _ => Nat.zero_le _) (mem_univ s)
  have hs : R s = 0 := by omega
  let A := (star univ x).erase {x,b}
  have ha : {x,b} ∈ star univ x :=
    mem_filter.mpr ⟨in_pair (mem_univ _) (mem_univ _) n,by simp⟩
  have hu : A.card = Fintype.card V-1-1 := by
    rw [card_erase_of_mem ha,star_card (mem_univ _),card_univ]
  have i := p.slice (A:=A) s ((erase_subset _ _).trans (filter_subset ..))
  rw [hs,mul_zero,hu,p.double] at i
  have e := sum_le_sum (s:=M) fun o ho => (p.free o ho).all_but_one (g o ho) l n
  rw [sum_const,smul_eq_mul,mul_one] at e
  change (∑ o ∈ M, (T o s ∩ A).card) ≤ M.card at e
  have y : (∑ e ∈ A, ∑ v ∈ e, P v) ≤ ∑ v, P v :=
    (sum_le_sum_of_subset (erase_subset _ _)).trans (star_sum (mem_zeros.mp hx)).le
  have := p.total
  omega

end FracDenom.EdgeGrid
