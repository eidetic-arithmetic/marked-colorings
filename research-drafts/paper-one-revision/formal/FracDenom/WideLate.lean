/-
Delay the first count that is not divisible by three while
keeping all possible tight folds and the entire real interval.
-/
import FracDenom.WideClassify

open SimpleGraph Finset
namespace FracDenom.Wide
open PairTable

def coins (L : ℕ) : Finset (ℕ × ℕ) := {(L,L),(1,3),(1,0)}
def late (L : ℕ) := AddSubmonoid.closure (coins L : Set (ℕ × ℕ))

variable {L m z : ℕ}

theorem late_iff : (m,z) ∈ late L ↔ ∃ i j h, m = i+j+L*h ∧ z = 3*j+L*h := by
  have b : (AddSubmonoid.closure ({(1,0)} : Set (ℕ × ℕ))) =
      ⊥ ⊔ AddSubmonoid.closure {(1,0)} := (bot_sup_eq _).symm
  rw [late,coins,coe_insert,coe_insert,coe_singleton,
    ← Set.singleton_union,← Set.singleton_union,AddSubmonoid.closure_union,
    AddSubmonoid.closure_union,sup_comm,
    sup_comm (AddSubmonoid.closure {(1,3)}),b]
  simp only [Twin.member,AddSubmonoid.mem_bot,Prod.mk_eq_zero,one_mul,zero_mul,add_zero]
  constructor
  · rintro ⟨u,v,h,⟨p,q,j,⟨a,b,i,r,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨i,j,h,by omega,by omega⟩
  rintro ⟨i,j,h,rfl,rfl⟩
  exact ⟨i+j,3*j,h,⟨i,0,j,⟨0,0,i,⟨rfl,rfl⟩,by simp,rfl⟩,rfl,by simp⟩,rfl,rfl⟩

theorem late_ne (L : ℕ) : late L ≠ ⊥ := by
  have l : (1,0) ∈ late L := AddSubmonoid.subset_closure (by simp [coins])
  intro e
  rw [e,AddSubmonoid.mem_bot] at l
  exact one_ne_zero (congrArg Prod.fst l)

theorem late_valid (L : ℕ) : Valid (late L) := by
  rintro ⟨m,z⟩ f
  obtain ⟨i,j,h,rfl,rfl⟩ := late_iff.mp f
  change 3*j+L*h ≤ 3*(i+j+L*h)
  omega

theorem late_work (L : ℕ) : work (coins L) = 12711+804*Nat.clog 2 L := by
  have a : (L,L) ∉ ({(1,3),(1,0)} : Finset (ℕ × ℕ)) := by simp; omega
  rw [coins,work,sum_insert a,sum_insert (by simp : (1,3) ∉ ({(1,0)} : Finset (ℕ × ℕ))),
    sum_singleton]
  simp
  omega

theorem third (h : z ≤ 3*m) (d : 3 ∣ z) (L : ℕ) : (m,z) ∈ late L := by
  obtain ⟨j,rfl⟩ := d
  exact late_iff.mpr ⟨m-j,j,0,by rw [mul_zero]; omega,by simp⟩

theorem first (p : 0 < L) (h : m ≤ L) (e : z ≤ 3*m) :
    (m,z) ∈ late L ↔ 3 ∣ z ∨ (m = L ∧ z = L) := by
  constructor
  · intro f
    obtain ⟨i,j,k,rfl,rfl⟩ := late_iff.mp f
    by_cases g : k = 0
    · exact Or.inl (by simp [g])
    have := Nat.le_mul_of_pos_right L (Nat.pos_of_ne_zero g)
    exact Or.inr (by omega)
  rintro (d|⟨rfl,rfl⟩)
  · exact third e d L
  exact late_iff.mpr ⟨0,0,1,by simp,by simp⟩

end FracDenom.Wide
