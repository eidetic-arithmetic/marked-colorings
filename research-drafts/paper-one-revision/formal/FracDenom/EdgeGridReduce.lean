/-
Removing complete collections of both sorts of stars.
-/
import FracDenom.EdgeGridProvision

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}
variable [Fintype Ω] {F : I → Finset V → Finset Ω}
variable {α β : ℕ} {l : Ω → Option (V ⊕ I)}

structure Reduced (t : ℕ) (F : I → Finset V → Finset Ω) (l : Ω → Option (V ⊕ I))
    (α β h : ℕ) (P : V → ℕ) (R : I → ℕ) (M : Finset Ω) (T : Ω → I → Finset (Finset V))
    : Prop extends Charge F l α β P R M T where
  array : Array t F
  cover : Cover h P R M T
  cost : 2*α+β+h = t

theorem Charge.reduce (q : Charge F l α β P R M T) (p : Array t F)
    (zp : ∃ b, P b = 0) (zr : ∃ r, R r = 0) :
    ∃ h, Reduced t F l α β h P R M T := by
  have d := p.size
  have u := q.total
  rw [p.double,show 2*Fintype.card I*α = Fintype.card I*(2*α) by ring,
    mul_comm (2:ℕ) α] at u
  have g := p.names
  have w : 2*α+β ≤ t := by
    by_contra! j
    have k := Nat.mul_le_mul_left (Fintype.card I) (show t+1 ≤ α*2+β by omega)
    rw [mul_add,mul_one,mul_add] at k
    omega
  obtain ⟨h,eq⟩ := Nat.exists_eq_add_of_le w
  rw [eq,mul_add,mul_add,mul_comm (2:ℕ) α] at g
  refine ⟨h,q,p,⟨p.size,p.double,zp,zr,by omega,?_,?_⟩,eq.symm⟩
  · intro o ho
    rw [q.support]
    have i := q.seen o
    rw [← q.no] at ho
    rw [mem_tags.mp ho] at i
    exact i
  intro r e k
  have hf := (card_le_card (q.sub (r:=r) (D:=hits M T r e) k
    fun o ho he => mem_filter.mpr ⟨ho,he⟩)).trans (q.provided k r _)
  rw [p.lists r e k] at hf
  omega

open Majority in
theorem Array.reduce (p : Array t F) :
    ∃ l α β h P R M T, Reduced t F l α β h P R M T := by
  choose l hl using p.marks
  have j : 3 ≤ Fintype.card V := by rw [p.double]; have := p.size; omega
  obtain ⟨α,g⟩ := minimum j (fun x => (tags l (some (.inl x))).card)
  obtain ⟨β,f⟩ := minimum p.size (fun r => (tags l (some (.inr r))).card)
  let P := rem (fun x => (tags l (some (.inl x))).card) α
  let R := rem (fun r => (tags l (some (.inr r))).card) β
  have q : Charge F l α β P R (tags l none) (trace F) :=
    ⟨fun x => (Nat.add_sub_of_le (g.low x)).symm,fun r => (Nat.add_sub_of_le (f.low r)).symm,
      rfl,hl,rfl⟩
  obtain ⟨h,hq⟩ := q.reduce p g.zero f.zero
  exact ⟨l,α,β,h,P,R,_,_,hq⟩

end FracDenom.EdgeGrid
