/-
The forced crossing cells and the two repeated edges of the exceptional triple.
-/
import FracDenom.EdgeGridSaturation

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
variable (p : Reduced t F l α β 2 P R M T) (k : Triple P R M T a b d r u₁ u₂)
include p k

theorem Reduced.triple_cross (g : Across P x y)
    (q : l o = some (.inl x) ∨ l o = some (.inl y) ∨ l o = some (.inr s) ∨
      (s = r ∧ x ≠ d ∧ o = u₁)) : o ∈ F s {x,y} := by
  let D : Finset Ω := if s = r then {if x = d then u₂ else u₁} else ∅
  have hy := g.2
  rw [k.zero] at hy
  have ey : ∀ v : V, v ∈ ({a,b,d} : Finset V) → ({x,y} : Finset V) ≠ {a,v} := by
    intro v hv eq
    have yn : y ∈ ({a,v} : Finset V) := eq ▸ (show y ∈ ({x,y} : Finset V) by simp)
    simp only [mem_insert,mem_singleton] at hv yn hy
    grind
  have eab := ey b (by simp)
  have ead := ey d (by simp)
  have ebd : ({x,y} : Finset V) ≠ {b,d} := by
    intro eq
    have yn : y ∈ ({b,d} : Finset V) := eq ▸ (show y ∈ ({x,y} : Finset V) by simp)
    exact hy (mem_insert_of_mem yn)
  refine p.forced (D:=D) g.ne ?_ ?_ ?_
  · intro u hu z
    rw [k.names,mem_insert,mem_singleton] at hu
    rcases hu with hu|hu
    · subst u
      have v := k.ball z
      have sr : s = r := by_contra fun n => eab (v.2 n)
      have xv : x ≠ d := by
        intro xd
        have := pair_meet.mp v.1
        rw [xd] at this
        simp only [mem_insert,mem_singleton] at this hy
        have := k.ad
        have := k.bd
        grind
      simp [D,sr,xv]
    subst u
    have v := k.tip z
    have sr : s = r := by_contra fun n => (v.2 n).elim ead ebd
    have xd : x = d := by
      have := v.1.resolve_right eab
      simp only [mem_insert,mem_singleton] at this hy
      grind
    simp [D,sr,xd]
  · have := g.sum k.small
    rw [k.row]
    by_cases f : s = r <;> simp [D,f] <;> omega
  rcases q with u|u|u|⟨sr,i,w⟩
  · exact .inl u
  · exact .inr (.inl u)
  · exact .inr (.inr (.inl u))
  exact .inr (.inr (.inr (by simp [D,sr,i,w])))

theorem Reduced.triple_tip (s : I) : u₂ ∈ F s {a,d} := by
  have v : P a = 0 := mem_zeros.mp (by simp [k.zero])
  have z : P d = 0 := mem_zeros.mp (by simp [k.zero])
  by_cases y : s = r
  · refine p.forced (D:=M) k.ad (fun _ ho _ => ho) ?_ (.inr (.inr (.inr (by simp [k.names]))))
    rw [v,z,k.row,k.names,card_pair k.ne]
    simp [y]
  refine p.forced (D:={u₂}) k.ad ?_ ?_ (.inr (.inr (.inr (by simp))))
  · intro u hu h
    rw [k.names,mem_insert,mem_singleton] at hu
    rcases hu with g|g
    · subst u
      exact (k.bd (same_end.mp ((k.ball h).2 y).symm)).elim
    exact mem_singleton.mpr g
  rw [v,z,k.row]
  simp [y]

end FracDenom.EdgeGrid
