/-
A complete characterization for all singleton weights of an arbitrary array.
-/
import FracDenom.ControllerInflate
import FracDenom.ControllerUnit

open Finset
namespace FracDenom.Controller


open Witness Merger Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable {M N : Marks X I} {w a b : X}

variable {W H : X → Frame X I → ℕ} {n : ℕ}


variable [Fintype X]
variable {a : X → ℕ}

theorem realize (hc : 3 ≤ Fintype.card I) (hx : x ∈ U) (h : M.src ⊆ U.erase x)
    (q : 2 ≤ M.src.card) (e : (∑ y ∈ U, a y) = t+1)
    (l : 0 < a x) (m : ∀ y ∈ M.src, 0 < a y)
    (s : ∀ y ∈ U, y ≠ x → ∀ f, W y f = a y)
    (k : ∀ f, W x f + (if SameRow M f then 1 else 0) = a x) : Realizes U t W := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨j,d⟩ := Majority.other hc i
  obtain ⟨A⟩ := extra q
  let r : Design U x M := ⟨hc,hx,h,q,i,j,d,A⟩
  have p : Realizes U M.src.card (one r.lists) :=
    ⟨_,_,_,r.system,fun _ _ _ => rfl⟩
  let b := fun y => a y - basic x M y
  have hb (y) (_ : y ∈ U) : basic x M y + b y = a y := by
    apply Nat.add_sub_of_le
    unfold basic
    split
    next z =>
      rcases mem_insert.mp z with rfl|z
      · exact l
      exact m y z
    exact Nat.zero_le _
  apply p.fill b
  · have eq := sum_congr (s₁:=U) (s₂:=U) rfl hb
    rw [sum_add_distrib,sum_basic h hx,e] at eq
    omega
  intro y hy f
  by_cases z : y=x
  · subst y
    have eq := hb x hx
    rw [show basic x M x = 1 by simp [basic]] at eq
    rw [r.amount]
    have := k f
    split at this <;> split <;> first | omega | contradiction
  rw [s y hy z f,r.other hy z,hb y hy]

theorem table (hc : 3 ≤ Fintype.card I) : Realizes U t W ↔ Fits U t W := by
  constructor
  · rintro ⟨Ω,h,F,p,g⟩
    obtain ⟨a,q|q⟩ := necessary p
    · exact ⟨a,.inl ⟨q.1,fun y hy f => (g y hy f).symm.trans (q.2 y hy f)⟩⟩
    obtain ⟨e,x,hx,M,h,n,b,l,m,s,k⟩ := q
    exact ⟨a,.inr ⟨e,x,hx,M,h,n,b,l,m,fun y hy d f =>
      (g y hy f).symm.trans (s y hy d f),fun f => by rw [← g x hx f,k]⟩⟩
  rintro ⟨a,⟨e,q⟩|⟨e,x,hx,M,h,n,_,l,m,s,k⟩⟩
  · exact (origin hc U).fill a (by simpa using e) (fun y hy f => by simp [q y hy f])
  exact realize hc hx h n e l m s k

end FracDenom.Controller
