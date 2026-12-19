/-
The number of spare names and the allowance for a path
are independent resources. On disjoint alphabets both add.
-/
import FracDenom.SpokeBounds

open SimpleGraph Finset
namespace FracDenom.Spokes
open Excess

variable {V : Type} {G : SimpleGraph V} {h k l n s d e r w : ℕ}

def Batch (G : SimpleGraph V) (k d r : ℕ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (A : State Ω k) (B : V → State Ω k),
    Fintype.card Ω = 2*k+d ∧ Fits G 1 1 r A B

theorem Batch.add (x : Batch G k d r) (y : Batch G l e w) :
    Batch G (k+l) (d+e) (r+w) := by
  obtain ⟨U,f,t,A,B,hn,hx⟩ := x
  obtain ⟨W,g,u,C,D,hm,hy⟩ := y
  let mix (P : State U k) (Q : State W l) : State (U ⊕ W) (k+l) :=
    ⟨P.val.disjSum Q.val,by rw [card_disjSum,P.property,Q.property]⟩
  refine ⟨U ⊕ W,inferInstance,inferInstance,mix A C,fun i => mix (B i) (D i),?_,fun i => ?_,fun i j a => ?_⟩
  · rw [Fintype.card_sum,hn,hm];omega
  · rw [mul_add]
    apply le_trans _ (Nat.add_le_add (hx.near i) (hy.near i))
    rw [← card_disjSum]; apply le_of_eq; congr 1; ext z; cases z <;> simp [mix]
  rw [mul_add]
  apply le_trans _ (Nat.add_le_add (hx.overlap a) (hy.overlap a))
  rw [← card_disjSum]; apply le_of_eq; congr 1; ext z; cases z <;> simp [mix]

theorem Batch.zeros (G : SimpleGraph V) (d : ℕ) : Batch G 0 d 0 :=
  ⟨Fin d,inferInstance,inferInstance,⟨∅,rfl⟩,fun _ => ⟨∅,rfl⟩,by simp,
    fun i => by simp,fun i j a => by simp⟩

theorem Batch.pad (x : Batch G k d r) (h : d ≤ e) : Batch G k e r := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [add_zero] using x.add (zeros G y)

theorem Batch.mul (x : Batch G k d r) (n : ℕ) : Batch G (n*k) (n*d) (n*r) := by
  induction n with
  | zero => simpa using zeros G 0
  | succ n ih => simp only [Nat.succ_mul]; exact ih.add x

theorem Batch.no_spares (hc : HasFold G s n) (hs : 3*s ≤ n) :
    Batch G n 0 (n-2*s) :=
  alphabets (m := 1) (b := 1) 0 hc (by omega) (by omega)

theorem Batch.realize (hh : 0 < h) :
    Batch G k d (h*d) ↔ HasFold (graph G h h) k (2*k+d) := by
  classical
  constructor
  · rintro ⟨Ω,t,u,A,B,hn,hB⟩
    have hc : Fits G h h d A B :=
      ⟨fun i => by simpa using hB.near i,fun i j e => by simpa using hB.overlap e⟩
    obtain ⟨F,_⟩ := hc.fill hh hn
    exact ⟨Ω,t,hn,⟨F⟩⟩
  rintro ⟨Ω,t,hn,⟨F⟩⟩
  have hx := read hh hn F
  exact ⟨Ω,t,inferInstance,state F hub,fun i => state F (old i),hn,
    fun i => by simpa using hx.near i,fun i j e => by simpa using hx.overlap e⟩

end FracDenom.Spokes
