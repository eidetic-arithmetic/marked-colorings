/-
Intersecting the finite family of individual tests preserves
the exact comparison budget and all named assignments away
from the indicated folds. A path supplies every larger order.
-/
import FracDenom.LowBoundary

open SimpleGraph Finset
namespace FracDenom.Low
open Interpolation Branch

variable {I V : Type} {G : SimpleGraph V} {a : I → V} {f : ℕ → ℕ}
    {k : ℕ} {E : Finset ℕ} {R : Record f I}

theorem multiple [Fintype I] [Nonempty I] (h : Scale f k)
    (ht : ∀ t ∈ E, Swing.Price (bump f t)) (hr : ∀ t ∈ E, Invariant (R t)) :
    Provides f E R := by
  induction E using Finset.induction with
  | empty =>
    obtain ⟨d,A,B,u⟩ := seed h I
    refine ⟨d,A,B,fun g => ?_⟩
    obtain ⟨V,i,G,a,hg,hv,hf,j⟩ := u g
    exact ⟨V,i,G,a,hg,hv,hf,fun s X => ⟨by simp,fun _ => j s _ le_rfl X⟩,
      fun s n hs => j s n hs.le⟩
  | insert t T _ ih =>
    have hu : Input f k t := ⟨h,ht t (mem_insert_self ..)⟩
    exact (ih (fun _ e => ht _ (mem_insert_of_mem e)) (fun _ e => hr _ (mem_insert_of_mem e))).insert
      (hu.any _ (hr t (mem_insert_self ..)))

def onlyAt (E : Finset ℕ) (R : Record f I) : Record f I := fun t X => t ∈ E → R t X

theorem finite [Fintype I] (h : Scale f k)
    (ht : ∀ t ∈ E, Swing.Price (bump f t)) (hr : ∀ t ∈ E, Invariant (R t)) :
    Offers f (onlyAt E R) := by
  let Q : Record f (Option I) := fun s X => R s (X ∘ some)
  have hh : ∀ t ∈ E, Invariant (Q t) := fun t he X hx p => hr t he _ hx p
  have hu : Offers f (onlyAt E Q) := by
    obtain ⟨d,A,B,u⟩ := multiple h ht hh
    refine ⟨d,A,B,fun g => ?_⟩
    obtain ⟨V,i,G,a,hg,hv,e⟩ := u g
    exact ⟨V,i,G,a,hg,hv,⟨e.budget,e.extra⟩,e.floor⟩
  exact hu.thin h (Option.some_injective I) (fun _ _ => Iff.rfl)

theorem Answer.more (h : Answer G a f R) (hb : Scale f k) (x : V) (m : ℕ) :
    Answer (tail G x m) (old V m ∘ a) f R := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s X
    rw [same x m (hb.room s),h.budget]
  · intro s n hn X
    exact (same x m ((hb.room s).trans hn.le) X).mpr (h.extra hn X)
  rintro s n ⟨Ω,i,he,⟨u⟩⟩
  exact h.floor ⟨Ω,i,he,⟨u.pull (old V m) (fun _ _ e => Or.inl (map_adj_apply.mpr e))⟩⟩

theorem Offers.every (h : Offers f R) (hb : Scale f k) :
    ∃ d A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ g N : ℕ, A*B^g ≤ N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
        Fintype.card V = N ∧ Frame G a g d ∧ Answer G a f R := by
  classical
  obtain ⟨d,A,B,h⟩ := h
  refine ⟨d+2,A+1,B+2,by omega,by omega,fun g N hN => ?_⟩
  obtain ⟨V,i,G,a,p,hV,e⟩ := h g
  obtain ⟨x⟩ := p.connected.nonempty
  have hl : Fintype.card V ≤ N := hV.trans (le_trans (Nat.mul_le_mul (Nat.le_succ _)
    (Nat.pow_le_pow_left (by omega : B ≤ B+2) g)) hN)
  let m := N - Fintype.card V
  exact ⟨Long V m,inferInstance,_,_,(add_order m).trans (Nat.add_sub_of_le hl),
    p.more x m,e.more hb x m⟩

end FracDenom.Low
