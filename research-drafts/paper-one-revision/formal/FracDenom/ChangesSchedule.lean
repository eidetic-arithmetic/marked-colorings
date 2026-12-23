/-
The two changed graphs and the original have simultaneous
positive tight folds. A large multiple works as its own cutoff.
-/
import FracDenom.ChangesLower

open SimpleGraph
namespace FracDenom.Changes
open Swing

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} {a b : ℕ → ℕ}
    {p q t m : ℕ}

structure Schedule (p : ℕ) (a b : ℕ → ℕ) : Prop where
  pos : 0 < p
  cap : ∀ s, a s + b s ≤ s
  left : ∀ s ≥ p, a (s+p) = a s + a p
  right : ∀ s ≥ p, b (s+p) = b s + b p

theorem Schedule.first (h : Schedule p a b) : Line p a :=
  ⟨h.pos,fun s => by have := h.cap s; omega,h.left⟩

theorem Schedule.second (h : Schedule p a b) : Line p b :=
  ⟨h.pos,fun s => by have := h.cap s; omega,h.right⟩

theorem Schedule.multiple (h : Schedule p a b) (hm : 0 < m) : Schedule (p*m) a b :=
  ⟨Nat.mul_pos h.pos hm,h.cap,(h.first.multiple hm).next,(h.second.multiple hm).next⟩

theorem pair_of_nonedge (hx : x ≠ y) (hy : ¬G.Adj x y) :
    Pair G x y (fun s => foldPrice (G ⊔ edge x y) s-foldPrice G s)
      (fun s => foldPrice (identify G x y) s-foldPrice G s) := by
  classical
  have hh {s n z} (h : pairCount G x y s n z) : foldPrice G s ≤ n := by
    obtain ⟨A,i,_,f,he,_⟩ := h
    exact HasFold.bound ⟨A,i,he,⟨f⟩⟩
  exact ⟨hx,hy,fun _ => (Nat.add_sub_of_le
    (hh ((pairCount.join_iff hx).mpr (foldPrice.has _ _)))).symm,
    fun _ => (Nat.add_sub_of_le
    (hh ((identified hx hy).mpr (foldPrice.has _ _)))).symm⟩

variable [DecidableEq V]

theorem at_multiple (hg : TightFold G q)
    (h : Shifts (foldPrice G) t q (foldPrice G q)) (ht : t ≤ m*q) :
    Shifts (foldPrice G) (m*q) (m*q) (foldPrice G (m*q)) := by
  intro s hs
  rw [foldPrice.mult hg]
  exact h.iterate (ht.trans hs) m

theorem Pair.simultaneous (h : Pair G x y a b) :
    ∃ p, Schedule p a b ∧ TightFold G p ∧ TightFold (G ⊔ edge x y) p ∧
        TightFold (identify G x y) p := by
  obtain ⟨i,hi,hG,hH⟩ := common G (G ⊔ edge x y)
  obtain ⟨j,hj,hK,_⟩ := small_tight_fold (identify G x y)
  let q := j*i
  have hq : 0 < q := Nat.mul_pos hj hi
  have hg : TightFold G q := hG.times _
  have hh : TightFold (G ⊔ edge x y) q := hH.times _
  have hk : TightFold (identify G x y) q := by unfold q; rw [mul_comm]; exact hK.times _
  obtain ⟨t,ht⟩ := shift hg hq
  obtain ⟨u,hu⟩ := shift hh hq
  obtain ⟨v,hv⟩ := shift hk hq
  let m := t+u+v+1
  have hm : m ≤ m*q := Nat.le_mul_of_pos_right _ hq
  have h₁ := at_multiple hg ht (m := m) (by unfold m at *; omega)
  have h₂ := at_multiple hh hu (m := m) (by unfold m at *; omega)
  have h₃ := at_multiple hk hv (m := m) (by unfold m at *; omega)
  refine ⟨m*q,⟨Nat.mul_pos (Nat.succ_pos _) hq,h.cap,fun s hs => ?_,fun s hs => ?_⟩,
    hg.times _,hh.times _,hk.times _⟩
  · have he := h₂ s hs
    rw [h.joined,h.joined,h.joined,h₁ s hs] at he
    omega
  · have he := h₃ s hs
    rw [h.merged,h.merged,h.merged,h₁ s hs] at he
    omega

theorem Pair.schedule (h : Pair G x y a b) : ∃ p, Schedule p a b := by
  obtain ⟨p,hp,_⟩ := h.simultaneous
  exact ⟨p,hp⟩

end FracDenom.Changes
