/-
A vacancy travels through alternate common and unused names,
or through names private to opposite ends. The two processes
have different parity.
-/
import FracDenom.Vacancy

open Finset SimpleGraph
namespace FracDenom.Distance
open Girth

variable {V Ω : Type} [DecidableEq Ω] {G : SimpleGraph V} {x y : V}
    {s k : ℕ} {c : Ω} {f : Fold G Ω s}

theorem Vacant.increase (h : Vacant f x (2*k+1) c) (hd : Far G (2*k) y x)
    (hz : f.joint x y + k ≤ s) :
    ∃ g : Fold G Ω s, g.joint x y = f.joint x y + k := by
  induction k generalizing f c with
  | zero => exact ⟨f,rfl⟩
  | succ k ih =>
    have h₁ : (f.colors x ∩ f.colors y).card < (f.colors y).card := by
      rw [f.size]; change f.joint x y < s; omega
    have h₂ : (f.colors x ∩ f.colors y).card < (f.colors x).card := by
      rw [f.size]; change f.joint x y < s; omega
    obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card h₁
    obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card h₂
    have hx : b ∉ f.colors x := fun he => hb' (mem_inter.mpr ⟨he,hb⟩)
    have hy : a ∉ f.colors y := fun he => ha' (mem_inter.mpr ⟨ha,he⟩)
    obtain ⟨g,hg,mg,eg,_⟩ := h.trade b
    have gx := eg hx
    have gy := mg _ hd
    rw [Nat.mul_succ] at hg
    obtain ⟨u,hu,mu,_,eu⟩ := hg.trade a
    have uy := mu y (fun w => by have := hd w; omega)
    have ux := eu (Nat.succ_pos _) (gx.symm ▸ ha)
    have he : u.joint x y = f.joint x y + 1 := by
      have he' : insert b ((f.colors x).erase a) ∩ f.colors y =
          insert b (f.colors x ∩ f.colors y) := by
        ext z
        simp only [mem_inter,mem_insert,mem_erase]
        grind
      rw [Fold.joint,uy,gy,ux,gx,he',card_insert_of_notMem hb']
      rfl
    obtain ⟨l,hl⟩ := ih hu (fun w => by have := hd w; omega) (by omega)
    exact ⟨l,by omega⟩

variable [Fintype Ω]

theorem Vacant.decrease (h : Vacant f x (2*k) c)
    (hd : ∀ w : G.Walk y x, 2*k ≤ w.length + 1)
    (hn : 2*s < Fintype.card Ω) (hc : c ∉ f.colors y) (hz : k ≤ f.joint x y) :
    ∃ g : Fold G Ω s, g.joint x y + k = f.joint x y := by
  induction k generalizing f c with
  | zero => exact ⟨f,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := card_pos.mp
      (show 0 < (f.colors x ∩ f.colors y).card from Nat.zero_lt_of_lt hz)
    rw [Nat.mul_succ] at h
    obtain ⟨g,hg,mg,_,eg⟩ := h.trade a
    have gy := mg y (fun w => by have := hd w; omega)
    have gx := eg (Nat.succ_pos _) (mem_inter.mp ha).1
    have he : g.joint x y + 1 = f.joint x y := by
      have he' : insert c ((f.colors x).erase a) ∩ f.colors y =
          (f.colors x ∩ f.colors y).erase a := by
        ext z
        simp only [mem_inter,mem_insert,mem_erase]
        grind
      rw [Fold.joint,gy,gx,he',card_erase_add_one ha]
      rfl
    have hl : (g.colors x ∪ g.colors y).card < (univ : Finset Ω).card := by
      rw [card_univ]
      apply (card_union_le ..).trans_lt
      rw [g.size,g.size]
      omega
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hl
    obtain ⟨u,hu,mu,eu,_⟩ := hg.trade b
    have uy := mu y (fun w => by have := hd w; omega)
    have ux := eu (fun e => hb (mem_union.mpr (Or.inl e)))
    have hm : u.joint x y = g.joint x y := by rw [Fold.joint,ux,uy]; rfl
    have hj : b ∉ u.colors y := by
      rw [uy]
      exact fun e => hb (mem_union.mpr (Or.inr e))
    obtain ⟨l,hl⟩ := ih hu (fun w => by have := hd w; omega) hj (by omega)
    exact ⟨l,by omega⟩

end FracDenom.Distance
