/-
A name unused on a ball can be traded for any other name
on the next smaller ball. Adjacencies across the boundary
are protected by the one layer of difference.
-/
import FracDenom.Exchange
import FracDenom.GirthAdd

open Finset SimpleGraph
namespace FracDenom.Distance
open Girth

variable {V Ω : Type} {G : SimpleGraph V} {x y : V} {r s : ℕ}
    {c a : Ω} {f : Fold G Ω s}

def Vacant (f : Fold G Ω s) (x : V) (r : ℕ) (c : Ω) :=
  ∀ v, ¬Far G r v x → c ∉ f.colors v

theorem near (hr : 0 < r) : ¬Far G r x x := fun h => h.ne hr rfl

theorem inward (h : ¬Far G r y x) : ¬Far G (r+1) y x :=
  fun e => h (fun w => (Nat.le_succ _).trans (e w))

theorem step {z : V} (h : ¬Far G r y x) (e : G.Adj y z) :
    ¬Far G (r+1) z x := by
  intro hu
  refine h fun w => ?_
  have := hu (.cons e.symm w)
  rw [Walk.length_cons] at this
  omega

variable [DecidableEq Ω]

theorem Vacant.trade (h : Vacant f x (r+1) c) (a : Ω) :
    ∃ g : Fold G Ω s, Vacant g x r a ∧
      (∀ v, Far G r v x → g.colors v = f.colors v) ∧
      (a ∉ f.colors x → g.colors x = f.colors x) ∧
      (0 < r → a ∈ f.colors x → g.colors x = insert c ((f.colors x).erase a)) := by
  classical
  let F v := if ¬Far G r v x ∧ a ∈ f.colors v then insert c ((f.colors v).erase a)
    else f.colors v
  have hs (v) : (F v).card = s := by
    unfold F
    split
    · rename_i e
      rw [Fold.exchange_size e.2 (h _ (inward e.1)),f.size]
    exact f.size _
  have hf {v b} (hb : b ∈ F v) : b ∈ f.colors v ∨
      (b = c ∧ a ∈ f.colors v ∧ ¬Far G r v x) := by
    unfold F at hb
    split at hb
    · rename_i e
      rcases mem_insert.mp hb with e'|he
      · exact Or.inr ⟨e',e.2,e.1⟩
      exact Or.inl (mem_of_mem_erase he)
    exact Or.inl hb
  have hd : ∀ ⦃v w⦄, G.Adj v w → Disjoint (F v) (F w) := by
    intro v w e
    apply Finset.disjoint_left.mpr
    intro b hb he
    rcases hf hb with hv|⟨rfl,hv,hn⟩ <;> rcases hf he with hw|⟨hw',hw,hn'⟩
    · exact Finset.disjoint_left.mp (f.separate e) hv hw
    · exact h _ (step hn' e.symm) (hw' ▸ hv)
    · exact h _ (step hn e) hw
    exact Finset.disjoint_left.mp (f.separate e) hv hw
  refine ⟨⟨F,hs,hd⟩,?_,?_,?_,?_⟩
  · intro v hv
    change a ∉ F v
    have := h v (inward hv)
    by_cases he : a ∈ f.colors v
    · have hne : a ≠ c := fun e => this (e ▸ he)
      simp [F,hv,he,hne]
    simp [F,he]
  · intro v he
    exact ite_eq_right (fun e => e.1 he)
  · exact fun he => ite_eq_right (fun e => he e.2)
  exact fun hr he => ite_eq_left ⟨near hr,he⟩

end FracDenom.Distance
