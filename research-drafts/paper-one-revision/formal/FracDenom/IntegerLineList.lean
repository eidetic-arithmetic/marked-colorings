/-
Tight budgets generate the additive part of the one-spare implication rule.
-/
import FracDenom.PentagonImplication
import FracDenom.ProductStack
import FracDenom.ProductConnect
import FracDenom.MedianFactor
import FracDenom.FlagsLower

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}

structure Bounds (c : ℕ) (H : Finset (ℕ × ℕ)) : Prop where
  high : 3 ≤ c
  pos : ∀ x ∈ H, 0 < x.1
  floor : ∀ x ∈ H, c*x.1 ≤ x.2

def tight (c : ℕ) (H : Finset (ℕ × ℕ)) := H.filter fun x => x.2 = c*x.1

def sums (c : ℕ) (H : Finset (ℕ × ℕ)) : AddSubmonoid ℕ :=
  AddSubmonoid.closure {s | (s,c*s) ∈ H}

theorem sums_le (M : AddSubmonoid ℕ) (h : ∀ s, (s,c*s) ∈ H → s ∈ M) : sums c H ≤ M :=
  AddSubmonoid.closure_le.mpr fun s hs => h s hs

theorem sums_mono (hj : J ⊆ H) : sums c J ≤ sums c H :=
  sums_le _ fun _ hs => AddSubmonoid.subset_closure (hj hs)

theorem stack (wh : ∀ x ∈ H, HasFold G x.1 x.2) (h : u ∈ sums c H) : HasFold G u (c*u) := by
  let M : AddSubmonoid ℕ := {
    carrier := {s | HasFold G s (c*s)}
    zero_mem' := HasFold.zero G _
    add_mem' := by
      intro a b ha hb
      change HasFold G a (c*a) at ha
      change HasFold G b (c*b) at hb
      change HasFold G (a+b) (c*(a+b))
      rw [mul_add]
      exact ha.add hb }
  exact sums_le M (fun _ hx => wh _ hx) h

theorem append (hs : s ≤ t) (he : (s,c*s+1) ∈ H) (hm : t-s ∈ sums c H) :
    Entails H t (c*t+1) := by
  intro V _ G wh
  have h := (stack wh hm).add (show HasFold G s (c*s+1) from wh _ he)
  rwa [Nat.sub_add_cancel hs,← add_assoc,← mul_add,Nat.sub_add_cancel hs] at h

theorem Bounds.ratio (h : Bounds c H) : Ratio c 1 :=
  ⟨Nat.one_pos,by have := h.high; omega,Nat.coprime_one_right _⟩

theorem Bounds.restrict (h : Bounds c H) (e : J ⊆ H) : Bounds c J :=
  ⟨h.high,fun _ hx => h.pos _ (e hx),fun _ hx => h.floor _ (e hx)⟩

def layer (h : Bounds c H) (i : H) : Layer c 1 :=
  ⟨i.val.2,i.val.1,h.pos _ i.property,by rw [one_mul]; exact h.floor _ i.property⟩

end FracDenom.IntegerLine
