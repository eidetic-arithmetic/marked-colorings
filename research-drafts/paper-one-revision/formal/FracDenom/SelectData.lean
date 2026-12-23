/-
Local data for rounding many lists back to one list. Every letter
at either end forbids at most r letters at the other end. We use
finite alphabets, with vertex lists implemented by restrictions.
-/
import FracDenom.GirthHost
import FracDenom.GirthConnected

open Finset SimpleGraph
namespace FracDenom.Selection
open Girth

variable {V Ω : Type} {r n m p : ℕ} {R : SimpleGraph V}
    {H : SimpleGraph (Point V n)}

structure Conflict (V Ω : Type) (r : ℕ) where
  ban : V → V → Ω → Finset Ω
  rev : ∀ {x y a b}, b ∈ ban x y a → a ∈ ban y x b
  width : ∀ x y a, (ban x y a).card ≤ r

variable (C : Conflict V Ω r)

def Compatible (R : SimpleGraph V) (f : V → Finset Ω) :=
  ∀ ⦃x y⦄, R.Adj x y → ∀ ⦃a⦄, a ∈ f x → ∀ ⦃b⦄, b ∈ f y → b ∉ C.ban x y a

def Upstairs (H : SimpleGraph (Point V n)) (f : Point V n → Finset Ω) :=
  ∀ ⦃x y⦄, H.Adj x y → ∀ ⦃a⦄, a ∈ f x → ∀ ⦃b⦄, b ∈ f y → b ∉ C.ban x.1 y.1 a

theorem copy (h : Links R p H) {f : V → Finset Ω} (hc : Compatible C R f) :
    Upstairs C H (fun x => f x.1) :=
  fun _ _ e _ ha _ hb => hc (h.projects e) ha hb

structure Counts (C : Conflict V Ω r) (R : SimpleGraph V) (n m : ℕ) where
  a : V → Ω → ℕ
  bound : ∀ v c, a v c ≤ n
  gap : ∀ ⦃v w⦄, R.Adj v w → ∀ ⦃c b⦄, b ∈ C.ban v w c →
    0 < a v c → n ≤ m*a w b → m*a v c < n-a w b

variable [DecidableEq Ω]

def fiber (f : Point V n → Finset Ω) (v : V) (c : Ω) :=
  univ.filter fun i => c ∈ f (v,i)

@[simp] theorem mem_fiber {f : Point V n → Finset Ω} {v : V} {c : Ω} {i : Fin n} :
    i ∈ fiber f v c ↔ c ∈ f (v,i) := by simp [fiber]

def read (h : Links R p H) {f : Point V n → Finset Ω} (hf : Upstairs C H f) :
    Counts C R n (2*p) where
  a v c := (fiber f v c).card
  bound v c := (card_le_univ _).trans_eq (Fintype.card_fin n)
  gap := by
    intro v w he c b hb hp hd
    by_contra! hn
    obtain ⟨i,hi,j,hj,hij⟩ := h.hit he _ _ hp hd hn
    exact hf hij (mem_fiber.mp hi) (mem_fiber.mp hj) hb

theorem fiber_sum [Fintype Ω] (f : Point V n → Finset Ω) (v : V) :
    ∑ c, (fiber f v c).card = ∑ i, (f (v,i)).card := by
  have hs (c) : (fiber f v c).card = ∑ i : Fin n, if c ∈ f (v,i) then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole,Nat.cast_id,show univ.filter (fun c => c ∈ f (v,i)) = f (v,i)
    from by ext; simp]

end FracDenom.Selection
