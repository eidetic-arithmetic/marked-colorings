/-
The support shapes for two layers and the case of two special letters.
-/
import FracDenom.EdgeGridSeats

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}

def Ball (U : I → Finset (Finset V)) (a b : V) (r : I) :=
  ∀ ⦃s e⦄, e ∈ U s → Meet e {a,b} ∧ (s ≠ r → e = {a,b})

def Tip (U : I → Finset (Finset V)) (a b d : V) (r : I) :=
  ∀ ⦃s e⦄, e ∈ U s → (d ∈ e ∨ e = {a,b}) ∧ (s ≠ r → e = {a,d} ∨ e = {b,d})

structure Twins (P : V → ℕ) (R : I → ℕ) (M : Finset Ω) (T : Ω → I → Finset (Finset V))
    (a b : V) (i : Ω → I) : Prop where
  ne : a ≠ b
  zero : zeros P = {a,b}
  small : ∀ v, P v ≤ 1
  many : 2 ≤ M.card
  assign : ∀ r, (group M i r).card + R r = 1
  balls : ∀ o ∈ M, Ball (T o) a b (i o)

structure Triple (P : V → ℕ) (R : I → ℕ) (M : Finset Ω) (T : Ω → I → Finset (Finset V))
    (a b d : V) (r : I) (u₁ u₂ : Ω) : Prop where
  ab : a ≠ b
  ad : a ≠ d
  bd : b ≠ d
  zero : zeros P = {a,b,d}
  small : ∀ v, P v ≤ 1
  row : ∀ s, R s = if s = r then 0 else 1
  ne : u₁ ≠ u₂
  names : M = {u₁,u₂}
  ball : Ball (T u₁) a b r
  tip : Tip (T u₂) a b d r

omit [Fintype I] in
theorem Twins.swap (p : Twins P R M T a b i) : Twins P R M T b a i :=
  ⟨p.ne.symm,p.zero.trans (pair_comm ..),p.small,p.many,p.assign,
    fun o ho _ _ k => by rw [pair_comm]; exact p.balls o ho k⟩

omit [Fintype I] in
theorem Triple.swap (p : Triple P R M T a b d r u₁ u₂) : Triple P R M T b a d r u₁ u₂ := by
  refine ⟨p.ab.symm,p.bd,p.ad,?_,p.small,p.row,p.ne,p.names,?_,?_⟩
  · rw [p.zero,insert_comm]
  · intro s e k
    rw [pair_comm]
    exact p.ball k
  intro s e k
  rw [pair_comm b a,or_comm (a:=e = {b,d})]
  exact p.tip k

theorem Cover.twins (p : Cover 2 P R M T) (z : (zeros P).card = 2)
    (m : M.card = (zeros R).card) : ∃ a b i, Twins P R M T a b i := by
  obtain ⟨a,b,n,k⟩ := card_eq_two.mp z
  obtain ⟨i,f,g⟩ := p.assign m
  have e : {a,b} ∈ pairs (zeros P) := mem_powersetCard.mpr ⟨k.ge,card_pair n⟩
  obtain ⟨r,h⟩ := p.zr
  have l := p.zero_edge e (mem_zeros.mpr h)
  refine ⟨a,b,i,n,k,p.binary.1,l.trans (card_filter_le ..),f,fun o ho s e he => ?_⟩
  exact (p.free o ho).force_pair (mem_filter.mp (g o ho (by simp [k] : a ∈ zeros P))).2
    (mem_filter.mp (g o ho (by simp [k] : b ∈ zeros P))).2 n he

end FracDenom.EdgeGrid
