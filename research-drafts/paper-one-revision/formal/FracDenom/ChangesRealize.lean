/-
One unmarked price for a whole set of possible boundary
schedules. Every intermediate count attains the pointwise
lower bound, at every positive fold and at zero.
-/
import FracDenom.ChangesSchedule

open SimpleGraph Finset
namespace FracDenom.Changes
open Swing

variable {V Ω : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    {p s z : ℕ} {a b f : ℕ → ℕ}

def ordinary (p s : ℕ) := commonPrice p s + 3*s

def table (p : ℕ) (a b : ℕ → ℕ) (s z : ℕ) := ordinary p s + penalty a b s z

theorem combine (hf : Price f) (ha : Price (fun s => f s + a s))
    (hb : Price (fun s => f s + b s)) :
    Cost (fun s z => f s + 3*s + penalty a b s z) := by
  obtain ⟨W,i,H,u,v,hc,hd,h⟩ := (Cost.free.add hf).paste ((two.add ha).paste (three.add hb))
  refine ⟨_,i,H,u,v,hc,hd,?_⟩
  intro s z n
  rw [h]
  dsimp only [penalty]
  omega

structure Exact (p : ℕ) (a b : ℕ → ℕ) (G : SimpleGraph V) (x y : V) : Prop where
  schedule : Schedule p a b
  connected : G.Connected
  distinct : x ≠ y
  law : Law G x y (table p a b)

theorem Schedule.build (h : Schedule p a b) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V), Exact p a b G x y := by
  obtain ⟨V,i,G,x,y,hc,hd,he⟩ := combine (shared h.pos) h.first.price h.second.price
  exact ⟨_,i,_,_,_,h,hc,hd,he⟩

omit [Fintype V] in
theorem Exact.named (h : Exact p a b G x y) [Fintype Ω] [DecidableEq Ω] {A B : Finset Ω}
    (ha : A.card = s) (hb : B.card = s) :
    PairSets G x y s A B ↔ ordinary p s + penalty a b s (A ∩ B).card ≤ Fintype.card Ω :=
  h.law.named ha hb

theorem Exact.price (h : Exact p a b G x y) (s : ℕ) : foldPrice G s = ordinary p s := by
  classical
  have hs := h.schedule.cap s
  have he : table p a b s (a s) = ordinary p s := by
    unfold table penalty
    omega
  apply le_antisymm
  · obtain ⟨A,i,_,u,hn,_⟩ := (h.law s (a s) (ordinary p s)).mpr ⟨by omega,he.le⟩
    exact HasFold.bound ⟨A,i,hn,⟨u⟩⟩
  obtain ⟨A,i,hn,⟨u⟩⟩ := foldPrice.has G s
  have hr := ((h.law s (u.joint x y) _).mp ⟨_,i,inferInstance,u,hn,fun _ => rfl⟩).2
  exact (Nat.le_add_right ..).trans hr

theorem Exact.intervals (h : Exact p a b G x y) (s z : ℕ) :
    pairCount G x y s (foldPrice G s) z ↔ a s ≤ z ∧ z+b s ≤ s := by
  rw [h.price,h.law]
  unfold table penalty
  omega

theorem Exact.pair (h : Exact p a b G x y) : Pair G x y a b := by
  refine ⟨h.distinct,h.law.missing,fun s => ?_,fun s => ?_⟩
  · rw [h.law.edge h.distinct,h.price]
    have := h.schedule.cap s
    unfold table penalty
    omega
  have := h.schedule.cap s
  apply eq_of_forall_ge_iff
  intro n
  rw [foldPrice.le,← identified h.distinct h.law.missing,h.law,h.price]
  unfold table penalty
  omega

def Possible (a b : ℕ → ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V), Pair G x y a b

def Uniform (a b : ℕ → ℕ) :=
  ∃ p, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V), Exact p a b G x y

theorem Possible.uniform (h : Possible a b) : Uniform a b := by
  classical
  obtain ⟨V,i,G,x,y,he⟩ := h
  obtain ⟨p,hp⟩ := he.schedule
  exact ⟨p,hp.build⟩

theorem classify : Possible a b ↔ ∃ p, Schedule p a b := by
  constructor
  · intro h
    obtain ⟨p,V,_,_,_,_,he⟩ := h.uniform
    exact ⟨p,he.schedule⟩
  · rintro ⟨p,h⟩
    obtain ⟨V,i,G,x,y,he⟩ := h.build
    exact ⟨_,i,_,_,_,he.pair⟩

end FracDenom.Changes
