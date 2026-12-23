/-
A test for the additive pairs (total value, multiplicity).
It stores both numbers on the three sides of a triangle.
-/
import FracDenom.CoinShear
import FracDenom.WideStep
import FracDenom.RouteDivisor

namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange

abbrev M := AddSubmonoid (ℕ × ℕ)

def jump (S : M) : Rule :=
  ⟨fun b m X A B => ∃ x, (gap A B,x) ∈ S ∧ gap X A = gap X B+x ∧
    (b = true → Mode m X A B)⟩

structure Checks (S : M) (n : ℕ) : Prop where
  plan : Sketch (jump S) n
  le : ∀ t x, (t,x) ∈ S → x ≤ t

variable {S T : M} {n i : ℕ}

theorem Checks.grow (c : Checks S n) (h : n ≤ i) : Checks S i :=
  ⟨Scheme.grow h c.plan,c.le⟩

theorem zero : Checks ⊥ 1 := by
  refine ⟨?_,fun t x e => ?_⟩
  · refine Scheme.edit ?_ (blank.second (t := .low 3) (by decide))
    intro Ω _ _ k m hn hk X A B
    constructor
    · rintro ⟨c,_⟩
      change 3*m ≤ meet A B at c
      have e := copy_value X (Y := A) (Z := B) (by omega)
      refine ⟨0,AddSubmonoid.mem_bot.mpr ?_,by unfold gap; omega,by simp⟩
      exact Prod.ext (show gap A B = 0 by unfold gap; omega) rfl
    rintro ⟨x,h,_,_⟩
    have f : gap A B = 0 := congrArg Prod.fst (AddSubmonoid.mem_bot.mp h)
    have := meet_le A B
    unfold gap at f
    exact ⟨show 3*m = meet A B by omega,trivial⟩
  have p : (t,x) = (0,0) := AddSubmonoid.mem_bot.mp e
  simp only [Prod.mk.injEq] at p
  omega

def single : M := AddSubmonoid.closure {(1,1)}

theorem single_iff {t x : ℕ} : (t,x) ∈ single ↔ t = x := by
  rw [single,AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨n,e⟩
    simp at e
    omega
  rintro rfl
  exact ⟨t,by simp⟩

theorem one : Checks single 148 := by
  refine ⟨?_,fun _ _ e => (single_iff.mp e).ge⟩
  refine Scheme.edit ?_ Wide.path_rule
  intro Ω _ _ k m hn hk X A B
  constructor
  · intro g
    exact ⟨_,single_iff.mpr rfl,g,by simp⟩
  rintro ⟨x,s,e,_⟩
  exact show gap X A = gap X B + gap A B by rwa [single_iff.mp s]

theorem Checks.join (p : Checks S n) (q : Checks T i) :
    Checks (S ⊔ T) (n+i+149) := by
  refine ⟨?_,?_⟩
  · refine Scheme.grow (by omega) (Scheme.edit ?_ (p.plan.node q.plan.turn Wide.path_rule))
    intro Ω _ _ k m hn hk X A B
    constructor
    · rintro ⟨C,⟨x,l,r,_⟩,⟨y,u,v,_⟩,h⟩
      change gap A B = gap A C + gap B C at h
      rw [gap_comm B C] at h
      exact ⟨x+y,AddSubmonoid.mem_sup.mpr ⟨_,l,_,u,Prod.ext h.symm rfl⟩,by omega,by simp⟩
    rintro ⟨z,w,r,e⟩
    obtain ⟨⟨j,x⟩,l,⟨k,y⟩,u,g⟩ := AddSubmonoid.mem_sup.mp w
    simp only [Prod.mk_add_mk,Prod.mk.injEq] at g
    obtain ⟨C,m₁,m₂,a,b,c,d⟩ := (e rfl).split g.1.symm (r.trans (by rw [g.2]))
      (p.le j x l) (q.le k y u)
    exact ⟨C,⟨x,by rwa [a],c,fun _ => m₁⟩,⟨y,by rwa [b],d,fun _ => m₂⟩,
      show gap A B = gap A C + gap B C by rw [gap_comm B C]; omega⟩
  intro t x h
  obtain ⟨⟨j,y⟩,l,⟨k,z⟩,u,g⟩ := AddSubmonoid.mem_sup.mp h
  simp only [Prod.mk_add_mk,Prod.mk.injEq] at g
  exact g.2 ▸ g.1 ▸ Nat.add_le_add (p.le j y l) (q.le k z u)

end FracDenom.Coins
