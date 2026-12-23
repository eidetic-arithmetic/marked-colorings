/-
Arithmetic on the three distances of a triangle. In a valid
extension, true specifies extra range conditions. At false the
equations are necessary without any restrictions on the lists.
-/
import FracDenom.FanMatch
import FracDenom.FanEqui

namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

abbrev Spec := Bool → ℕ → ℕ → ℕ → ℕ → Prop
def read (f : Spec) : Rule :=
  ⟨fun c m X A B => f c m (gap X A) (gap X B) (gap A B)⟩
def Test (f : Spec) (n : ℕ) := Sketch (read f) n

variable {f g : Spec} {n i : ℕ}

theorem Test.grow (h : Test f n) (e : n ≤ i) : Test f i := Scheme.grow e h

theorem Test.edit (h : Test f n) (a : ∀ m l r t, f false m l r t → g false m l r t)
    (b : ∀ m l r t, g true m l r t → f true m l r t) : Test g n := by
  refine Scheme.edit ?_ h
  intro Ω _ _ k m _ _ X A B
  exact ⟨a _ _ _ _,b _ _ _ _⟩

def turn (f : Spec) : Spec := fun c m l r t => f c m r l t
def swap (f : Spec) : Spec := fun c m l r t => f c m l t r

theorem Test.turn (h : Test f n) : Test (Fan.turn f) n := by
  refine Scheme.edit ?_ (Scheme.turn h)
  intro Ω _ _ k m _ _ X A B
  simp only [read,Rule.turn,Fan.turn,gap_comm B A,imp_self,and_self]

theorem Test.swap (h : Test f n) : Test (Fan.swap f) n := by
  refine Scheme.edit ?_ (Scheme.swap h)
  intro Ω _ _ k m _ _ X A B
  simp only [read,Rule.swap,Fan.swap,gap_comm A X,imp_self,and_self]

def plus (b : Bool) (f : Spec) : Spec :=
  fun c m l r t => f c m l r (t+r) ∧
    (c = true → zone b m r ∧ t ≤ l ∧ r+t ≤ 3*m ∧ 2*r+l+t ≤ 8*m)

def minus (b : Bool) (f : Spec) : Spec :=
  fun c m l r t => ∃ u, t = u+r ∧ f c m l r u ∧
    (c = true → zone b m r ∧ r ≤ t ∧ l ≤ t ∧ 2*r ≤ t+l)

theorem Test.plus (p : Test f n) (b : Bool) : Test (Fan.plus b f) (n+805) := by
  refine Scheme.edit ?_ (Scheme.node p (equi_rule b) Wide.path_rule.turn)
  intro Ω _ _ k m hn hk X A B
  constructor
  · rintro ⟨W,h,⟨u,v,_⟩,e⟩
    change gap A W = gap A B + gap W B at e
    rw [gap_comm W B,← v] at e
    change f false m (gap X A) (gap X W) (gap A W) at h
    rw [← u,e] at h
    exact ⟨h,by simp⟩
  rintro ⟨h,e⟩
  obtain ⟨z,s,t,a⟩ := e rfl
  obtain ⟨W,u,v,g⟩ := lengthen hn hk X B A (by rwa [gap_comm B A])
    (by rw [gap_comm B A]; omega) (by rwa [gap_comm B A])
  rw [gap_comm B A] at g
  refine ⟨W,?_,⟨u.symm,v.symm,fun _ => z⟩,show gap A W = gap A B + gap W B by
    rw [gap_comm W B,g]⟩
  change f true m (gap X A) (gap X W) (gap A W)
  rwa [g,u,v]

theorem Test.minus (p : Test f n) (b : Bool) : Test (Fan.minus b f) (n+805) := by
  refine Scheme.edit ?_ (Scheme.node p (equi_rule b) Wide.path_rule)
  intro Ω _ _ k m hn hk X A B
  constructor
  · rintro ⟨W,h,⟨u,v,_⟩,e⟩
    change gap A B = gap A W + gap B W at e
    change f false m (gap X A) (gap X W) (gap A W) at h
    exact ⟨gap A W,by rwa [v],by rwa [u],by simp⟩
  rintro ⟨t,w,h,e⟩
  obtain ⟨z,i,j,a⟩ := e rfl
  obtain ⟨W,u,v,g⟩ := shorten X B A (by rwa [gap_comm B A])
    (by rwa [gap_comm B A]) (by rwa [gap_comm B A])
  rw [gap_comm B A] at g
  refine ⟨W,?_,⟨u.symm,v.symm,fun _ => z⟩,show gap A B = gap A W + gap B W by omega⟩
  change f true m (gap X A) (gap X W) (gap A W)
  rwa [u,show gap A W = t by omega]

end FracDenom.Fan
