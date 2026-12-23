/-
Two sides share the same exchange, so their integer multipliers
must agree. The third face is available for the remaining tests.
-/
import FracDenom.TwinMove

namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

abbrev M := AddSubmonoid (ℕ × ℕ)

def run (S : M) : Rule :=
  ⟨fun b m X Y T => ∃ x y, (x,y) ∈ S ∧ gap X T = m+x ∧ gap Y T = m+y ∧
    (b = true → Pool m x y X Y T)⟩

variable {S : M} {a b t n : ℕ}

theorem run_empty : Sketch (run ⊥) 4 := by
  have g := (((blank.first (t := .low 2) (by decide)).first (t := .high 2)
    (by decide)).second (t := .low 2) (by decide)).second (t := .high 2) (by decide)
  refine Scheme.edit ?_ g
  intro Ω _ _ k m hn hk X Y T
  constructor
  · rintro ⟨h,g,f,e,_⟩
    change meet Y T ≤ 2*m at h
    change 2*m ≤ meet Y T at g
    change meet X T ≤ 2*m at f
    change 2*m ≤ meet X T at e
    exact ⟨0,0,AddSubmonoid.zero_mem _,by unfold gap; omega,by unfold gap; omega,by simp⟩
  rintro ⟨x,y,u,l,r,_⟩
  have a := meet_le X T
  have b := meet_le Y T
  have e : (x,y) = (0,0) := AddSubmonoid.mem_bot.mp u
  simp only [Prod.mk.injEq] at e
  unfold gap at l r
  exact ⟨show meet Y T = 2*m by omega,show 2*m = meet Y T by omega,
    show meet X T = 2*m by omega,show 2*m = meet X T by omega,trivial⟩

theorem member (x y : ℕ) :
    (x,y) ∈ S ⊔ AddSubmonoid.closure {(a,b)} ↔
    ∃ u v h, (u,v) ∈ S ∧ x = u+a*h ∧ y = v+b*h := by
  rw [AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨⟨u,v⟩,f,w,g,e⟩
    obtain ⟨h,rfl⟩ := AddSubmonoid.mem_closure_singleton.mp g
    refine ⟨u,v,h,f,?_,?_⟩
    · simpa [mul_comm] using (congrArg Prod.fst e.symm)
    simpa [mul_comm] using (congrArg Prod.snd e.symm)
  rintro ⟨u,v,h,f,rfl,rfl⟩
  exact ⟨(u,v),f,h • (a,b),AddSubmonoid.mem_closure_singleton.mpr ⟨h,rfl⟩,
    Prod.ext (by simp [mul_comm]) (by simp [mul_comm])⟩

theorem run_step (p : Sketch (run S) n) (hp : 0 < a+b) (h : a+b ≤ 2^t) :
    Sketch (run (S ⊔ AddSubmonoid.closure {(a,b)})) (n+235+804*t) := by
  have c := p.node (change_rule h (show a ≤ a+b by omega))
    (change_rule h (show b ≤ a+b by omega))
  refine Scheme.grow (by omega) (Scheme.edit ?_ c)
  intro Ω _ _ k m hn hk X Y T
  constructor
  · rintro ⟨U,⟨x,y,u,l,r,_⟩,s,g⟩
    obtain ⟨i,d,f⟩ := change_le hn hk s
    obtain ⟨j,e,v⟩ := change_le hn hk g
    obtain rfl := Nat.eq_of_mul_eq_mul_left hp (d.symm.trans e)
    exact ⟨x+a*i,y+b*i,(member _ _).mpr ⟨x,y,i,u,rfl,rfl⟩,by omega,by omega,by simp⟩
  rintro ⟨x,y,g,_,_,w⟩
  obtain ⟨u,v,i,s,rfl,rfl⟩ := (member _ _).mp g
  obtain ⟨U,f,d⟩ := (w rfl).move hk
  have z := (w rfl).size
  have dh : gap T U = (a+b)*i := by rw [d,add_mul]
  have r : (a+b)*i ≤ m := by rw [add_mul]; omega
  have l := f.left
  have j := f.right
  have e := (w rfl).left
  have y := (w rfl).right
  exact ⟨U,⟨u,v,s,l,j,fun _ => f⟩,
    change_fill hn hk hp (show a ≤ a+b by omega) dh (by omega) r (by omega),
    change_fill hn hk hp (show b ≤ a+b by omega) dh (by omega) r (by omega)⟩

end FracDenom.Twin
