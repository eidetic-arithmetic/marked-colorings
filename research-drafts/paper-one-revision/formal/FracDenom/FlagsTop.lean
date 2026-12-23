/-
At equal maximum length, comparable signed faces start with the same sign.
-/
import FracDenom.FlagsRun

open Finset SimpleGraph
namespace FracDenom.Flags

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}
variable {b e : Bool} {p q : ℕ → ℕ}

structure Top (X : Finset Letter) (b : Bool) (k : ℕ) (p : ℕ → ℕ) : Prop extends Run X b k p where
  pos : 0 < k
  stop : ∀ e q, ¬ Run X e (k+1) q

theorem Face.top (h : Face n X) (hh : X.Nonempty) : ∃ b k p, Top X b k p := by
  classical
  let U (k) := ∃ b p, Run X b k p
  obtain ⟨x,hx⟩ := hh
  have hn : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (h.range x hx))
  have hu : U 1 := by
    refine ⟨x.2,fun _ => x.1,?_,?_⟩
    · intro i hi
      rw [show i = 0 by omega,dye]
      exact hx
    intro i j hi hj
    omega
  let k := Nat.findGreatest U n
  have hs : ∀ l, k < l → ¬ U l := by
    intro l hl hv
    obtain ⟨b,q,hq⟩ := hv
    exact Nat.findGreatest_is_greatest hl (hq.bound h) ⟨b,q,hq⟩
  have hp : U k := Nat.findGreatest_spec hn hu
  obtain ⟨b,p,hp⟩ := hp
  exact ⟨b,k,p,hp,by_contra fun he => hs 1 (by omega) hu,
    fun e q he => hs (k+1) (by omega) ⟨e,q,he⟩⟩

theorem Top.reverse (h : Top X b k p) : Top (bar X) (!b) k p := by
  refine ⟨h.toRun.reverse,h.pos,?_⟩
  intro e q he
  have hu := he.reverse
  rw [bar_bar] at hu
  exact h.stop _ _ hu

theorem Top.start (h : Top X b k p) (hx : Face n X) (u : Run X e k q) : e = b := by
  by_contra he
  have hh : e = !b := by cases e <;> cases b <;> simp_all
  subst e
  have ha : (p 0,b) ∈ X := h.hit 0 h.pos
  have hb : (q 0,!b) ∈ X := u.hit 0 h.pos
  rcases lt_trichotomy (p 0) (q 0) with hv|hv|hv
  · obtain ⟨r,hr⟩ := u.prepend (m := p 0) (by simpa using ha) hv
    exact h.stop _ _ hr
  · rw [hv] at ha
    exact hx.safe _ ha hb
  obtain ⟨r,hr⟩ := h.toRun.prepend hb hv
  exact h.stop _ _ hr

end FracDenom.Flags
