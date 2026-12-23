/-
The second input of each step is free, and all new switches avoid the first input.
-/
import FracDenom.KeyboardSetting

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}

def Free (e : I → V × V) (b : V) := ∀ p, endpoint e p ≠ b

lemma prior_end (e : I → V × V) (d : a ≠ b) (u v : Face n) (i : I) (z : Bool) :
    endpoint (grow e d u v) (some i,z) = .inl (endpoint e (i,z)) := by
  cases z <;> rfl

lemma separate (f : Free e b) (d : a ≠ b) (h : u ≠ 0) (p : I × Bool) :
    link d n u ≠ Sum.inl (endpoint e p) := by
  intro g
  rcases overlap g with t|t
  · exact h t.1
  exact f p t.2.symm

structure Switch (H : SimpleGraph (Face n)) (u v : Face n) : Prop where
  ne : u ≠ v
  avoid : u ≠ 0
  fresh : v ≠ 0 ∧ v ≠ 1
  absent : ¬ H.Adj u v
  openInput : ¬ H.Adj 0 1

theorem matched (d : a ≠ b) (p : Optional G e) (f : Free e b) (sw : Switch H u v) :
    Optional (graph G d H) (grow e d u v) := by
  have z := (link d n).injective.ne sw.ne
  have h (t : Bool) (i : I) (k : Bool) :
      endpoint (grow e d u v) (none,t) ≠ endpoint (grow e d u v) (some i,k) := by
    rw [prior_end]
    cases t
    · exact separate f d sw.avoid (i,k)
    · exact separate f d sw.fresh.1 (i,k)
  constructor
  · rintro ⟨_|i,t⟩ ⟨_|j,k⟩ g
    · cases t <;> cases k <;> simp [endpoint,grow,z,z.symm] at g ⊢
    · exact (h t j k g).elim
    · exact (h k i t g.symm).elim
    · rw [prior_end,prior_end] at g
      have w : (i,t) = (j,k) := p.independent (Sum.inl.inj g)
      cases w
      rfl
  · rintro (_|i) g
    · exact sw.absent ((at_new (i := v) (j := u) g.symm sw.fresh.1 sw.fresh.2).symm)
    change (graph G d H).Adj (.inl (e i).1) (.inl (e i).2) at g
    rcases choices g with ⟨x,y,k,hx,hy⟩|⟨x,y,k,hx,hy⟩
    · rw [Sum.inl.inj hx,Sum.inl.inj hy] at k
      exact p.absent i k
    rcases overlap hx with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
      rcases overlap hy with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact k.ne rfl
    · exact sw.openInput k
    · exact sw.openInput k.symm
    · exact k.ne rfl

end FracDenom.Keyboard
