/-
Two independent edges on four distinct vertices. Closing the
first removes one marked test. Closing the other then changes
the price at exactly that fold.
-/
import FracDenom.SoloFill
import FracDenom.GuardTail
import FracDenom.ScaleArithmetic

open Finset SimpleGraph
namespace FracDenom.Solo
open Branch
open Guard (aux target Runs)

variable {X V : Type} [Fintype V] [DecidableEq V] {L : Book X} {b : X}
    {P : Panel (Alphabet X) V} {q d g : ℕ}

structure Edits (G H : SimpleGraph V) (x y u v : V) (q d g : ℕ) : Prop where
  odd : q%2 = 1
  distinct : u ≠ v
  separate : x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v
  missing : ¬ G.Adj u v
  change : H = G ⊔ edge u v
  first : Runs G x y (Table q false) 1 d g
  second : Runs H x y (Table q true) 1 d g

theorem Timer.run (h : Timer L b q) (hp : P.Realizes (RuleAt L b) d g) (c : Bool) :
    Runs (P.graph (insert (aux 1) (Closed X c)))
      (P.left (target true)) (P.right (target true)) (Table q c) 1 d g := by
  have hne : (target true : Alphabet X) ≠ aux 1 := by simp [target,aux]
  refine ⟨hp.apart _,fun e => ?_,hp.connected _,?_,?_,hp.lower _,?_,?_⟩
  · have := (hp.marked _ _).mp e
    cases c <;> simp [Closed,target,aux] at this
  · rw [← hp.toggle]; exact hp.degree _
  · rw [← hp.toggle]; exact hp.wide _
  · intro s z
    constructor
    · rintro ⟨Ω,i,j,f,hn,hf⟩
      obtain ⟨σ,hσ,hz,he⟩ := hp.sound hn f
      have heq : (univ.filter fun i => σ i (target true) = true).card = z :=
        (he.read (target true)).symm.trans (hf ())
      rw [← heq]
      exact h.read c σ hσ hz
    · intro ha
      obtain ⟨σ,hσ,hz,rfl⟩ := h.full ha
      obtain ⟨f,hf⟩ := hp.complete σ hσ hz
      exact ⟨_,inferInstance,inferInstance,f,by simp [mul_comm],fun _ => hf.read _⟩
  · intro s hs hu z hz
    obtain rfl : s = 1 := by omega
    obtain ⟨σ,hσ,ha,hb,hc⟩ := unit L b c hz
    rw [← hc]
    exact hp.spare_on _ _ hne σ hσ ha hb

theorem Timer.edits (h : Timer L b q) (hp : P.Realizes (RuleAt L b) d g) :
    Edits (P.graph (insert (aux 1) (Closed X false))) (P.graph (insert (aux 1) (Closed X true)))
      (P.left (target true)) (P.right (target true))
      (P.left (target false)) (P.right (target false)) q d g := by
  have hv : (target true : Alphabet X) ≠ target false := by simp [target]
  refine ⟨h.odd,hp.apart _,⟨hp.left_injective.ne hv,hp.separate _ _,
    (hp.separate _ _).symm,hp.injective.ne hv⟩,?_,?_,h.run hp _,h.run hp _⟩
  · rw [hp.marked]; simp [Closed,target,aux]
  · rw [← hp.toggle]
    have he : insert (aux 1) (Closed X true) =
        insert (target false) (insert (aux 1) (Closed X false)) := by
      ext; simp [Closed,or_comm]
    rw [he]

variable {G H : SimpleGraph V} {x y u v : V}

theorem Edits.more (h : Edits G H x y u v q d g) (m : ℕ) :
    Edits (tail G x m) (tail H x m) (old V m x) (old V m y) (old V m u) (old V m v) q (d+2) g := by
  have hd := (old V m).injective
  obtain ⟨i,j,k,l⟩ := h.separate
  refine ⟨h.odd,hd.ne h.distinct,⟨hd.ne i,hd.ne j,hd.ne k,hd.ne l⟩,fun e =>
    h.missing (Girth.left_adj e),?_,h.first.more m,h.second.more m⟩
  rw [h.change,tail,tail,Series.graph,Series.graph,map_sup_edge _ _ h.distinct,sup_right_comm]
  rfl

end FracDenom.Solo
