/-
Combining the three independent extensions. Later fillings fix every
point that was already present, including earlier symbol choices.
-/
import FracDenom.BalanceLoad

noncomputable section
namespace FracDenom.Balance

variable {scl : ℕ}
open Excess

def Agrees {T : Type} (B : Board) (F G : Point → T) := ∀ p ∈ B.pts, G p = F p

structure Acts (scl : ℕ) (B : Board) (E : Tasks) (x y z : Point) (P : Rule) : Prop where
  read : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = (8*scl)*m → k = (3*scl)*m → ∀ F : Point → State Ω k,
    Reads E false m F → P.holds false m (F x) (F y) (F z)
  fill : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = (8*scl)*m → k = (3*scl)*m → ∀ F : Point → State Ω k,
    P.holds true m (F x) (F y) (F z) →
    ∃ G, Reads E true m G ∧ Agrees B F G

structure Place (scl : ℕ) (P : Rule) (n i j k : ℕ) : Prop where
  run :
    ∀ {B : Board} {x y z : Point} {f : Face x y z}, Open B f →
      ∃ C E, Built scl B C E n ∧ Inside f B C ∧ Allow B E x y z i j k ∧ Acts scl B E x y z P

variable {B C D G H : Board} {x y z w : Point} {E F L : Tasks}
    {P Q R : Rule} {i j k a b c d e g l u v n : ℕ} {f : Face x y z}

theorem Agrees.combine {T : Type} {U V W : Point → T} (h : Agrees B U V) (g : Agrees C V W)
    (hc : B.Inc C) : Agrees B U W := fun _ hp => (g _ (hc.subset hp)).trans (h _ hp)

theorem Agrees.reads {Ω : Type} [DecidableEq Ω] {k m : ℕ} {U V : Point → State Ω k}
    (h : Agrees B U V) (g : Reads E true m U) (he : Fits scl B E) : Reads E true m V :=
  g.congr fun r hr => ⟨h _ (he.mem r hr).1,h _ (he.mem r hr).2⟩

theorem Acts.attach (ho : Open B f) (t : Added B C f)
    (g₁ : Built scl C D E l) (g₂ : Built scl D G F u)
    (h₁ : Acts scl C E x y (center x y z) P)
    (h₂ : Acts scl D F x z (center x y z) Q)
    (h₃ : Acts scl G L y z (center x y z) R) :
    Acts scl B (star x y z (center x y z) ++ E ++ F ++ L) x y z (node P Q R) := by
  constructor
  · intro Ω _ _ k m hn hk A h
    rw [reads_append,reads_append,reads_append] at h
    exact ⟨_,h₁.read hn hk _ h.1.1.2,h₂.read hn hk _ h.1.2,h₃.read hn hk _ h.2⟩
  intro Ω _ _ k m hn hk A h
  obtain ⟨W,p,q,r⟩ := h
  let w := center x y z
  let U := Function.update A w W
  have he : Agrees B A U := fun i hi => Function.update_of_ne
    (show i ≠ w from fun e => ho.fresh (show w ∈ B.pts from e ▸ hi)) _ _
  have hw : U w = W := Function.update_self ..
  have hw' : w ∈ C.pts := by rw [t.eq]; simp [w]
  have hu : P.holds true m (U x) (U y) (U w) := by
    rw [he _ ho.left,he _ ho.mid,hw]; exact p
  obtain ⟨V,hv,uv⟩ := h₁.fill hn hk U hu
  have av := he.combine uv t.inc
  have ev : V w = W := (uv _ hw').trans hw
  have hq : Q.holds true m (V x) (V z) (V w) := by
    rw [av _ ho.left,av _ ho.right,ev]; exact q
  obtain ⟨T,ht,vt⟩ := h₂.fill hn hk V hq
  have at' := av.combine vt (t.inc.trans g₁.inc)
  have et : T w = W := (vt _ (g₁.inc.subset hw')).trans ev
  have hr : R.holds true m (T y) (T z) (T w) := by
    rw [at' _ ho.mid,at' _ ho.right,et]; exact r
  obtain ⟨J,hj,tj⟩ := h₃.fill hn hk T hr
  refine ⟨J,?_,at'.combine tj (t.inc.trans (g₁.inc.trans g₂.inc))⟩
  rw [reads_append,reads_append,reads_append]
  refine ⟨⟨⟨?_,(vt.combine tj g₂.inc).reads hv g₁.fits⟩,tj.reads ht g₂.fits⟩,hj⟩
  simp [Reads,star,Request.check]

theorem Place.node (h : Place scl P l i j k) (h' : Place scl Q u a b c) (h'' : Place scl R v d e g)
    (lim : k+c+g+3 ≤ 15) :
    Place scl (Balance.node P Q R) (1+l+u+v) (1+i+a) (1+j+d) (1+b+e) := by
  constructor
  intro B x y z f ho
  obtain ⟨C,t⟩ := ho.add
  obtain ⟨D,E,h₁,e₁,a₁,f₁⟩ := h.run t.one
  have o₂ := e₁.other h₁.inc t.two (fun _ => f.disjoint₁₂)
  have o₃ := e₁.other h₁.inc t.three (fun _ => f.disjoint₁₃)
  obtain ⟨G,F,h₂,e₂,a₂,f₂⟩ := h'.run o₂
  obtain ⟨H,L,h₃,e₃,a₃,f₃⟩ := h''.run (e₂.other h₂.inc o₃ (fun _ => f.disjoint₂₃))
  refine ⟨_,_,((t.star.next h₁).next h₂).next h₃,?_,
    Allow.attach ho t h₁ h₂ h₃ a₁ a₂ a₃ lim,Acts.attach ho t h₁ h₂ f₁ f₂ f₃⟩
  intro p hp
  rcases e₃ hp with a|a
  · rcases e₂ a with b|b
    · exact (e₁ b).elim (fun u => t.inside u) (fun u => .inr (f.child_inner u))
    exact .inr (f.turn_inner.mp (f.turn.child_inner b))
  exact .inr (f.swap_inner.mp (f.swap.turn_inner.mp (f.swap.turn.child_inner a)))

end FracDenom.Balance
