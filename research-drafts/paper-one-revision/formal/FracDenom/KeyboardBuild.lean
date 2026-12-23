/-
Composition of the geometry, the exact allowance set, and the matching.
-/
import FracDenom.KeyboardBounds

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed
variable {P Q : Ends} {N k : ℕ}

def Safe (P : Ends) (u v x : Face n) :=
  (x = 0 → P.clean = true) ∧ u ≠ x ∧ v ≠ x

structure Instruction (H : SimpleGraph (Face n)) (u v x y : Face n) (P Q : Ends)
    (f : Bool → ℕ → ℕ) : Prop where
  positive : 0 < n
  switch : Switch H u v
  lower : Survives (H ⊔ edge 0 1)
  upper : Layout (H ⊔ edge u v) x y P Q
  free : Safe P u v y
  first : Q.clean = true → Safe P u v x
  rows : Acts H u v x y f

structure Panel [Fintype V] [Fintype I] (G : SimpleGraph V) (a b : V) (e : I → V × V)
    (P : Ends) (S : ℕ → Prop) : Prop where
  ne : a ≠ b
  optional : Optional G e
  first : P.clean = true → Free e a
  second : Free e b
  order : 3 ≤ Fintype.card V
  triangle : ∃ t, TriangleAt G t
  lower : Survives G
  upper : Upper (select G e univ) a b P
  rows : Presents G a b e S

def Built (N k : ℕ) (P : Ends) (S : ℕ → Prop) :=
  ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (G : SimpleGraph V)
    (a b : V) (e : I → V × V), Fintype.card V = N ∧ Fintype.card I = k ∧ Panel G a b e P S

variable [Fintype V] [Fintype I]

lemma release (p : Panel G a b e P S) (h : Safe P u v x) :
    Free (grow e p.ne u v) (link p.ne n x) := by
  rintro ⟨_|j,i⟩
  · cases i
    · exact (link p.ne n).injective.ne h.2.1
    · exact (link p.ne n).injective.ne h.2.2
  rw [prior_end]
  intro r
  rcases overlap r.symm with ⟨z,t⟩|⟨_,t⟩
  · exact p.first (h.1 z) _ t.symm
  · exact p.second _ t.symm

theorem attach (p : Panel G a b e P S) (w : Instruction H u v x y P Q f) :
    Panel (graph G p.ne H) (link p.ne n x) (link p.ne n y) (grow e p.ne u v)
      Q (Next S f) := by
  refine ⟨(link p.ne n).injective.ne w.upper.ne,matched _ p.optional p.second w.switch,
    fun h => release p (w.first h),release p w.free,p.order.trans ?_,?_,
    Seam.survives p.lower p.order p.ne w.lower w.positive,?_,
    apply_step p.ne p.rows w.switch.ne w.rows⟩
  · rw [Fintype.card_sum]; exact Nat.le_add_right ..
  · obtain ⟨i,j,t,z,h,g⟩ := p.triangle
    exact ⟨.inl i,.inl j,.inl t,from_left _ _ z,from_left _ _ h,from_left _ _ g⟩
  rw [select_all _ _ w.switch.ne]
  exact upper_step p.upper p.ne w.upper

theorem append (p : Built N k P S) (w : Instruction H u v x y P Q f) :
    Built (N+n) (k+1) Q (Next S f) := by
  obtain ⟨V,I,l,m,G,a,b,e,rfl,rfl,p⟩ := p
  exact ⟨Plus V n,Option I,inferInstance,inferInstance,_,_,_,_,
    by rw [Fintype.card_sum,Fintype.card_fin],Fintype.card_option,attach p w⟩

theorem relax_input (p : Built N k ready S) : Built N k used S := by
  obtain ⟨V,I,l,m,G,a,b,e,g,h,p⟩ := p
  have w := p.upper
  exact ⟨V,I,l,m,G,a,b,e,g,h,p.ne,p.optional,by simp [used],p.second,p.order,
    p.triangle,p.lower,⟨w.missing,w.degree,w.first.trans (by decide),w.second,w.plane,
    w.width,w.path⟩,p.rows⟩

end FracDenom.Keyboard
