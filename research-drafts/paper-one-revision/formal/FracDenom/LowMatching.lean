/-
Read a single matching in all the boundary tables, with no
finite support assumption and only room for two disjoint lists.
-/
import FracDenom.LowSeveral

open SimpleGraph Finset
namespace FracDenom.Low
open Diagram Interpolation

variable {V I J : Type} {n s k g d : ℕ} {G : SimpleGraph V} {a : Sites I J → V}
    {f : ℕ → ℕ} {R : Policy f I J}

structure Implements (G : SimpleGraph V) (a : Sites I J → V) (g d : ℕ)
    (f : ℕ → ℕ) (R : Policy f I J) : Prop where
  base : Frame G a (g+1) d
  optional : Optional G (keys a)
  geometry : ∀ A, Frame (Diagram.select G (keys a) A) (a ∘ Sum.inl) (g+1) (d+1)
  answer : ∀ A, Answer (Diagram.select G (keys a) A) (a ∘ Sum.inl) f (R A)

def Program (f : ℕ → ℕ) (R : Policy f I J) :=
  ∃ d C B : ℕ, 0 < C ∧ 2 ≤ B ∧ ∀ N ≥ C,
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : Sites I J → V),
      Fintype.card V = N ∧ Implements G a (Nat.log B (N/C)) d f R

def Decreasing (R : Policy f I J) :=
  ∀ ⦃A B⦄, A ⊆ B → ∀ s X, R B s X → R A s X

variable [Fintype J]

theorem decode (A : Finset J) (X : I → Palette n s) (hn : 2*s ≤ n) :
    ∃ Y : Sites I J → Palette n s, Y ∘ Sum.inl = X ∧ A ⊆ decoded Y ∧
      (0 < s → decoded Y = A) := by
  classical
  obtain ⟨U⟩ := palette_nonempty (show s ≤ n by omega)
  obtain ⟨W,hw,_⟩ := nearby hn (near_self U)
  let Y : Sites I J → Palette n s := Sum.elim X fun p => if p.1 ∈ A ∧ p.2 then W else U
  have h : A ⊆ decoded Y := by
    intro j hj
    simpa [Interpolation.read,Y,hj] using hw.symm
  refine ⟨Y,rfl,h,fun hs => Subset.antisymm ?_ h⟩
  intro j hj
  by_contra he
  have ht : Disjoint U.val U.val := by simpa [Y,he] using Interpolation.read.mp hj
  obtain ⟨x,hx⟩ := card_pos.mp (hs.trans_eq U.property.symm)
  exact disjoint_left.mp ht hx hx

theorem Answer.selected (h : Answer G a f (table R)) (ha : Function.Injective a)
    (hb : Scale f k) (hr : Decreasing R) (hz : ∀ A X, R A 0 X) (A : Finset J) :
    Answer (Diagram.select G (keys a) A) (a ∘ Sum.inl) f (R A) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s X
    rw [read_supported ha]
    constructor
    · rintro ⟨Y,hy,rfl,hh⟩
      exact hr hh s _ ((h.budget ..).mp hy)
    intro he
    obtain ⟨Y,hy,hA,hd⟩ := decode A X (hb.room s)
    refine ⟨Y,(h.budget ..).mpr ?_,hy,hA⟩
    rcases eq_zero_or_pos s with rfl|hs
    · exact hz _ _
    rwa [table,hd hs,hy]
  · intro s n hn X
    obtain ⟨Y,hy,hA,_⟩ := decode A X ((hb.room s).trans hn.le)
    exact (read_supported ha ..).mpr ⟨Y,h.extra hn Y,hy,hA⟩
  rintro s n ⟨Ω,i,he,⟨u⟩⟩
  exact h.floor ⟨Ω,i,he,⟨u.pull id (fun _ _ e => Or.inl e)⟩⟩

theorem run [Fintype I] (h : Scale f k) (hu : Offers f (table R))
    (hr : Decreasing R) (hz : ∀ A X, R A 0 X) : Program f R := by
  obtain ⟨d,C,B,hc,hb,u⟩ := hu.every h
  have hc' : 0 < C*B := Nat.mul_pos hc (by omega)
  refine ⟨d,C*B,B,hc',hb,fun N hN => ?_⟩
  let g := Nat.log B (N/(C*B))
  have hN' : C*B^(g+1) ≤ N := by
    rw [pow_succ',← mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self B (Nat.div_pos hN hc').ne')).trans
      (Nat.mul_div_le N _)
  obtain ⟨V,i,G,a,hV,hg,r⟩ := u _ _ hN'
  exact ⟨V,i,G,a,hV,hg,hg.optional (by omega),hg.selected,r.selected hg.inject h hr hz⟩

end FracDenom.Low
