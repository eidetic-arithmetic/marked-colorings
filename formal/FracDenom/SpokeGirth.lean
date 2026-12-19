/-
All cycles have at least the length of a spoke triangle
or of three rim paths.
-/
import FracDenom.SpokeGraph
import FracDenom.RoadGirth

open SimpleGraph
namespace FracDenom.Spokes
open Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {m b : ℕ}

def width (m b : ℕ) := min (4*m+2*b+1) (6*b+3)

def out (m b : ℕ) (x : V) : Option V → ℕ
  | none => 2*b+1+2*m
  | some v => if v = x then 0 else 2*b+1

theorem radial (hm : 0 < m) (i : V) :
    (roads G m b).Certificate (width m b) (.inl i) (out m b i) := by
  constructor
  · rw [spoke hm];simp [roads,out,width];omega
  rintro (j|e) hn
  · have h : j ≠ i := fun he => hn (by rw [he])
    rw [spoke hm];simp [roads,out,h];omega
  rw [rim];simp only [roads,Sum.elim_inr,out];split_ifs <;> omega

def cross (x y : V) (a : ℕ) : Option V → ℕ
  | none => a
  | some v => if v = x then 0 else if v = y then 2*a else a

theorem cross_bound (x y u v : V) (a : ℕ) (h : s(x,y) ≠ s(u,v)) :
    cross x y a (some v) ≤ cross x y a (some u)+a := by
  have hn := mt Sym2.eq_iff.mpr h
  simp only [cross]
  split_ifs <;> first | omega | grind

theorem tangential (hm : 0 < m) (e : G.edgeSet) :
    (roads G m b).Certificate (width m b) (.inr e)
      (cross (Stretch.left e) (Stretch.right e) (min (2*m) (2*b+1))) := by
  constructor
  · rw [rim];simp [roads,cross,(Stretch.edge e).ne.symm,width];omega
  rintro (j|f) hn
  · rw [spoke hm];simp only [roads,Sum.elim_inl,cross];split_ifs <;> omega
  have hh : s(Stretch.left e,Stretch.right e) ≠ s(Stretch.left f,Stretch.right f) := by
    rw [Stretch.pair,Stretch.pair]; exact fun he => hn (congrArg _ (Subtype.ext he.symm))
  rw [rim]
  let a := min (2*m) (2*b+1)
  have ha := cross_bound _ _ _ _ a hh
  have hb := cross_bound _ _ _ _ a (show s(Stretch.left e,Stretch.right e) ≠
      s(Stretch.right f,Stretch.left f) from fun he => hh (he.trans Sym2.eq_swap))
  exact ⟨hb.trans (Nat.add_le_add_left (min_le_right ..) _),
    ha.trans (Nat.add_le_add_left (min_le_right ..) _)⟩

theorem girth (G : SimpleGraph V) (hm : 0 < m) (b : ℕ) :
    (width m b:ℕ∞) ≤ (graph G m b).egirth := by
  apply Roads.girth
  rintro (i|e)
  · exact ⟨_,radial hm i⟩
  exact ⟨_,tangential hm e⟩

end
end FracDenom.Spokes
