/-
A common pointwise supremum even after fixing a rate below the maximum.
-/
import FracDenom.LimitsWindow
import FracDenom.SpliceChain

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings


theorem towards (h : LocalPrice f) (n : ¬∃ q, Best f q)
    (w : Extension f (L+1) a b g) :
    ∃ v : ℕ → ℕ → ℕ, Monotone v ∧ ∀ j, Extension f (L+1) a b (v j) ∧
      Splice.Approx g (cut f L) j (v j) := by
  have p : 3 ≤ g 1 := (missed h n Nat.one_pos).trans_le (w.above 1)
  obtain ⟨v,i,e⟩ := Splice.increase w.price p (price ..) (below w)
  refine ⟨v,i,fun j => ⟨⟨(e j).price,w.above.trans (e j).low,fun t ht => ?_,
    rate_of_tail (series w.price) w.rate (e j).low (e j).last⟩,e j⟩⟩
  exact ((e j).high t).trans_eq (entry h ht) |>.antisymm
    ((w.initial t ht).symm.trans_le ((e j).low t))

theorem supremum (h : LocalPrice f) (n : ¬∃ q, Best f q)
    (w : Extension f (L+1) a b g) (u : ℕ → ℕ) :
    cut f L ≤ u ↔ ∀ v, Extension f (L+1) a b v → v ≤ u := by
  refine ⟨fun z v hv => (below hv).trans z,fun z t => ?_⟩
  obtain ⟨v,_,e⟩ := towards h n w
  rw [← (e t).2.initial t le_rfl]
  exact z _ (e t).1 t

theorem improve_fixed (h : LocalPrice f) (n : ¬∃ q, Best f q)
    (w : Extension f (L+1) a b g) (ne : g ≠ cut f L) (M : ℕ) :
    ∃ v, Extension f (L+1) a b v ∧ g < v ∧ Splice.Approx g (cut f L) M v := by
  obtain ⟨i,j⟩ := Splice.witness (lt_of_le_of_ne (below w) ne)
  obtain ⟨v,_,e⟩ := towards h n w
  let l := max M i
  let y := (e l).2
  refine ⟨v l,(e l).1,⟨y.low,fun z => j.not_ge ?_⟩,y.price,y.low,y.high,?_,y.last⟩
  · exact (y.initial i (le_max_right ..)).symm.trans_le (z i)
  exact fun _ hp => y.initial _ (hp.trans (le_max_left ..))

theorem maximal_fixed (h : LocalPrice f) (n : ¬∃ q, Best f q)
    (x : Extension f (L+1) p q (cut f L)) (hb : 0 < b) :
    (∃ g, Extension f (L+1) a b g ∧ ∀ v, Extension f (L+1) a b v → ¬g < v) ↔
      a*q = b*p := by
  constructor
  · rintro ⟨g,w,u⟩
    have e : g = cut f L := by
      by_contra z
      obtain ⟨v,y,k,-⟩ := improve_fixed h n w z 0
      exact u v y k
    subst g
    refine (cap_rate w x).antisymm ?_
    rw [mul_comm b,mul_comm a]
    exact w.rate.compare x.rate.floor
  exact fun k => ⟨_,at_endpoint x hb k,fun _ v e => e.not_ge (below v)⟩

theorem no_minimum (h : LocalPrice f) (n : ¬∃ q, Best f q) (hg : Price g)
    (w : f ≤ g) (L : ℕ) :
    ∃ u, Price u ∧ f ≤ u ∧ u < g ∧ ∀ t ≤ L, u t = f t := by
  obtain ⟨_,_,r⟩ := rate hg
  obtain ⟨_,_,_,e,k⟩ := lower h n w r L
  exact ⟨_,e.price,e.above,k,e.initial⟩

theorem minimal_iff (h : LocalPrice f) :
    (∃ g, Price g ∧ f ≤ g ∧ ∀ u, Price u → f ≤ u → ¬u < g) ↔ Price f := by
  refine ⟨?_,fun w => ⟨f,w,le_rfl,fun _ _ m e => e.not_ge m⟩⟩
  rintro ⟨g,w,e,y⟩
  rw [criterion h]
  by_contra n
  obtain ⟨u,v,k,l,-⟩ := no_minimum h n w e 0
  exact y u v k l

end FracDenom.Limits
