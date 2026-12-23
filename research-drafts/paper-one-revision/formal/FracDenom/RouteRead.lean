/-
Read a multiple as a distance to the last list. The two
inequalities have a common equality case on the named lists.
-/
import FracDenom.RouteDigit

open Finset
namespace FracDenom.Exchange
open Excess Halves Balance Petal Rounded

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m q a t : ℕ}
    {X Y Z : State Ω k}

def atLeast (q : ℕ) := node (factor false q) (side₂₃ (.high 1) idle) idle

def atMost (q : ℕ) := via cover (via (factor true q) lift)

theorem atLeast_rule (hq : 0 < q) (h : q ≤ 2^t) :
    Sketch (atLeast q) (25+122*t) :=
  ((binary false hq h).node (blank.second (by decide)) blank).grow (by omega)

theorem atMost_rule (hq : 0 < q) (h : q ≤ 2^t) :
    Sketch (atMost q) (41+122*t) :=
  (cover_rule.via (plus_rule (binary true hq h))).grow (by omega)

omit [Fintype Ω] in
theorem atLeast_le (hk : k = 3*m) (ha : a ≤ m) (e : meet X Z = m+a)
    (g : (atLeast q).holds false m X Z Y) : q*a ≤ gap X Y := by
  obtain ⟨U,h,⟨f,_⟩,_⟩ := g
  have u : m+q*a ≤ meet X U := h a ha e.ge
  change meet Y U ≤ 1*m at f
  have r := Dyad.triangle Y X U
  rw [meet_comm Y X] at r
  unfold gap
  omega

theorem atMost_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (ha : a ≤ m) (e : meet X Z = m+a)
    (g : (atMost q).holds false m X Z Y) : gap X Y ≤ q*a := by
  obtain ⟨V,h,p,_⟩ := g
  have v := cover_le hn hk h
  obtain ⟨W,w,t⟩ := plus_le hn hk p
  have u : 2*m-q*a ≤ meet X W := w a ha (by change 2*m-a ≤ _; omega)
  unfold gap
  omega

theorem spread (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (g : gap X Y ≤ m) : ∃ U, meet X U = m+gap X Y ∧ meet Y U = m := by
  have a : m ≤ (X.val ∩ Y.val).card := by unfold gap meet at g; omega
  obtain ⟨P,hp,ep⟩ := exists_subset_card_eq a
  have b := card_sdiff_add_card_eq_card (subset_univ (X.val ∪ Y.val))
  rw [card_univ] at b
  have u := card_union_add_card_inter X.val Y.val
  rw [X.property,Y.property] at u
  obtain ⟨S,hs,es⟩ := exists_subset_card_eq
    (show 2*m-gap X Y ≤ (univ \ (X.val ∪ Y.val)).card by omega)
  have h : Parts X.val Y.val P (X.val \ Y.val) ∅ S :=
    ⟨hp,Subset.refl _,empty_subset _,fun _ t => (mem_sdiff.mp (hs t)).2⟩
  obtain ⟨c,x,y,_⟩ := h.tally
  rw [gap_count,ep,card_empty,es] at c
  let U : State Ω k := ⟨pack P (X.val \ Y.val) ∅ S,by omega⟩
  refine ⟨U,(meet_comm _ _).trans (x.trans ?_),(meet_comm _ _).trans (y.trans ?_)⟩
  · rw [ep,gap_count]
  rw [ep,card_empty,add_zero]

theorem atLeast_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (ha : a ≤ m) (e : meet X Z = m+a) (f : gap X Y = q*a) (h : q*a ≤ m) :
    (atLeast q).holds true m X Z Y := by
  obtain ⟨U,u,v⟩ := spread hn hk (f.trans_le h)
  rw [f] at u
  exact ⟨U,⟨a,ha,h,e,u⟩,⟨show meet Y U = 1*m by omega,trivial⟩,trivial⟩

theorem atMost_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (ha : a ≤ m) (e : meet X Z = m+a) (f : gap X Y = q*a) (h : q*a ≤ m) :
    (atMost q).holds true m X Z Y := by
  obtain ⟨V,c,v⟩ := fill_cover hn hk X Z (by omega)
  have u := meet_le X Y
  unfold gap at f
  refine ⟨V,c,plus_fill (u := 2*m-q*a) hn hk (by omega) ?_ Y (by omega),trivial⟩
  intro W w
  exact ⟨a,ha,h,show meet X V = 2*m-a by omega,w⟩

end FracDenom.Exchange
