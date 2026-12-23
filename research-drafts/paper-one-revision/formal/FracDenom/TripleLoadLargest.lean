/-
At least one of the three supports at seven letters has top size.
-/
import FracDenom.TripleLoadPlain

open Finset
namespace FracDenom.TripleLoad

open Triples OpenPaths
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}


theorem Plain.high (p : Plain W M F d) : ∃ i ∈ M, Top W (F i) := by
  by_contra! n
  obtain ⟨a,b,c,r,i,s,m,A,B,k,q⟩ := p.pick n
  have t := p.total'
  rw [m,at_three r i s,A.total,B.total,p.letters,← m] at t
  have u (z : V) :
      deg M F z = freq (F a) z + freq (F b) z + freq (F c) z := by
    unfold deg; rw [m,at_three r i s]
  have v : (F c).card ≤ 12 := by
    rcases q with g|g
    · have := g.total; rw [p.letters] at this; omega
    have := g.total; rw [p.letters] at this; omega
  have upper (z) (l : z ∈ W) : freq (F c) z ≤ 10 := by
    rcases q with g|g
    · have := mid_deg p.letters g l; omega
    have := g.total
    rw [p.letters] at this
    exact ((g.special p.letters (by omega)).1 z l).trans (by decide)
  obtain ⟨S,y,g,h,_⟩ := A.rare
  obtain ⟨T,z,w,f,_⟩ := B.rare
  have d' : Disjoint S T := by
    refine disjoint_left.mpr fun x l j => ?_
    have d := p.degree (y l)
    rw [u,h _ l,f _ j] at d
    have := upper _ (y l)
    omega
  have both := union_subset y z
  have b' : (S ∪ T).card = 4 := by
    rw [card_union_of_disjoint d',g,w,p.letters]
  have e (x : V) (l : x ∈ S ∪ T) (l' : deg M F x = 15) : 3 ∣ freq (F c) x := by
    have ub := upper x (both l)
    rw [u] at l'
    rcases mem_union.mp l with j|j
    · have := mid_deg p.letters B (y j)
      rw [h _ j] at l'
      omega
    have := mid_deg p.letters A (z j)
    rw [f _ j] at l'
    omega
  rcases q with o|o
  · obtain ⟨x,l,y'⟩ := p.low both b' (by omega)
    have := e _ l y'
    have := mid_deg p.letters o (both l)
    omega
  have l := o.total
  rw [p.letters] at l
  have a' := (o.special p.letters (by omega)).2.2
  have y' : S ∪ T ⊆ W.filter (fun x => 3 ∣ freq (F c) x) := by
    intro x hx
    refine mem_filter.mpr ⟨both hx,e x hx ?_⟩
    have := p.degree (both hx)
    have := surplus_le W M F d x
    omega
  have := card_le_card y'
  omega

end FracDenom.TripleLoad
