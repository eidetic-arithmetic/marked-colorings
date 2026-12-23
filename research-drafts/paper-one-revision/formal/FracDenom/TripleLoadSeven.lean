/-
The single extra requirement on seven letters. All four supports have size thirteen.
-/
import FracDenom.TripleLoadExclude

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


structure Seven (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ)
    : Prop extends Load W M F d where
  letters : W.card = 7
  more : ∑ x ∈ W, d x = 1

theorem Seven.four (p : Seven W M F d) : M.card = 4 := by
  have := p.sizes.1; rw [p.letters,p.more] at this; omega

theorem Seven.lower (p : Seven W M F d) (l : i ∈ M) :
    11 + slack W M F d ≤ (F i).card := by
  have k := p.floor l
  norm_num [p.letters,p.more,p.four,Nat.choose] at k
  omega

theorem Seven.lower_two (p : Seven W M F d) (l : i ∈ M) (r : j ∈ M.erase i) :
    24 + slack W M F d ≤ (F i).card + (F j).card := by
  have k := p.below l r
  norm_num [p.letters,p.more,p.four,Nat.choose] at k
  omega

theorem Seven.degree (p : Seven W M F d) (l : x ∈ W) :
    deg M F x = 20 + 10*d x + surplus W M F d x := by
  have k := p.point l
  norm_num [p.letters,p.more,Nat.choose] at k
  omega

theorem Seven.first (p : Seven W M F d) (l : i ∈ M) :
    Top W (F i) ∨ Middle W (F i) := by
  have w := p.letters
  have h := p.lower l
  rcases (p.full i l).classify p.wide with r|r|r|r
  · exact .inl r
  · exact .inr r
  · have := r.total
    have t : (F i).card = 11 := by omega
    have k : High W (M.erase i) F := by
      intro b u
      have := p.lower_two l u
      rcases (p.full b (mem_erase.mp u).2).classify p.wide with g|g|g|g
      · exact g
      · have := g.total; omega
      · have := g.total; omega
      omega
    obtain ⟨z,a,b⟩ := (r.special w t).2.1
    obtain ⟨_,e⟩ := k.one p.wide l a
    rw [b,p.four,w] at e
    have := p.degree a
    have := surplus_le W M F d z
    have := (single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) a).trans p.more.le
    omega
  omega

theorem Seven.rest (p : Seven W M F d) (l : i ∈ M) (t : Middle W (F i))
    (r : j ∈ M.erase i) (s : Middle W (F j)) : High W ((M.erase i).erase j) F := by
  have a := p.total
  have h := p.lower_two l r
  have x := t.total; have y := s.total
  rw [p.letters] at x y
  rw [← add_sum_erase _ _ l,← add_sum_erase _ _ r] at a
  norm_num [p.letters,p.more,Nat.choose] at a
  have v (b) (u : b ∈ (M.erase i).erase j) : (F b).card ≤ 13 := by
    have q := (p.full b (mem_erase.mp (mem_erase.mp u).2).2).bound p.wide
    rwa [p.letters] at q
  have k : ∀ b ∈ (M.erase i).erase j, (F b).card = 13 := by
    refine (sum_eq_sum_iff_of_le v).mp ?_
    rw [sum_const,smul_eq_mul,card_erase_of_mem r,card_erase_of_mem l,p.four]
    omega
  intro b u
  rcases p.first (mem_erase.mp (mem_erase.mp u).2).2 with o|o
  · exact o
  have z := o.total; rw [p.letters,k b u] at z
  omega

theorem Seven.no_pair (p : Seven W M F d) (l : i ∈ M) (t : Middle W (F i))
    (r : j ∈ M.erase i) (s : Middle W (F j)) : False := by
  have a := p.lower_two l r
  have x := t.total; have y := s.total
  have w := p.letters
  obtain ⟨S,k,n,o,_⟩ := t.rare
  obtain ⟨z,m,e⟩ := ordinary k (show ∑ x ∈ W, d x < S.card by rw [p.more,n,w]; decide)
  obtain ⟨_,g⟩ := (p.rest l t r s).two p.wide l r (k m)
  have c := p.degree (k m)
  have := surplus_le W M F d z
  rw [o _ m,p.four,w] at g
  obtain ⟨T,_,_,h,f⟩ := s.rare
  by_cases j' : z ∈ T
  · have := h _ j'; omega
  have := f _ (k m) j'
  omega

theorem Seven.all (p : Seven W M F d) : High W M F := by
  intro i l
  rcases p.first l with t|t
  · exact t
  have a := p.lower l
  have b := t.total
  have w := p.letters
  have g : High W (M.erase i) F := fun j h =>
    (p.first (mem_erase.mp h).2).resolve_right (p.no_pair l t h)
  obtain ⟨E,d',s,_,u⟩ := t.rare
  obtain ⟨z,n,e⟩ := ordinary (show W \ E ⊆ W from sdiff_subset)
    (show (∑ x ∈ W, d x) < (W \ E).card by
      rw [p.more,card_sdiff_of_subset d',s,w]; decide)
  obtain ⟨k,o⟩ := mem_sdiff.mp n
  obtain ⟨_,v⟩ := g.one p.wide l k
  rw [w,p.four] at v
  have := p.degree k
  have := surplus_le W M F d z
  have := u z k o
  omega

end FracDenom.TripleLoad
