/-
The ordinary eight-letter cover gives a split with a unique color on each mixed triple.
-/
import FracDenom.OpenPathsBlocks

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}


def OneSide (M : Finset I) (F : I → Finset (Finset V)) (S T : Finset V) (i : I) : Prop :=
  ∀ ⦃e⦄, e ∈ pairs S → ∀ ⦃z⦄, z ∈ T → ∀ ⦃j⦄, j ∈ M → insert z e ∈ F j → j = i

def TwoSides (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) : Prop :=
  ∃ S ∈ tri W, ∃ T ∈ tri W, Disjoint S T ∧ ∃ i ∈ M, ∃ j ∈ M, i ≠ j ∧
    OneSide M F S T i ∧ OneSide M F T S j

theorem Allocation.mixed (p : Allocation W M F E B' G) (m : G.card = M.card*3)
    (q : Four W G S) (k : e ∈ pairs S) (u : z ∉ S)
    (j' : j ∈ M) (g : insert z e ∈ F j) : e ∈ B' j := by
  have h (f : Finset V) (l : f ∈ B' j) (n : f ⊆ insert z e) : e ∈ B' j :=
    q.only_pair p.base k u (p.edge j' l) n ▸ l
  rcases p.top m j' with ⟨T,t,a⟩|⟨x,T,t,a⟩
  · obtain ⟨f,r,s⟩ := t.rule g
    exact h f (by rwa [a]) s
  rcases t.rule g with r|⟨b,y,v,d⟩
  · obtain ⟨y,i⟩ := card_pos.mp (by rw [size k]; decide : 0 < e.card)
    have w := p.edge j'
    rw [a] at w
    have j : y ∈ T := r ▸ mem_insert_of_mem i
    exact (u ((q.from_center w j (down k i)).2 (r ▸ mem_insert_self ..))).elim
  exact h {x,y} (by rw [a]; exact ray d _) (by simp [insert_subset_iff,b,v])

theorem Allocation.one {P Q : Finset V} (p : Allocation W M F E B' G) (m : G.card = M.card*3)
    (q : Four W G S) (k : P ⊆ S) (u : Disjoint S Q)
    (j' : i ∈ M) (b : B' i = pairs P) : OneSide M F P Q i := by
  intro e he z hz j h g
  have v : e ∈ pairs S := mem_powersetCard.mpr ⟨(down he).trans k,size he⟩
  exact p.only h j' (p.mixed m q v (disjoint_right.mp u hz) h g) (by rwa [b])

theorem Cover.eight (p : Cover W M F) (w : W.card = 8) : TwoSides W M F := by
  obtain ⟨E,B',G,r⟩ := p.assign
  obtain ⟨S,T,a,b,d,m⟩ := r.blocks w
  obtain ⟨i,h,P,l,f⟩ := r.majority a m
  obtain ⟨j,k,Q,v,g⟩ := r.majority b m
  have s := Disjoint.mono (down l) (down v) d
  refine ⟨P,mem_powersetCard.mpr ⟨(down l).trans a.block,size l⟩,
    Q,mem_powersetCard.mpr ⟨(down v).trans b.block,size v⟩,s,i,h,j,k,?_,
    r.one m a (down l) (Disjoint.mono_right (down v) d) h f,
    r.one m b (down v) (Disjoint.mono_right (down l) d.symm) k g⟩
  rintro rfl
  obtain ⟨e,y⟩ := card_pos.mp (by rw [card_three (size l)]; decide : 0 < (pairs P).card)
  have z : e ∈ pairs Q := by rwa [← g,f]
  obtain ⟨x,t⟩ := card_pos.mp (by rw [size y]; decide : 0 < e.card)
  exact disjoint_left.mp s (down y t) (down z t)

end FracDenom.OpenPaths
