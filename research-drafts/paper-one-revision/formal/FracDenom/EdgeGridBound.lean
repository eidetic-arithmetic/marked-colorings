/-
A sharp support bound on every subalphabet and every set of rows.
-/
import FracDenom.EdgeGridRows

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {T U : I → Finset (Finset V)}

theorem Free.sparse (p : Free T) (m : 3 < (box T S r).card)
    (h : Cluster (pool (box T S) Y)) (n : r ∈ Y) :
    (box T S r).card ≤ S.card ∧ ∀ s ∈ Y, s ≠ r → (box T S s).card ≤ 2 := by
  have u (s) (hs : s ∈ Y) : box T S s ⊆ pool (box T S) Y :=
    fun _ he => mem_pool.mpr ⟨s,hs,he⟩
  have hm := m.trans_le (card_le_card (u r n))
  obtain ⟨a,q⟩ := (h.star_or_three fun _ he =>
    (mem_powersetCard.mp (pool_in T S Y he)).2).resolve_right hm.not_ge
  obtain ⟨l,e,he,d⟩ := p.letter a
  have hv (s) (hs : s ∈ Y) (g : s ≠ l) : (box T S s).card ≤ 2 :=
    through_cross (box_edge T S s) (a:=a) (fun _ k => q (u s hs k))
      (p.edge he) d fun _ k => p.cross g (box_sub T S s k) he
  have : r = l := by
    by_contra z
    have := hv r n z
    omega
  subst l
  exact ⟨(through_le (a:=a) (box_in T S r) fun _ k => q (u r n k)).trans (Nat.sub_le ..),hv⟩

theorem Free.two_split (p : Free T) (m : 3 < (box T S r).card)
    (n : s ≠ r) (q : Split (box T S s)) :
    (box T S r).card ≤ 4 ∧ ∀ l, l ≠ r → (box T S l).card ≤ 2 := by
  obtain ⟨b,c⟩ := q.bound (box_edge T S r) (box_edge T S s) (p.sub_cross S n.symm)
  exact ⟨b,fun l d => c (by omega) _ (box_edge T S l) (p.sub_cross S d)⟩

theorem Free.large (p : Free T) (d : 3 ≤ S.card) (n : r ∈ Y)
    (m : 3 < (box T S r).card) :
    ((box T S r).card ≤ max 4 S.card ∧ ∀ s ∈ Y, s ≠ r → (box T S s).card ≤ 2) ∨
    (∀ s ∈ Y, s ≠ r → (box T S s).card ≤ 1) := by
  by_cases q : ∃ s ∈ Y, s ≠ r ∧ Split (box T S s)
  · obtain ⟨s,_,g,hs⟩ := q
    obtain ⟨k,l⟩ := p.two_split m g hs
    exact .inl ⟨le_max_of_le_left k,fun i _ => l i⟩
  rcases cluster_or_split (pool (box T S) Y) with h|h
  · obtain ⟨b,c⟩ := p.sparse m h n
    exact .inl ⟨le_max_of_le_right b,c⟩
  have i : Split (box T S r) := by
    obtain ⟨s,hs,ps⟩ := p.split_pool h
    by_cases w : s = r
    · exact w ▸ ps
    exact (q ⟨s,hs,w,ps⟩).elim
  have l (s) (hs : s ∈ Y) (g : s ≠ r) : Cluster (box T S s) :=
    (cluster_or_split _).resolve_right fun x => q ⟨s,hs,g,x⟩
  by_cases k : ∀ s ∈ Y, s ≠ r → (box T S s).card ≤ 1
  · exact .inr k
  push Not at k
  obtain ⟨s,hs,g,hs'⟩ := k
  refine .inl ⟨le_max_of_le_right (cross_le (box_in T S r) (by omega)
    (box_edge T S s) (p.sub_cross S g.symm) (l s hs g) hs'),fun v hv w => ?_⟩
  exact i.cluster (box_edge T S v) (box_edge T S r) (p.sub_cross S w) (l v hv w)

theorem Free.sizes (p : Free T) (d : 3 ≤ S.card) (Y : Finset I) :
    rows (box T S) Y ≤ 3*Y.card ∨
    rows (box T S) Y ≤ max 4 S.card + 2*(Y.card-1) ∨
    ∃ r ∈ Y, rows (box T S) Y ≤ (box T S r).card + (Y.card-1) := by
  by_cases k : ∀ s ∈ Y, (box T S s).card ≤ 3
  · exact .inl (rows_le _ k)
  push Not at k
  obtain ⟨r,hr,m⟩ := k
  rcases p.large d hr m with ⟨b,c⟩|b
  · exact .inr (.inl ((rows_at _ hr c).trans (Nat.add_le_add_right b _)))
  exact .inr (.inr ⟨r,hr,by simpa using rows_at _ hr b⟩)

theorem Free.rectangle (p : Free T) (d : 3 ≤ S.card) (k : 2 ≤ Y.card) :
    rows (box T S) Y ≤ max (3*Y.card) (2*S.card+Y.card-4) := by
  rcases p.sizes d Y with g|g|⟨r,_,g⟩
  · omega
  · omega
  have := p.row_bound (by omega : 2 ≤ S.card) r
  omega

theorem Free.full [Fintype V] [Fintype I] (p : Free T)
    (h : Fintype.card V = 2*Fintype.card I) (k : 3 ≤ Fintype.card I) :
    rows T univ ≤ 5*Fintype.card I-4 := by
  have g := p.rectangle (S:=univ) (by rw [card_univ,h]; omega)
    (Y:=univ) (by rw [card_univ]; omega)
  rw [p.whole,card_univ,card_univ,h] at g
  omega

end FracDenom.EdgeGrid
