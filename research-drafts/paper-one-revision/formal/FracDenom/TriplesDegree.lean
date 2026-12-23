/-
Pair degrees and the four parts in the absence of a transversal.
-/
import FracDenom.TriplesCross

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


def Peak (W : Finset V) (A : Finset (Finset V)) (n : ℕ) : Prop :=
  ∀ ⦃e⦄, e ∈ pairs W → (above A e).card ≤ n

def Deep (W : Finset V) (A : Finset (Finset V)) : Prop :=
  ∀ ⦃e⦄, e ∈ pairs W → ∃ f ∈ A, Disjoint e f

theorem above_in (p : Family W A) (g : e ∈ pairs W) :
    above A e ⊆ (W \ e).image (fun x => insert x e) := by
  intro f k
  obtain ⟨h,l⟩ := above_iff.mp k
  obtain ⟨x,hx,n,a⟩ := pair_third (size (p.sub h)) (size g) l
  exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨down (p.sub h) hx,n⟩,a.symm⟩

theorem full_above (g : e ∈ pairs W) :
    (above (tri W) e).card = W.card-2 := by
  have d : above (tri W) e = (W \ e).image (fun x => insert x e) := by
    refine Subset.antisymm ?_ ?_
    · intro f k
      obtain ⟨h,l⟩ := above_iff.mp k
      obtain ⟨x,hx,n,a⟩ := pair_third (size h) (size g) l
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨down h hx,n⟩,a.symm⟩
    intro f k
    obtain ⟨x,hx,rfl⟩ := mem_image.mp k
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact above_iff.mpr ⟨tri_add g a b,subset_insert ..⟩
  rw [d,card_image_of_injOn,card_sdiff_of_subset (down g),size g]
  intro a ha b hb u
  have n := (mem_sdiff.mp ha).2
  exact (mem_insert.mp ((show insert a e = insert b e from u) ▸ mem_insert_self a e)).resolve_right n

theorem Full.above_card (p : Full W A) (g : e ∈ pairs W) (h : Hits A e) :
    (above A e).card = W.card-2 := by
  suffices above A e = above (tri W) e by rw [this,full_above g]
  ext f
  simp only [above_iff]
  exact ⟨fun ⟨i,u⟩ => ⟨p.sub i,u⟩,fun ⟨i,u⟩ => ⟨p.include_pair h i u,u⟩⟩

theorem Family.compare (p : Family W A) (g : e ∈ pairs W)
    (h : f ∈ away A e) : above A e ⊆ f.image (fun x => insert x e) := by
  obtain ⟨u,d⟩ := away_iff.mp h
  intro r t
  obtain ⟨v,w⟩ := above_iff.mp t
  obtain ⟨x,_,_,rfl⟩ := pair_third (size (p.sub v)) (size g) w
  obtain ⟨a,l,k⟩ := p.meet v u
  have z : a = x := (mem_insert.mp l).resolve_right fun n => disjoint_left.mp d n k
  exact mem_image.mpr ⟨a,k,by rw [z]⟩

theorem Deep.peak (d : Deep W A) (p : Family W A) : Peak W A 3 := by
  intro e g
  obtain ⟨f,u,v⟩ := d g
  exact (card_le_card (p.compare g (away_iff.mpr ⟨u,v⟩))).trans
    (card_image_le.trans (size (p.sub u)).le)

theorem Family.off_eq (p : Family W A) (g : e ∈ pairs W)
    (b : (above A e).card = 3) (h : f ∈ away A e) (m : S ∈ away A e) : f = S := by
  have r : above A e ⊆ (f ∩ S).image (fun x => insert x e) := by
    intro t i
    obtain ⟨u,k⟩ := above_iff.mp i
    obtain ⟨x,_,n,rfl⟩ := pair_third (size (p.sub u)) (size g) k
    have w {T : Finset V} (l : T ∈ away A e) : x ∈ T := by
      obtain ⟨z,c,v⟩ := p.meet u (away_iff.mp l).1
      have : z = x := (mem_insert.mp c).resolve_right fun z' =>
        disjoint_left.mp (away_iff.mp l).2 z' v
      exact this ▸ v
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨w h,w m⟩,rfl⟩
  have a := (card_le_card r).trans card_image_le
  have z := size (p.sub (away_iff.mp h).1)
  have l := size (p.sub (away_iff.mp m).1)
  exact (eq_of_subset_of_card_le inter_subset_left (by omega : f.card ≤ (f ∩ S).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

theorem Peak.off_two (d : Peak W A 2) (p : Family W A) (g : e ∈ pairs W)
    (b : (above A e).card = 2) : (away A e).card ≤ 2 := by
  obtain ⟨f,S,n,b'⟩ := card_eq_two.mp b
  have a := above_in p g
  rw [b'] at a
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (a (mem_insert_self ..))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (a (mem_insert_of_mem (mem_singleton_self _)))
  have t : x ≠ y := by rintro rfl; exact n rfl
  refine (card_le_card ?_).trans
    (d (in_pair (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 t))
  intro r h
  obtain ⟨l,w⟩ := away_iff.mp h
  have k (v : V) (q : insert v e ∈ above A e) : v ∈ r := by
    obtain ⟨u,a,i⟩ := p.meet (above_iff.mp q).1 l
    exact ((mem_insert.mp a).resolve_right fun c => disjoint_left.mp w c i) ▸ i
  exact above_iff.mpr ⟨l,insert_subset (k x (by simp [b']))
    (singleton_subset_iff.mpr (k y (by simp [b'])))⟩

end FracDenom.Triples
