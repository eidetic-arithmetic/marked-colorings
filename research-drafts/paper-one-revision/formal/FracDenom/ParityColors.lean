/-
The two names of each pair occupy the two states of the walk.
The spare sector supplies the list of the common neighbor.
-/
import FracDenom.ParityRead

open Finset SimpleGraph
namespace FracDenom.Parity

variable {s j d : ℕ}

abbrev Palette (s d : ℕ) := (Fin s × Bool) ⊕ Fin (s+d)

theorem size (s d : ℕ) : Fintype.card (Palette s d) = 3*s+d := by
  simp [Palette]
  omega

def opposite (f : Fin s → Bool) (a : Fin s) := !(f a)

def choice (d : ℕ) (f : Fin s → Bool) : Fin s ↪ Palette s d :=
  ⟨fun a => Sum.inl (a,f a),fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)⟩

def picks (d : ℕ) (f : Fin s → Bool) := univ.map (choice d f)

def center (s d : ℕ) : Finset (Palette s d) :=
  univ.map (⟨fun a : Fin s => Sum.inr (a.castAdd d),
    fun _ _ h => Fin.ext (congrArg (fun b : Fin (s+d) => b.val) (Sum.inr.inj h))⟩ : Fin s ↪ Palette s d)

@[simp] lemma picks_card (d : ℕ) (f : Fin s → Bool) : (picks d f).card = s := by simp [picks]
@[simp] lemma center_card (s d : ℕ) : (center s d).card = s := by simp [center]

theorem center_away (d : ℕ) (f : Fin s → Bool) : Disjoint (center s d) (picks d f) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  obtain ⟨k,_,h⟩ := mem_map.mp hb
  cases h

theorem paired (d : ℕ) (f h : Fin s → Bool) :
    (picks d (opposite f) ∩ picks d h).card = (univ.filter fun i => f i ≠ h i).card := by
  rw [← card_map (f := choice d h) (s := univ.filter fun i => f i ≠ h i)]
  congr 1
  ext a
  constructor
  · intro ha
    obtain ⟨⟨i,_,hi⟩,⟨k,hk,rfl⟩⟩ :=
      And.intro (mem_map.mp (mem_inter.mp ha).1) (mem_map.mp (mem_inter.mp ha).2)
    have he : (i,opposite f i) = (k,h k) := Sum.inl.inj hi
    obtain rfl : i = k := congrArg Prod.fst he
    exact mem_map.mpr ⟨_,mem_filter.mpr ⟨hk,by
      have := congrArg Prod.snd he
      simp [opposite] at this
      grind⟩,rfl⟩
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    refine mem_inter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,?_⟩,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
    have hh : opposite f i = h i := by
      have hu : f i ≠ h i := (mem_filter.mp hi).2
      unfold opposite
      cases hx : f i <;> cases hy : h i <;> simp [hx,hy] at hu ⊢
    exact congrArg (fun b => (Sum.inl (i,b) : Palette s d)) hh

theorem opposite_away (d : ℕ) (f : Fin s → Bool) : Disjoint (picks d f) (picks d (opposite f)) := by
  rw [disjoint_iff_inter_eq_empty,inter_comm,← card_eq_zero,paired]
  simp

theorem paired_ends (d : ℕ) (p : Choices s j) :
    (picks d (p 0) ∩ picks d (opposite (p (Fin.last j)))).card = ends p := by
  rw [inter_comm,paired]
  exact congrArg card (filter_congr fun i _ => ne_comm)

end FracDenom.Parity
