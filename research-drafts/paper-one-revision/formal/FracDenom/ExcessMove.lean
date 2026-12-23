/-
Eliminate one vertex, keeping exact extension for all prescribed
values on the remaining vertices. The links can include loops.
-/
import FracDenom.ExcessLink

open SimpleGraph Finset
namespace FracDenom.Excess
open Ladder

variable {A V : Type} [DecidableEq V] {R : A → A → Prop} {G : SimpleGraph V}
    {v : V} {S : Finset V} {E E' : Finset (Link V)} {l r : Link V}
    {X Y : V → A}

def hits (v : V) (l : Link V) := l.x = v ∨ l.y = v
def loopAt (v : V) (l : Link V) := l.x = v ∧ l.y = v
instance (v : V) (l : Link V) : Decidable (hits v l) := by unfold hits; infer_instance
instance (v : V) (l : Link V) : Decidable (loopAt v l) := by unfold loopAt; infer_instance

def away (v : V) (E : Finset (Link V)) := E.filter (fun l => ¬ hits v l)
def atV (v : V) (E : Finset (Link V)) := E.filter (hits v)
def load (v : V) (E : Finset (Link V)) := (atV v E).card + (E.filter (loopAt v)).card
def other (v : V) (l : Link V) := if l.x = v then l.y else l.x
def pair (v : V) (l r : Link V) : Link V :=
  ⟨other v l,other v r,l.len+r.len⟩

theorem partition (v : V) (E : Finset (Link V)) :
    (atV v E).card + (Excess.away v E).card = E.card := by
  simp only [atV,away,card_filter,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ E, (1 : ℕ) := sum_congr rfl fun i _ => by by_cases h : hits v i <;> simp [h]
    _ = _ := by simp

theorem Within.away (h : Within S E) (v : V) : Within (S.erase v) (Excess.away v E) := by
  intro l hl
  obtain ⟨he,hn⟩ := mem_filter.mp hl
  obtain ⟨hx,hy⟩ := h _ he
  exact ⟨mem_erase.mpr ⟨fun e => hn (.inl e),hx⟩,mem_erase.mpr ⟨fun e => hn (.inr e),hy⟩⟩

theorem Within.other (h : Within S E) (hl : l ∈ atV v E) (hn : ¬loopAt v l) :
    Excess.other v l ∈ S.erase v := by
  obtain ⟨he,hh⟩ := mem_filter.mp hl
  obtain ⟨hx,hy⟩ := h l he
  unfold Excess.other
  split
  · exact mem_erase.mpr ⟨fun e => hn ⟨by assumption,e⟩,hy⟩
  exact mem_erase.mpr ⟨by assumption,hx⟩

theorem Good.away (h : Good R E X) (v : V) : Good R (Excess.away v E) X :=
  fun _ he => h _ (mem_filter.mp he).1

theorem Good.update (h : Good R (Excess.away v E) X) (a : A) :
    Good R (Excess.away v E) (Function.update X v a) := by
  intro l hl
  have hn := (mem_filter.mp hl).2
  rw [Function.update_of_ne (show l.x ≠ v from fun e => hn (.inl e)),
    Function.update_of_ne (show l.y ≠ v from fun e => hn (.inr e))]
  exact h l hl

theorem Good.assemble (ha : Good R (Excess.away v E) X)
    (ht : ∀ l ∈ atV v E, Trip R l.len (X l.x) (X l.y)) : Good R E X := by
  intro l hl
  by_cases h : hits v l
  · exact ht l (mem_filter.mpr ⟨hl,h⟩)
  exact ha l (mem_filter.mpr ⟨hl,h⟩)

theorem trip_at (hs : ∀ x y, R x y → R y x) (hl : l ∈ atV v E) :
    Trip R l.len (X l.x) (X l.y) ↔ Trip R l.len (X (other v l)) (X v) := by
  have ht := (mem_filter.mp hl).2
  by_cases e : l.x = v
  · rw [show other v l = l.y from ite_eq_left e,e]
    exact ⟨backwards hs,backwards hs⟩
  rw [show other v l = l.x from ite_eq_right e,show l.y = v from ht.resolve_left e]

theorem Represents.eliminate (h : Represents G S E) {v : V}
    (he : ∀ (A : Type) (R : A → A → Prop), (∀ x y, R x y → R y x) → (∀ x, ∃ y, R x y) →
      ∀ X, Good R E' X ↔ ∃ a, Good R E (Function.update X v a)) :
    Represents G (S.erase v) E' := by
  intro A R hs ht X
  rw [he A R hs ht]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨Y,hY,hx⟩ := (h A R hs ht _).mp ha
    refine ⟨Y,hY,fun i hi => ?_⟩
    obtain ⟨hn,hi'⟩ := mem_erase.mp hi
    rw [hx _ hi',Function.update_of_ne hn]
  · rintro ⟨Y,hy,hx⟩
    refine ⟨Y v,(h A R hs ht _).mpr ⟨Y,hy,?_⟩⟩
    intro i hi
    by_cases e : i = v
    · simp [e]
    rw [Function.update_of_ne e,hx i (mem_erase.mpr ⟨e,hi⟩)]

theorem Good.erase_update {a : A} (h : Good R E (Function.update X v a)) :
    Good R (Excess.away v E) X := by
  have hh := (h.away v).update (X v)
  simpa using hh

theorem Represents.leaf (h : Represents G S E) (hw : Within S E)
    (he : atV v E = {l}) (hn : ¬loopAt v l) :
    Represents G (S.erase v) (Excess.away v E) := by
  have hl : l ∈ atV v E := by simp [he]
  have hne := (mem_erase.mp (hw.other hl hn)).1
  apply h.eliminate
  intro A R hs ht X
  constructor
  · intro ha
    obtain ⟨a,hp⟩ := walk_to ht (X (other v l)) l.len
    refine ⟨a,(ha.update a).assemble ?_⟩
    intro i hi
    obtain rfl := mem_singleton.mp (he ▸ hi : i ∈ ({l} : Finset _))
    rw [trip_at hs hl,Function.update_self,Function.update_of_ne hne]
    exact hp
  exact fun ⟨_,h'⟩ => h'.erase_update

theorem Represents.join (h : Represents G S E) (hw : Within S E)
    (he : atV v E = {l,r}) (hn : ¬loopAt v l) (hm : ¬loopAt v r) :
    Represents G (S.erase v) (insert (pair v l r) (Excess.away v E)) := by
  have hl : l ∈ atV v E := by simp [he]
  have hr : r ∈ atV v E := by simp [he]
  have hnl := (mem_erase.mp (hw.other hl hn)).1
  have hnr := (mem_erase.mp (hw.other hr hm)).1
  apply h.eliminate
  intro A R hs ht X
  constructor
  · intro ha
    have hh : Good R (Excess.away v E) X := fun i hi => ha _ (mem_insert_of_mem hi)
    obtain ⟨a,h₁,h₂⟩ := cut (j := l.len) (k := r.len) (ha _ (mem_insert_self ..))
    refine ⟨a,(hh.update a).assemble ?_⟩
    intro i hi
    rw [he,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [trip_at hs hl,Function.update_self,Function.update_of_ne hnl]
      exact h₁
    rw [trip_at hs hr,Function.update_self,Function.update_of_ne hnr]
    exact backwards hs h₂
  · rintro ⟨a,ha⟩ i hi
    rcases mem_insert.mp hi with rfl|hi
    · have h₁ := (trip_at hs hl).mp (ha _ (mem_filter.mp hl).1)
      have h₂ := (trip_at hs hr).mp (ha _ (mem_filter.mp hr).1)
      rw [Function.update_self,Function.update_of_ne hnl] at h₁
      rw [Function.update_self,Function.update_of_ne hnr] at h₂
      exact h₁.append (backwards hs h₂)
    exact ha.erase_update _ hi

end FracDenom.Excess
