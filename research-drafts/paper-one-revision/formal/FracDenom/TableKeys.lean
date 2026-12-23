/-
Optional edges attached at isolated sites. A short walk between
observations could only use the matching, which misses every
observation.
-/
import FracDenom.TableAll
import FracDenom.ParityDegree

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Diagram Girth Paste

abbrev Sites (I J : Type) := I ⊕ (J × Bool)

variable {V I J : Type} {g d : ℕ} {G : SimpleGraph V} {a : Sites I J → V}

def keys (a : Sites I J → V) (j : J) := (a (.inr (j,false)),a (.inr (j,true)))

theorem ends (ha : Function.Injective a) : Function.Injective (endpoint (keys a)) := by
  have he : endpoint (keys a) = a ∘ Sum.inr := by
    funext p
    rcases p with ⟨j,_|_⟩ <;> rfl
  rw [he]
  exact ha.comp Sum.inr_injective

theorem Frame.optional (h : Frame G a g d) (hg : 0 < g) : Optional G (keys a) := by
  refine ⟨ends h.inject,fun j hj => ?_⟩
  have hf := h.far (.inr (j,false)) (.inr (j,true)) (by simp) (.cons hj .nil)
  change g+1 ≤ 1 at hf
  omega

theorem links_map (e : Sites I J ↪ V) (A : Finset J) :
    links (keys e) A = (links (keys (id : Sites I J → _)) A).map e := by
  ext x y
  rw [map_adj]
  constructor
  · rintro ⟨j,hj,h⟩
    rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨.inr (j,false),.inr (j,true),⟨j,hj,(edge_adj ..).mpr
        ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩⟩,rfl,rfl⟩
    exact ⟨.inr (j,true),.inr (j,false),⟨j,hj,(edge_adj ..).mpr
      ⟨Or.inr ⟨rfl,rfl⟩,by simp⟩⟩,rfl,rfl⟩
  rintro ⟨x,y,⟨j,hj,h⟩,rfl,rfl⟩
  refine ⟨j,hj,(edge_adj ..).mpr ⟨?_,e.injective.ne h.ne⟩⟩
  rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  exact Or.inr ⟨rfl,rfl⟩

theorem Frame.selected [Finite V] [Finite I] [Finite J] (h : Frame G a g d) (A : Finset J) :
    Frame (Diagram.select G (keys a) A) (a ∘ Sum.inl) g (d+1) := by
  refine ⟨h.connected.mono le_sup_left,fun x => ?_,?_,?_⟩
  · rw [Diagram.select,neighborSet_sup]
    exact (Set.ncard_union_le ..).trans
      (Nat.add_le_add (h.degree x) (Parity.matching (ends h.inject) A x))
  · let e : Sites I J ↪ V := ⟨a,h.inject⟩
    unfold Diagram.select
    rw [show links (keys a) A = _ from links_map e A]
    apply wide_sup (f := e) h.girth _ h.far
    apply Branch.by_rank _ (fun _ => 0)
    intro x y z hy hz _ _
    exact Set.ncard_le_one_iff_subsingleton.mp
      (Parity.matching (ends (Function.injective_id (α := Sites I J))) A x) hy hz
  · let e : Sites I J ↪ V := ⟨a,h.inject⟩
    unfold Diagram.select
    rw [show links (keys a) A = _ from links_map e A]
    intro i j hij w
    by_contra! hw
    obtain ⟨u,_⟩ := shorten (f := e) (a := .inl i) (b := .inl j) h.far w .nil rfl (by simpa only [Walk.length_nil,zero_add] using hw)
    have hn : Sum.inl (β := J × Bool) i ≠ Sum.inl j := by simpa
    have hi := u.adj_snd (Walk.not_nil_of_ne hn)
    obtain ⟨k,_,hk⟩ := hi
    simpa [keys] using ((edge_adj ..).mp hk).1

end FracDenom.Interpolation
