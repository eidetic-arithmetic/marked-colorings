/-
Appending a switch, for each possible subset of old and new edges.
-/
import FracDenom.KeyboardActions
import FracDenom.KeyboardRanges
import FracDenom.DiagramSwitches

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}

def grow (e : I → V × V) (d : a ≠ b) (u v : Face n) : Option I → Plus V n × Plus V n
  | none => (link d n u,link d n v)
  | some i => (.inl (e i).1,.inl (e i).2)

theorem select_old (e : I → V × V) (d : a ≠ b) (u v : Face n) (T : Finset I) :
    select (graph G d H) (grow e d u v) (T.map Function.Embedding.some) =
      graph (select G e T) d H := by
  apply le_antisymm
  · rintro p t (g|⟨i,hi,k⟩)
    · rcases choices g with ⟨_,_,h,rfl,rfl⟩|⟨_,_,h,rfl,rfl⟩
      · exact from_left _ _ (.inl h)
      exact from_right _ _ h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change (edge (Sum.inl (e j).1) (Sum.inl (e j).2)).Adj p t at k
    rcases (edge_adj ..).mp k with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,z⟩
    · exact from_left _ _ (.inr ⟨j,hj,(edge_adj ..).mpr
        ⟨.inl ⟨rfl,rfl⟩,fun g => z (congrArg Sum.inl g)⟩⟩)
    · exact from_left _ _ (.inr ⟨j,hj,(edge_adj ..).mpr
        ⟨.inr ⟨rfl,rfl⟩,fun g => z (congrArg Sum.inl g)⟩⟩)
  intro p t g
  rcases choices g with ⟨_,_,h,rfl,rfl⟩|⟨_,_,h,rfl,rfl⟩
  · rcases h with h|⟨j,hj,k⟩
    · exact .inl (from_left _ _ h)
    refine .inr ⟨some j,mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
    rcases (edge_adj ..).mp k with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,z⟩
    · exact (edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,Sum.inl_injective.ne z⟩
    · exact (edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,Sum.inl_injective.ne z⟩
  exact .inl (from_right _ _ h)

def pack (T : Finset I) (i : Bool) : Finset (Option I) :=
  if i then T.insertNone else T.map Function.Embedding.some

theorem unpack (U : Finset (Option I)) : ∃ T i, U = pack T i := by
  classical
  by_cases h : none ∈ U
  · exact ⟨U.eraseNone,true,by simp [pack,insertNone_eraseNone,h]⟩
  · exact ⟨U.eraseNone,false,by simp [pack,map_some_eraseNone,h]⟩

theorem select_grow (e : I → V × V) (d : a ≠ b) (g : u ≠ v) (T : Finset I) (i : Bool) :
    select (graph G d H) (grow e d u v) (pack T i) =
      graph (select G e T) d (flip H u v i) := by
  classical
  cases i
  · exact select_old e d u v T
  have h : pack T true = insert none (T.map Function.Embedding.some) := by
    ext k
    cases k <;> simp [pack]
  rw [h,select_insert,select_old]
  exact (plus_edge _ _ _ g).symm

theorem select_all [Fintype I] (e : I → V × V) (d : a ≠ b) (g : u ≠ v) :
    select (graph G d H) (grow e d u v) univ =
      graph (select G e univ) d (H ⊔ edge u v) := by
  rw [show (univ : Finset (Option I)) = pack univ true by
    ext k; cases k <;> simp [pack]]
  exact select_grow e d g univ true

end FracDenom.Keyboard
