/-
Each square can use its own subpalette of 3s symbols. Thus extension works
for every larger palette as well. Restriction is asserted only at 3s.
-/
import FracDenom.BoardLaws

open Finset

namespace FracDenom
variable {Ω Ω' U I : Type} {s n : ℕ} {G : SimpleGraph U}

/-- Embed a fold in a larger named palette. -/
def Fold.rename (f : Fold G Ω s) (e : Ω ↪ Ω') : Fold G Ω' s where
  colors x := (f.colors x).map e
  size x := (card_map ..).trans (f.size x)
  separate _ _ h := (disjoint_map e).mpr (f.separate h)

namespace Board
open Tile

theorem Tile.fill [Fintype Ω] [DecidableEq Ω] {o : Op} (hn : 3*s ≤ Fintype.card Ω)
    {a b : Finset Ω} (ha : a.card = s) (hb : b.card = s) (hh : Fits o a b) :
    ∃ f : Fold (graph o) Ω s, f.colors H = a ∧ f.colors V = b ∧
      (∀ d i, f.colors (pin d true i) = f.colors (send d)) ∧
      ∀ d, f.colors (send d) = f.colors (receive d) := by
  have hu := card_union_le a b
  obtain ⟨T,hT,-,ht⟩ := exists_subsuperset_card_eq (subset_univ (a ∪ b))
    (show (a ∪ b).card ≤ 3*s by omega) (by rwa [card_univ])
  let e := Function.Embedding.subtype (· ∈ T)
  let a' := a.subtype (· ∈ T)
  let b' := b.subtype (· ∈ T)
  have h1 : a'.map e = a := subtype_map_of_mem fun _ h => hT (mem_union_left _ h)
  have h2 : b'.map e = b := subtype_map_of_mem fun _ h => hT (mem_union_right _ h)
  have h : Fits o a' b' := by
    refine ⟨fun he => map_injective e ?_, fun hc => (disjoint_map e).mp ?_⟩
    · rw [h1,h2,hh.1 he]
    · rw [h1,h2]; exact hh.2 hc
  have q := (Fintype.card_coe T).trans ht
  obtain ⟨f,hf,hg⟩ := Tile.extend q (show a'.card = s by rw [← card_map e,h1,ha])
    (show b'.card = s by rw [← card_map e,h2,hb]) h
  exact ⟨f.rename e,(congrArg (map e) hf).trans h1,(congrArg (map e) hg).trans h2,
    fun d i => congrArg (map e) (outgoing f q d i),fun d => congrArg (map e) (cross f q d)⟩

namespace Tracks
variable {S : Type} {A : Layout S} (L : Tracks A U)

theorem fill [Fintype Ω] [DecidableEq Ω] (hn : 3*s ≤ Fintype.card Ω) :
    LiftAt G id (L.network G) L.tip Ω s := by
  intro g
  have fit (w : S) : Fits (L.mode G w)
      (g.colors (L.label false w)) (g.colors (L.label true w)) :=
    ⟨fun h => congrArg g.colors ((L.mode_tie G).mp h),
     fun h => g.separate ((L.mode_conflict G).mp h)⟩
  choose F hF hG hp hc using fun w => Tile.fill hn (g.size _) (g.size _) (fit w)
  have he (d : Bool) (w : S) : (F w).colors (send d) = g.colors (L.label d w) := by
    cases d
    · exact hF w
    · exact hG w
  let f (x : S × Pin) := (F x.1).colors x.2
  have aux {x y : S × Pin} (h : A.Out x y) : Disjoint (f x) (f y) := by
    obtain ⟨d,i,k,hx,hy⟩ := h
    unfold f
    rw [hx,hy,hp,he,L.same d _ _ k.same,← he,hc]
    fin_cases i
    · exact (incoming _ d).1
    · exact (incoming _ d).2.1
  have hd : ∀ ⦃x y⦄, (L.network G).Adj x y → Disjoint (f x) (f y) := by
    rintro x y (h | h | h)
    · unfold f
      rw [← h.1]
      exact (F _).separate h.2
    · exact aux h
    · exact (aux h).symm
  exact ⟨⟨f,fun x => (F _).size _,hd⟩,fun x =>
    ((hp _ _ _).trans ((he _ _).trans (congrArg g.colors (L.id_at x)))).symm⟩

variable {a : U} {b : I → U} {z : I → ℕ} {w : Fin s → I → Bool}

theorem occurs (hn : 3*s ≤ n) (h : Occurs G a b s n z) :
    Occurs (L.network G) (L.tip a) (L.tip ∘ b) s n z := by
  obtain ⟨Ω,i,j,f,hF,hf⟩ := h
  obtain ⟨g,hg⟩ := L.fill (hn.trans_eq hF.symm) f
  exact ⟨Ω,i,j,g,hF,fun x => by simpa only [Fold.joint,id,Function.comp_apply,← hg] using hf x⟩

theorem tight (h : L.Covers G) :
    Occurs (L.network G) (L.tip a) (L.tip ∘ b) s (3*s) z ↔ Occurs G a b s (3*s) z := by
  refine ⟨?_,L.occurs le_rfl⟩
  rintro ⟨Ω,i,j,f,hF,hf⟩
  obtain ⟨g,hg⟩ := L.backward hF h f
  exact ⟨Ω,i,j,g,hF,fun x => by simpa only [Fold.joint,hg,id,Function.comp_apply] using hf x⟩

theorem word (hn : 3*s ≤ n) (h : WordOccurs G a b w n) :
    WordOccurs (L.network G) (L.tip a) (L.tip ∘ b) w n := by
  obtain ⟨Ω,i,j,f,hF,e,h1,h2,h3⟩ := h
  obtain ⟨g,hg⟩ := L.fill (hn.trans_eq hF.symm) f
  exact ⟨Ω,i,j,g,hF,e,h1,fun t => by rw [← hg]; exact h2 t,
    fun t x => by rw [Function.comp_apply,← hg]; exact h3 t x⟩

theorem word_tight (h : L.Covers G) :
    WordOccurs (L.network G) (L.tip a) (L.tip ∘ b) w (3*s) ↔ WordOccurs G a b w (3*s) := by
  refine ⟨?_,L.word le_rfl⟩
  rintro ⟨Ω,i,j,f,hF,e,h1,h2,h3⟩
  obtain ⟨g,hg⟩ := L.backward hF h f
  exact ⟨Ω,i,j,g,hF,e,h1,fun t => by simpa only [hg,id] using h2 t,
    fun t x => by simpa only [Function.comp_apply,hg,id] using h3 t x⟩

end Tracks
end Board
end FracDenom
