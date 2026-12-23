/-
Extend prescribed choices over the whole path. Transporting the
two old lists uses their joint count alone, at both budgets.
-/
import FracDenom.ParityColors

open SimpleGraph Finset
namespace FracDenom.Parity
open ColoringTransport

variable {V Ω : Type} {j s d D g : ℕ} {G : SimpleGraph V} {x y : V}
    {S T : AddSubmonoid ℕ} {p : Choices s j}

def paint (p : Choices s j) (f : Fold G (Palette s d) s) : Vertex V j → Finset (Palette s d)
  | none => center s d
  | some (.inl v) => f.colors v
  | some (.inr (i,false)) => picks d (opposite (p i.castSucc))
  | some (.inr (i,true)) => picks d (p i.succ)

theorem disjoint_links {I U : Type} {A : U → Finset Ω} {e : I → U × U}
    (h : ∀ i, Disjoint (A (e i).1) (A (e i).2)) {T : Finset I} {a b : U}
    (he : (Diagram.links e T).Adj a b) : Disjoint (A a) (A b) := by
  obtain ⟨i,_,hi⟩ := he
  rcases ((edge_adj ..).mp hi).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h i
  · exact (h i).symm

theorem extend_path (d : ℕ) (h : PairSets G x y s
    (picks d (p 0)) (picks d (opposite (p (Fin.last j))))) :
    Shows (core G x y j) (pairs V) s (3*s+d) (count p) := by
  obtain ⟨f,hx,hy⟩ := h
  have he (k : Fin (j+1)) : paint p f (evenAt x k) = picks d (p k) := by
    cases k using Fin.cases
    · exact hx
    · simp [paint,right]
  have ho (k : Fin (j+1)) : paint p f (oddAt y k) = picks d (opposite (p k)) := by
    cases k using Fin.lastCases
    · rw [odd_last]; exact hy
    · simp [paint,left]
  have hc : ∀ a, (paint p f a).card = s := by
    rintro (_|v|⟨i,_|_⟩) <;> simp [paint,f.size]
  have ht : ∀ ⦃a b⦄, (core G x y j).Adj a b → Disjoint (paint p f a) (paint p f b) := by
    rintro a b ((e|e)|e)
    · obtain ⟨u,v,hu,rfl,rfl⟩ := (map_adj (old j) _ _ _).mp e
      exact f.separate hu
    · apply disjoint_links _ e
      intro k
      simp only [fixed,he,ho]
      exact opposite_away ..
    · apply disjoint_links _ e
      rintro ⟨k,u⟩
      cases u <;> simp only [spokes,Diagram.endpoint,Bool.false_eq_true,↓reduceIte,fixed,he,ho] <;>
        exact center_away ..
  exact ⟨_,inferInstance,inferInstance,⟨paint p f,hc,ht⟩,size _ _,fun i =>
    paired d (p i.castSucc) (p i.succ)⟩

variable [Fintype V] [DecidableEq V]

theorem make (h : Signal S T D g G x y) (d : ℕ)
    (hp : d = 0 → scalar S T s (ends p)) :
    Shows (core G x y j) (pairs V) s (3*s+d) (count p) := by
  apply extend_path
  rw [h.named (picks_card ..) (picks_card ..),size,paired_ends]
  exact ⟨by omega,fun e => hp (by omega)⟩

theorem display (h : Signal S T D g G x y) (j : ℕ) :
    Display S T (core G x y j) (pairs V) := by
  refine ⟨?_,fun s z => ⟨read h,fun hz => ?_⟩,fun s z hz => ?_⟩
  · apply le_fracChromaticNumber
    intro f
    have he : ∀ ⦃u v⦄, G.Adj u v → (core G x y j).Adj (old j u) (old j v) :=
      fun _ _ e => old_adj e x y
    exact (h 0).lower.trans ((fracChromaticNumber_le (pullFrac (old j) (fun e => he e) f)).trans_eq
      (pullFrac_weight _ _ _))
  · obtain ⟨p,rfl,hp⟩ := match_ends hz
    exact make h 0 (fun _ => hp)
  · obtain ⟨p,rfl⟩ := write hz
    exact make h 1 (p := p) (by simp)

end FracDenom.Parity
