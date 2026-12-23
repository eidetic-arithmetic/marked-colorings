/-
The single apex is the only possible new large degree.
A parallel detour may start and end inside a rim path.
-/
import FracDenom.RoadDegree
import FracDenom.SpokeGraph
import FracDenom.EarDegree

open SimpleGraph
namespace FracDenom.Spokes

variable {V : Type} {G : SimpleGraph V} {m b D : ℕ} {x y o : V}

def Away (G : SimpleGraph V) (o : V) (D : ℕ) :=
  ∀ i, i ≠ o → (G.neighborSet i).ncard ≤ D

theorem Away.mono {H : SimpleGraph V} [Finite V] (h : Away H o D) (he : G ≤ H) :
    Away G o D :=
  fun i hi => (Set.ncard_le_ncard (show G.neighborSet i ⊆ H.neighborSet i from
    fun _ ha => he ha)).trans (h i hi)

theorem degree [Finite V] [Finite G.edgeSet] (hd : DegLE G D) (hD : 0 < D) :
    Away (graph G m b) hub (D+1) := by
  classical
  let R := roads G m b
  rintro (_|⟨e,k⟩) h
  · rename_i i
    cases i with
    | none => exact (h rfl).elim
    | some x =>
      let f (y) := if h : G.Adj x y then R.next (some x) (.inr ⟨s(x,y),h⟩)
        else R.next (some x) (.inl x)
      have hf (y) (e : G.Adj x y) : f y = R.next (some x) (.inr ⟨s(x,y),e⟩) :=
        dite_eq_left e
      have hs : R.graph.neighborSet (.inl (some x)) ⊆
          insert (R.next (some x) (.inl x)) (f '' (G.neighborSet x)) := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := R.incident hz
        rcases i with y|e
        · have hy : y = x := by simpa [R,roads] using hi
          subst y; exact Or.inl rfl
        rcases hi with hu|hu
        · obtain rfl : Stretch.left e = x := Option.some.inj hu
          exact Or.inr ⟨_,Stretch.edge e,(hf _ (Stretch.edge e)).trans
            (congrArg (fun l => R.next (some (Stretch.left e)) (.inr l))
              (Subtype.ext (Stretch.pair e)))⟩
        obtain rfl : Stretch.right e = x := Option.some.inj hu
        exact Or.inr ⟨_,(Stretch.edge e).symm,(hf _ (Stretch.edge e).symm).trans
          (congrArg (fun l => R.next (some (Stretch.right e)) (.inr l))
            (Subtype.ext (Sym2.eq_swap.trans (Stretch.pair e))))⟩
      exact (Set.ncard_le_ncard hs).trans ((Set.ncard_insert_le ..).trans
        (Nat.succ_le_succ ((Set.ncard_image_le (Set.toFinite _)).trans (hd x))))
  exact (R.inner_degree e k).trans (by omega)

theorem Away.ear [Finite V] (h : Away G o D) (hd : 3 ≤ D)
    (hx : (G.neighborSet x).ncard ≤ 2) (hy : (G.neighborSet y).ncard ≤ 2)
    (hxy : x ≠ y) (n : ℕ) :
    Away (Ear.graph G x y n) (.inl o) D := by
  classical
  rintro (v|i) hv
  · let S := Ear.old V n '' G.neighborSet v
    let p := if x = v then Ear.row x y n 1 else Ear.row x y n n
    have hs : S.ncard ≤ (G.neighborSet v).ncard := Set.ncard_image_le (Set.toFinite _)
    have ha : (Ear.graph G x y n).neighborSet (.inl v) ⊆ insert p S := by
      intro z hz
      rcases Ear.old_neighbors hz with e|⟨e,rfl⟩|⟨e,rfl⟩
      · exact Or.inr e
      · exact Or.inl (by simp [p,e])
      subst v;exact Or.inl (by simp [p,hxy])
    by_cases hb : x = v ∨ y = v
    · have hu : (G.neighborSet v).ncard ≤ 2 := by rcases hb with rfl|rfl <;> assumption
      exact (Set.ncard_le_ncard ha).trans ((Set.ncard_insert_le ..).trans
        ((Nat.succ_le_succ (hs.trans hu)).trans hd))
    have hf : (Ear.graph G x y n).neighborSet (.inl v) ⊆ S := by
      intro z hz
      rcases Ear.old_neighbors hz with e|⟨e,_⟩|⟨e,_⟩
      · exact e
      · exact (hb (Or.inl e)).elim
      exact (hb (Or.inr e)).elim
    exact (Set.ncard_le_ncard hf).trans (hs.trans (h v (by simpa using hv)))
  exact (Set.ncard_le_ncard (Ear.new_neighbors i)).trans
    ((Set.ncard_insert_le ..).trans (by simp; omega))

end FracDenom.Spokes
