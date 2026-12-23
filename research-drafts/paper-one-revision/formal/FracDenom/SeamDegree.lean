/-
Degree bookkeeping under insertion and the final detour.
Only the two identified vertices can gain incident edges.
-/
import FracDenom.SeamList
import FracDenom.EarDegree

open SimpleGraph
namespace FracDenom.Seam

variable {V : Type} [Finite V] {G : SimpleGraph V} {n : ℕ} {a b : V}
    {H : SimpleGraph (Face n)} {i : Face n} {x : V}

theorem common_degree (G : SimpleGraph V) (e : a ≠ b) (H : SimpleGraph (Face n))
    (hx : link e n i = .inl x) :
    ((graph G e H).neighborSet (.inl x)).ncard ≤
      (G.neighborSet x).ncard + (H.neighborSet i).ncard := by
  have hh : (graph G e H).neighborSet (.inl x) ⊆
      (old V n '' G.neighborSet x) ∪ (link e n '' H.neighborSet i) := by
    intro y h
    rcases choices h with ⟨p,q,hg,hp,rfl⟩|⟨p,q,hh,hp,rfl⟩
    · obtain rfl := Sum.inl.inj hp
      exact .inl ⟨q,hg,rfl⟩
    obtain rfl := (link e n).injective (hp.trans hx.symm)
    exact .inr ⟨q,hh,rfl⟩
  exact (Set.ncard_le_ncard hh).trans ((Set.ncard_union_le ..).trans
    (Nat.add_le_add (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))))

omit [Finite V] in
theorem fresh_degree (G : SimpleGraph V) (e : a ≠ b) (H : SimpleGraph (Face n))
    (hi : i ≠ 0) (hi' : i ≠ 1) :
    ((graph G e H).neighborSet (link e n i)).ncard ≤ (H.neighborSet i).ncard := by
  have hh : (graph G e H).neighborSet (link e n i) ⊆ link e n '' H.neighborSet i := by
    intro y h
    rcases choices h with ⟨_,_,_,hp,_⟩|⟨p,q,hh,hp,rfl⟩
    · exact ((overlap hp.symm).elim (fun t => hi t.1) (fun t => hi' t.1)).elim
    obtain rfl := (link e n).injective hp
    exact ⟨q,hh,rfl⟩
  exact (Set.ncard_le_ncard hh).trans (Set.ncard_image_le (Set.toFinite _))

theorem limit {D : ℕ} (e : a ≠ b) (hg : DegLE G D) (hh : DegLE H D)
    (ha : (G.neighborSet a).ncard + (H.neighborSet 0).ncard ≤ D)
    (hb : (G.neighborSet b).ncard + (H.neighborSet 1).ncard ≤ D) :
    DegLE (graph G e H) D := by
  rintro (x|j)
  · by_cases he : a = x
    · subst x; exact (common_degree G e H (zero (e := e))).trans ha
    by_cases hf : b = x
    · subst x; exact (common_degree G e H (one (e := e))).trans hb
    have hx : (graph G e H).neighborSet (.inl x) ⊆ old V n '' G.neighborSet x := by
      intro y hy
      rcases choices hy with ⟨p,q,hg,hp,rfl⟩|⟨p,_,_,hp,_⟩
      · obtain rfl := Sum.inl.inj hp
        exact ⟨q,hg,rfl⟩
      exact ((overlap hp).elim (fun t => he t.2) (fun t => hf t.2)).elim
    exact (Set.ncard_le_ncard hx).trans ((Set.ncard_image_le (Set.toFinite _)).trans (hg x))
  have h1 : index j ≠ 1 := by
    change j.succ.succ ≠ (0 : Fin (n+1)).succ
    exact fun h => j.succ_ne_zero (Fin.succ_injective _ h)
  exact (fresh_degree G e H (i := index j) (by simp [index]) h1).trans (hh _)

theorem detour_degree {D : ℕ} (hg : DegLE G (D+2)) (n : ℕ)
    (ha : (G.neighborSet a).ncard ≤ D) (hb : (G.neighborSet b).ncard ≤ D) :
    DegLE (Ear.graph G a b n) (D+2) := by
  classical
  rintro (x|i)
  · let S := Ear.old V n '' G.neighborSet x
    have hs : S.ncard ≤ (G.neighborSet x).ncard := Set.ncard_image_le (Set.toFinite _)
    by_cases h : a = x ∨ b = x
    · have hx : (Ear.graph G a b n).neighborSet (.inl x) ⊆
          insert (Ear.row a b n 1) (insert (Ear.row a b n n) S) := by
        intro y hy
        rcases Ear.old_neighbors hy with h|⟨_,e⟩|⟨_,e⟩
        · exact .inr (.inr h)
        · exact .inl e
        · exact .inr (.inl e)
      have hu : S.ncard ≤ D := hs.trans (by rcases h with rfl|rfl <;> assumption)
      exact (Set.ncard_le_ncard hx).trans ((Set.ncard_insert_le ..).trans
        (Nat.succ_le_succ ((Set.ncard_insert_le ..).trans (Nat.succ_le_succ hu))))
    have hx : (Ear.graph G a b n).neighborSet (.inl x) ⊆ S := by
      intro y hy
      rcases Ear.old_neighbors hy with he|⟨e,_⟩|⟨e,_⟩
      · exact he
      · exact (h (.inl e)).elim
      · exact (h (.inr e)).elim
    exact (Set.ncard_le_ncard hx).trans (hs.trans (hg _))
  exact (Set.ncard_le_ncard (Ear.new_neighbors i)).trans ((Set.ncard_insert_le ..).trans (by simp))

end FracDenom.Seam
