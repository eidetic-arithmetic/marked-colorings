/-
An odd closed walk through all vertices. Starting with a shortest
odd cycle, one can visit every new vertex for two additional edges.
-/
import FracDenom.TwoSpectrum

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} [Fintype V] {G : SimpleGraph V} {r m l u : ℕ} {i j : V}

theorem splice (hc : G.Connected) {S : Finset V} (hs : S.Nonempty)
    {x : V} (p : G.Walk x x) (hp : ∀ v ∈ S, v ∈ p.support) :
    ∃ (y : V) (q : G.Walk y y), (∀ v, v ∈ q.support) ∧
      q.length + 2*S.card = p.length + 2*Fintype.card V := by
  classical
  generalize hn : Fintype.card V - S.card = n
  induction n generalizing S x with
  | zero =>
    have he := card_le_univ S
    have hu := (card_eq_iff_eq_univ S).mp (by omega)
    exact ⟨x,p,fun v => hp v (by simp [hu]),by omega⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
      by_contra! h
      rw [eq_univ_iff_forall.mpr h,card_univ] at hn
      omega
    obtain ⟨w⟩ := hc.preconnected a b
    obtain ⟨d,_,hu,hv⟩ := w.exists_boundary_dart (S : Set V) ha hb
    let q := Walk.cons d.adj (Walk.cons d.adj.symm (p.rotate d.fst (hp d.fst hu)))
    have hq : ∀ v ∈ insert d.snd S, v ∈ q.support := by
      intro v h
      simp only [q,Walk.support_cons,List.mem_cons,Walk.mem_support_rotate_iff]
      rcases mem_insert.mp h with rfl|h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (hp v h))
    have he := card_insert_of_notMem (show d.snd ∉ S from hv)
    have ht : q.length = p.length+2 := by simp [q]
    obtain ⟨y,z,hz,hl⟩ := ih (insert_nonempty _ _) q hq (by omega)
    exact ⟨y,z,hz,by omega⟩

theorem First.tour (h : First G m) (hc : G.Connected) :
    ∃ (x : V) (p : G.Walk x x), (∀ v, v ∈ p.support) ∧
      p.length+(2*m+1) = 2*Fintype.card V := by
  classical
  obtain ⟨x,p,hp⟩ := h.1
  let f : Fin (2*m+1) ↪ V := ⟨fun i => p.getVert i.val,by
    intro i j he
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact absurd he (h.different p hp hl (by omega))
    · exact Fin.ext hl
    · exact absurd he.symm (h.different p hp hl (by omega))⟩
  let S := univ.map f
  have hs : S.card = 2*m+1 := by simp [S]
  have hu : ∀ v ∈ S, v ∈ p.support := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact p.getVert_mem_support i.val
  obtain ⟨y,z,hz,hl⟩ := splice hc (card_pos.mp (by omega)) p hu
  exact ⟨y,z,hz,by omega⟩

theorem First.split (h : First G m) (hc : G.Connected) (i j : V) :
    ∃ (p q : G.Walk i j) (a b : ℕ), p.length = 2*a ∧ q.length = 2*b+1 ∧
      a+b+m+1 = Fintype.card V := by
  classical
  obtain ⟨x,w,hw,hl⟩ := h.tour hc
  let t := w.rotate i (hw i)
  have hj : j ∈ t.support := (w.mem_support_rotate_iff i _).mpr (hw j)
  let p := t.takeUntil j hj
  let q := t.dropUntil j hj
  have he : p.length + q.length = w.length := by
    rw [← Walk.length_append,show p.append q = t from t.take_spec hj]
    exact w.length_rotate _ _
  by_cases hh : p.length % 2 = 0
  · exact ⟨p,q.reverse,p.length/2,q.length/2,by rw [Walk.length_reverse]; omega⟩
  · exact ⟨q.reverse,p,q.length/2,p.length/2,by rw [Walk.length_reverse]; omega⟩

end FracDenom.Two
