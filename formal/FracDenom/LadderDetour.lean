/-
A cycle which uses a new edge has a strictly shorter detour.
For the two rails on their own a cut rules out every detour.
-/
import FracDenom.LadderGraph
import FracDenom.ThetaCycle

open SimpleGraph
namespace FracDenom.Ladder

variable {V : Type} {G H : SimpleGraph V} {x y z : V} {D g i j : ℕ}

theorem detour {w : G.Walk z z} (hw : w.IsCycle) (he : s(x,y) ∈ w.edges) :
    ∃ q : G.Walk x y, s(x,y) ∉ q.edges ∧ q.length < w.length := by
  classical
  have hn := (w.adj_of_mem_edges he).ne
  let hx := w.fst_mem_support_of_mem_edges he
  let c := w.rotate x hx
  have hy : y ∈ c.support := (w.mem_support_rotate_iff x hx).mpr
    (w.snd_mem_support_of_mem_edges he)
  have ht : c.IsTrail := hw.isTrail.rotate hx
  have hl : c.length = w.length := w.length_rotate _ _
  by_cases h : s(x,y) ∈ (c.takeUntil y hy).edges
  · refine ⟨(c.dropUntil y hy).reverse,?_,?_⟩
    · rw [Walk.edges_reverse,List.mem_reverse]
      exact ht.disjoint_edges_takeUntil_dropUntil hy h
    rw [Walk.length_reverse,← hl]
    exact Walk.length_dropUntil_lt_length hy hn.symm
  · exact ⟨_,h,(Walk.length_takeUntil_lt_length hy hn.symm).trans_eq hl⟩

theorem restrict {w : H.Walk z z} (hw : w.IsCycle) (hl : w.length ≤ g)
    (extra : ∀ {x y}, H.Adj x y → ¬ G.Adj x y →
      ∀ q : H.Walk x y, s(x,y) ∉ q.edges → g ≤ q.length) :
    ∀ e ∈ w.edges, e ∈ G.edgeSet := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    by_contra hn
    obtain ⟨q,hq,h⟩ := detour hw he
    exact h.not_ge (hl.trans (extra (w.adj_of_mem_edges he) hn q hq))

theorem protect (base : ((g+1:ℕ) : ℕ∞) ≤ G.egirth)
    (extra : ∀ {x y}, H.Adj x y → ¬ G.Adj x y →
      ∀ q : H.Walk x y, s(x,y) ∉ q.edges → g ≤ q.length) :
    ((g+1:ℕ) : ℕ∞) ≤ H.egirth := by
  apply le_egirth.mpr
  intro z w hw
  by_cases hl : w.length ≤ g
  · have hh := restrict hw hl extra
    simpa using le_egirth.mp base z _ (hw.transfer hh)
  · exact_mod_cast Nat.lt_of_not_ge hl

def rails (D : ℕ) : SimpleGraph (Pin D) where
  Adj x y := Consec x.row y.row ∧ SameSide x y
  symm := ⟨by
    rintro x y ⟨h,e|e⟩
    · exact ⟨Or.symm h,.inl e.symm⟩
    · exact ⟨Or.symm h,.inr e.symm⟩⟩
  loopless := ⟨by rintro x ⟨e,_⟩; unfold Consec at e; omega⟩

def cut (x : Pin D) (p : Pin D) := x.row < p.row ∧ (x.col = 0 ↔ p.col = 0)

theorem side_tag (hd : 0 < D) {a b : Pin D} (e : (rails D).Adj a b) :
    a.col = 0 ↔ b.col = 0 := by
  rcases e.2 with ⟨ha,hb⟩|⟨ha,hb⟩
  · simp [ha,hb]
  · have := minimum D a.row
    have := minimum D b.row
    omega

theorem side_ext (a b : Pin D) (ha : a.col = 0 ∨ a.col = span D a.row)
    (hb : b.col = 0 ∨ b.col = span D b.row) (hr : a.row = b.row) (he : a.col = 0 ↔ b.col = 0) :
    a = b := by
  rw [hr] at ha
  exact Pin.ext hr (by omega)

theorem end_of {a b : Pin D} (e : (rails D).Adj a b) :
    a.col = 0 ∨ a.col = span D a.row := e.2.imp And.left And.left

theorem broken (hd : 0 < D) {x y : Pin D} (h : (rails D).Adj x y) (hr : x.row+1 = y.row)
    (w : (rails D).Walk x y) (hw : s(x,y) ∉ w.edges) : False := by
  have no {a b : Pin D} (e : (rails D).Adj a b) (he : s(x,y) ≠ s(a,b))
      (ha : ¬ cut x a) : ¬ cut x b := by
    intro hb
    have hc := side_tag hd e
    have hs := side_tag hd h
    have hu : Consec a.row b.row := e.1
    unfold Consec at hu
    unfold cut at ha hb
    have xa := side_ext x a (end_of h) (end_of e) (by omega) (by tauto)
    have yb := side_ext y b (end_of h.symm) (end_of e.symm) (by omega) (by tauto)
    exact he (by rw [xa,yb])
  have move {a b : Pin D} (p : (rails D).Walk a b) (hp : s(x,y) ∉ p.edges)
      (ha : ¬ cut x a) : ¬ cut x b := by
    induction p with
    | nil => exact ha
    | cons e p ih =>
      rw [Walk.edges_cons,List.mem_cons,not_or] at hp
      exact ih hp.2 (no e hp.1 ha)
  exact move w hw (fun h => lt_irrefl _ h.1) ⟨by omega,side_tag hd h⟩

theorem rails_wide (hd : 0 < D) (g : ℕ) : g ≤ (rails D).egirth := by
  apply le_egirth.mpr
  intro x w hw
  cases w with
  | nil => exact (hw.ne_nil rfl).elim
  | @cons _ y _ e w =>
    have hn := ((Walk.isTrail_cons ..).mp hw.isTrail).2
    rcases e.1 with h|h
    · exact (broken hd e h w.reverse (by simpa using hn)).elim
    · exact (broken hd e.symm h w (by rw [Sym2.eq_swap]; exact hn)).elim

end FracDenom.Ladder
