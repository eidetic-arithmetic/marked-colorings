/-
A short route closes an extra edge into a short cycle if
it can avoid that edge. Repetitions on the route are harmless.
-/
import FracDenom.SweepUpper

open SimpleGraph
namespace FracDenom.Balls

variable {V : Type} {G : SimpleGraph V} {x y a b : V} {m n g t : ℕ}
    {S : Set (Sym2 V)} {e f : Sym2 V}

theorem alternative (hg : (g:ℕ∞) ≤ G.egirth) (h : G.Adj x y) (w : G.Walk y x)
    (hw : s(x,y) ∉ w.edges) : g ≤ w.length+1 := by
  classical
  have hc := w.toPath.cons_isCycle h (fun h => hw (w.edges_toPath_subset_edges h))
  have hl := ENat.natCast_le_natCast.mp (hg.trans hc.egirth_le_length)
  rw [Walk.length_cons] at hl
  exact hl.trans (Nat.succ_le_succ w.length_bypass_le_length)

def Route (G : SimpleGraph V) (S : Set (Sym2 V)) (m : ℕ) (x y : V) :=
  ∃ w : G.Walk x y, w.length ≤ m ∧ ∀ e ∈ w.edges, e ∈ S

theorem Route.point (G : SimpleGraph V) (S : Set (Sym2 V)) (x : V) : Route G S 0 x x :=
  ⟨.nil,le_rfl,by simp⟩

theorem Route.symm (h : Route G S m x y) : Route G S m y x := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w.reverse,by simpa using hw,fun e h => he e (by simpa using h)⟩

theorem Route.step (h : Route G S m x y) (ha : G.Adj a x) (he : s(a,x) ∈ S)
    (hn : m+1 ≤ n) : Route G S n a y := by
  obtain ⟨w,hw,hw'⟩ := h
  refine ⟨w.cons ha,by rw [Walk.length_cons];omega,?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact he
  exact hw' z h

def Link (G : SimpleGraph V) (S : Set (Sym2 V)) (t : ℕ) (a b : V) (e : Sym2 V) :=
  e ∉ S ∧ ∃ x y m n, e = s(x,y) ∧ G.Adj x y ∧ m+n+1 ≤ 2*t ∧
    Route G S m x a ∧ Route G S n y b

theorem Link.symm (h : Link G S t a b e) : Link G S t b a e := by
  obtain ⟨hu,x,y,m,n,rfl,ha,hm,hl,hr⟩ := h
  exact ⟨hu,y,x,n,m,Sym2.eq_swap,ha.symm,by omega,hr,hl⟩

theorem Link.travel (h : Link G S t a b e) (hf : f ∉ S) (he : f ≠ e) :
    ∃ w : G.Walk a b, w.length ≤ 2*t ∧ f ∉ w.edges := by
  obtain ⟨_,x,y,m,n,rfl,ha,hm,hl,hr⟩ := h
  obtain ⟨u,hu,hu'⟩ := hl.symm
  obtain ⟨v,hv,hv'⟩ := hr
  refine ⟨u.append (v.cons ha),by rw [Walk.length_append,Walk.length_cons];omega,?_⟩
  rw [Walk.edges_append,List.mem_append,Walk.edges_cons,List.mem_cons]
  exact fun hx => hx.elim (fun hh => hf (hu' f hh)) (fun hh => hh.elim he (fun h => hf (hv' f h)))

theorem Link.girth (h : Link G S t a b e) (hg : (g:ℕ∞) ≤ G.egirth)
    (w : G.Walk b a) (hw : e ∉ w.edges) : g ≤ 2*t+w.length := by
  obtain ⟨he,x,y,m,n,rfl,ha,hm,hl,hr⟩ := h
  obtain ⟨u,hu,hu'⟩ := hl.symm
  obtain ⟨v,hv,hv'⟩ := hr
  have hf : s(x,y) ∉ (v.append (w.append u)).edges := by
    simp only [Walk.edges_append,List.mem_append]
    exact fun hh => hh.elim (fun h => he (hv' _ h)) (fun h => h.elim hw (fun z => he (hu' _ z)))
  have := alternative hg ha _ hf
  rw [Walk.length_append,Walk.length_append] at this
  omega

theorem Link.ne (h : Link G S t a b e) (hg : (g:ℕ∞) ≤ G.egirth) (ht : 2*t < g) :
    a ≠ b := by
  rintro rfl
  exact ht.not_ge (by simpa using h.girth hg .nil (by simp))

theorem Link.unique (h : Link G S t a b e) (h' : Link G S t a b f)
    (hg : (g:ℕ∞) ≤ G.egirth) (ht : 4*t < g) : e = f := by
  by_contra hn
  obtain ⟨w,hw,hf⟩ := h'.symm.travel h.1 hn
  have := h.girth hg w hf
  omega

end FracDenom.Balls
