/-
Height labels certify the lower bound on every walk in
a chain. A specified walk certifies equality. Both can be
added under vertex sums.
-/
import FracDenom.DistanceCap

open SimpleGraph
namespace FracDenom.Distance
open Girth

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V} {a b : W} {d k : ℕ}

structure Length (G : SimpleGraph V) (x y : V) (d : ℕ) : Prop where
  height : ∃ h : V → ℕ, h x = 0 ∧ h y = d ∧ ∀ u v, G.Adj u v → h v ≤ h u + 1
  path : ∃ w : G.Walk x y, w.length = d

theorem Length.far (h : Length G x y d) : Far G d x y := by
  obtain ⟨f,hx,hy,he⟩ := h.height
  have hb {u v} (w : G.Walk u v) : f v ≤ f u + w.length := by
    induction w with
    | nil => simp
    | cons e w ih =>
      rw [Walk.length_cons]
      have := he _ _ e
      omega
  intro w
  simpa [hy,hx] using hb w

theorem pair (hx : x ≠ y) (hn : ¬G.Adj x y) (u : V) (ha : G.Adj x u) (hb : G.Adj u y) :
    Length G x y 2 := by
  classical
  refine ⟨⟨(fun v => if v = x then 0 else if v = y then 2 else 1),
    by simp,by simp [hx.symm],?_⟩,⟨.cons ha (.cons hb .nil),rfl⟩⟩
  intro v w e
  dsimp only
  split_ifs <;> grind

theorem single (h : G.Adj x y) : Length G x y 1 := by
  classical
  exact ⟨⟨fun u => if u = x then 0 else 1,by simp,by simp [h.ne.symm],
    fun _ _ _ => by dsimp only; split_ifs <;> omega⟩,.cons h .nil,rfl⟩

variable [DecidableEq W]

theorem Length.series (h : Length G x y d) (l : Length H a b k) :
    Length (Series.graph G H y a) (Series.left V a x) (Series.right y a b) (d+k) := by
  obtain ⟨f,hx,hy,hf⟩ := h.height
  obtain ⟨g,ha,hb,hg⟩ := l.height
  let C : Series.Vertex V a → ℕ := Sum.elim f (fun u => d+g u)
  have hl (v) : C (Series.left V a v) = f v := rfl
  have hr (w) : C (Series.right y a w) = d+g w := by
    by_cases e : w = a
    · subst w; rw [Series.meet,hl,hy,ha,add_zero]
    simp [Series.right,e,C]
  refine ⟨⟨C,hx,by rw [hr,hb],?_⟩,?_⟩
  · intro v w e
    rcases e with e|e
    · obtain ⟨u,z,he,rfl,rfl⟩ := (map_adj _ _ _ _).mp e
      exact hf _ _ he
    obtain ⟨u,z,he,rfl,rfl⟩ := (map_adj _ _ _ _).mp e
    rw [hr,hr]
    have := hg _ _ he
    omega
  obtain ⟨p,hp⟩ := h.path
  obtain ⟨q,hq⟩ := l.path
  let p' := p.map (Series.one G H y a)
  let q' := q.map (Series.two G H y a)
  have hj : (Series.one G H y a) y = (Series.two G H y a) a := (Series.meet y a).symm
  change ∃ w : (Series.graph G H y a).Walk ((Series.one G H y a) x) ((Series.two G H y a) b), w.length = d+k
  refine ⟨(p'.copy rfl hj).append q',?_⟩
  rw [Walk.length_append,Walk.length_copy]
  simp [p',q',hp,hq]

end FracDenom.Distance
