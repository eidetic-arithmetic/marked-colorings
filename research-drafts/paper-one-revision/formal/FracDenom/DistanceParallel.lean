/-
Put the chains in parallel. The shorter chain has exactly the
prescribed length. At the ordinary price they give the whole
integer interval, and every spare name expands it on both sides.
-/
import FracDenom.DistanceChain
import FracDenom.DistancePlan
import FracDenom.TableGlue

open SimpleGraph Finset
namespace FracDenom.Distance
open Changes Swing Girth

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V} {v w : W} {D p s n z e : ℕ} {a b : ℕ → ℕ}

theorem detours (h : Length G x y (2*left D)) (g : Length H v w (2*right D+1))
    (ha : Function.Injective (marks x y)) (hb : Function.Injective (marks v w)) :
    let K := Paste.graph G H ha (marks v w)
    let j := Paste.left V (marks v w)
    Far K D (j x) (j y) ∧ ∃ t : K.Walk (j x) (j y), t.length = D := by
  have he : D ≤ 2*left D := by unfold left; omega
  have ho : D ≤ 2*right D+1 := by unfold right; omega
  have hu : Far H D v w := fun t => ho.trans (g.far t)
  have hw : ∀ i j, i ≠ j → Far H D (marks v w i) (marks v w j) := by
    rintro (_|_) (_|_) hij
    · exact (hij rfl).elim
    · exact hu
    · exact hu.symm
    exact (hij rfl).elim
  dsimp only
  refine ⟨Interpolation.paste_far ha hw (fun t => he.trans (h.far t)),?_⟩
  rcases show 2*left D = D ∨ 2*right D+1 = D by unfold left right; omega with l|l
  · obtain ⟨t,ht⟩ := h.path
    refine ⟨t.map (Paste.one G H ha (marks v w)),?_⟩
    exact (Walk.length_map ..).trans (ht.trans l)
  obtain ⟨t,ht⟩ := g.path
  let j := Paste.two G H ha (marks v w)
  have h₁ : j v = Paste.left V (marks v w) x := Paste.meet ha hb false
  have h₂ : j w = Paste.left V (marks v w) y := Paste.meet ha hb true
  exact ⟨(t.map j).copy h₁ h₂,by rw [Walk.length_copy,Walk.length_map,ht,l]⟩

structure Placed (D p : ℕ) (a b : ℕ → ℕ) (G : SimpleGraph V) (x y : V) : Prop where
  distance : 2 ≤ D
  schedule : Schedule p a b
  connected : G.Connected
  far : Far G D x y
  path : ∃ t : G.Walk x y, t.length = D
  floor : ∀ ⦃s n⦄, HasFold G s n → ordinary p s ≤ n
  named : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s e : ℕ}
    {A B : Finset Ω}, A.card = s → B.card = s → Fintype.card Ω = ordinary p s + e →
    (PairSets G x y s A B ↔ a s ≤ (A ∩ B).card + left D*e ∧
      (A ∩ B).card + b s ≤ s+right D*e)

theorem intervals (hD : 2 ≤ D) (h : Schedule p a b) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V), Placed D p a b G x y := by
  classical
  obtain ⟨hu,hv⟩ := bounds hD
  obtain ⟨V,i,G,x,y,c⟩ := chain h.first hu
  obtain ⟨W,j,H,v,w,d⟩ := odd_chain h.second hv
  have ha := marks_inj (c.distance.far.ne (by omega))
  have hb := marks_inj (d.distance.far.ne (by omega))
  let l := marks v w
  obtain ⟨hf,hw⟩ := detours c.distance d.distance ha hb
  refine ⟨_,inferInstance,Paste.graph G H ha l,Paste.left V l x,Paste.left V l y,
    hD,h,Paste.connected ha hb c.connected d.connected,hf,hw,
    fun _ _ he => c.floor (hasFold_pull (Paste.one G H ha l) he),?_⟩
  intro Ω m o s e A B hA hB hn
  have hc := card_sdiff_add_card_inter A B
  have hu := h.cap s
  refine (PairSets.iff hA hB).trans ((paste_pair ha hb).trans ?_)
  change pairCount G x y s (Fintype.card Ω) (A ∩ B).card ∧
    pairCount H v w s (Fintype.card Ω) (A ∩ B).card ↔ _
  rw [← PairSets.iff hA hB,← PairSets.iff hA hB,c.named hA hB hn,d.named hA hB hn]
  unfold Switch.Close
  omega

end FracDenom.Distance
