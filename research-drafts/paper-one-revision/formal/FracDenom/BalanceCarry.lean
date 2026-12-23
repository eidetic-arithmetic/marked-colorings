/-
The triangle and a copy of its first vertex. Reading and filling
retain all three lists with their original names.
-/
import FracDenom.BalanceRim
import FracDenom.DyadGraph

noncomputable section
open SimpleGraph
namespace FracDenom.Balance

variable {scl : ℕ}
open Excess
open Seam (Valid)

variable {V W : Type} {G : SimpleGraph V} {a b c d : V} {P : Rule}
    {B C D : Board} {E : Tasks} {x y z : Point} {f : Face x y z}

structure RootLists (scl : ℕ) (P : Rule) (G : SimpleGraph V) (a b c d : V) : Prop where
  read : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = (8*scl)*m → k = (3*scl)*m → ∀ F : V → State Ω k, Valid G apart F →
    F a = F c ∧ P.holds false m (F a) (F b) (F d)
  fill : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = (8*scl)*m → k = (3*scl)*m → ∀ X Y Z : State Ω k,
    P.holds true m X Y Z → ∃ F : V → State Ω k, Valid G apart F ∧ F a = X ∧ F b = Y ∧ F d = Z

theorem RootLists.map (h : RootLists scl P G a b c d) (e : V ≃ W) :
    RootLists scl P (G.map e.toEmbedding) (e a) (e b) (e c) (e d) := by
  constructor
  · intro Ω _ _ k m hn hk F hF
    exact h.read hn hk (F ∘ e) (fun _ _ q => hF ((map_adj ..).mpr ⟨_,_,q,rfl,rfl⟩))
  intro Ω _ _ k m hn hk X Y Z t
  obtain ⟨F,hF,ha,hb,hd⟩ := h.fill hn hk X Y Z t
  refine ⟨F ∘ e.symm,?_,by simp [ha],by simp [hb],by simp [hd]⟩
  intro i j q
  obtain ⟨u,v,g,rfl,rfl⟩ := (map_adj ..).mp q
  simpa using hF g

theorem RootLists.pad {n : ℕ} (h : RootLists scl P G a b c d) (hₙ : 3 ≤ n) :
    RootLists scl P (Ear.graph G a b n) (.inl a) (.inl b) (.inl c) (.inl d) := by
  constructor
  · intro Ω _ _ k m hn hk F hF
    exact h.read hn hk (F ∘ Sum.inl) (fun _ _ q => hF ((Ear.includeOld G a b n).map_adj q))
  intro Ω _ _ k m hn hk X Y Z t
  obtain ⟨F,hF,ha,hb,hd⟩ := h.fill hn hk X Y Z t
  rw [mul_assoc] at hn hk
  obtain ⟨L,hL,hl⟩ := Halves.extend F hF (Halves.free
    (show Fintype.card Ω = 2*k+2*(scl*m) by omega) (by omega) (F a) (F b) (n := n+1) (by omega))
  exact ⟨L,hL,(hl _).trans ha,(hl _).trans hb,(hl _).trans hd⟩

theorem root_lists [Fintype W] {H : SimpleGraph W} {g : Site D ↪ W}
    (ho : Open B f) (a : Added B C f) (hi : C.Inc D)
    (h : Acts scl C E x y (center x y z) P) (he : Fits scl D E)
    (s : Site D) (t : Batch scl ⊥ (requests s (rim scl x y z (center x y z) ++ E)) H g) :
    RootLists scl P H (g (project s x)) (g (project s y)) (g (project s z))
      (g (project s (center x y z))) := by
  let w := center x y z
  constructor
  · intro Ω _ _ k m hn hk F hF
    have r := (reads_map _ _).mp (t.read hn hk F hF).2
    obtain ⟨h₁,h₂⟩ := reads_append.mp r
    exact ⟨rim_read hk h₁,h.read hn hk _ h₂⟩
  intro Ω _ _ k m hn hk X Y Z q
  let F (p : Point) := if p = x ∨ p = z then X else if p = y then Y else Z
  have hx : F x = X := by simp [F]
  have hy : F y = Y := by simp [F,f.ne.symm,f.swap.turn.ne]
  have hz : F z = X := by simp [F]
  have hw : F w = Z := by
    simp [F,w,f.one.turn.ne.symm,f.two.swap.turn.ne.symm,f.one.swap.turn.ne.symm]
  obtain ⟨L,hL,hl⟩ := h.fill hn hk F (by rw [hx,hy,hw]; exact q)
  have ax := a.one.left
  have ay := a.one.mid
  have az := a.inc.subset ho.right
  have aw := a.one.right
  have lx := (hl _ ax).trans hx
  have ly := (hl _ ay).trans hy
  have r : Reads (rim scl x y z w ++ E) true m L :=
    reads_append.mpr ⟨rim_fill hk (lx.trans ((hl _ az).trans hz).symm),hL⟩
  have hf := ((rim_fits ho a).grow hi).append he
  have rr : Reads (requests s (rim scl x y z w ++ E)) true m (L ∘ Subtype.val) := by
    apply (reads_map _ _).mpr
    apply r.congr
    intro u hu
    obtain ⟨i,j⟩ := hf.mem u hu
    simp only [Function.comp_apply,project_val s i,project_val s j,and_self]
  obtain ⟨R,hR,hr⟩ := t.fill hn hk _ (fun _ _ e => e.elim) rr
  refine ⟨R,hR,?_,?_,?_⟩
  · rw [hr,Function.comp_apply,project_val _ (hi.subset ax),lx]
  · rw [hr,Function.comp_apply,project_val _ (hi.subset ay),ly]
  rw [hr,Function.comp_apply,project_val _ (hi.subset aw),hl _ aw,hw]

end FracDenom.Balance
