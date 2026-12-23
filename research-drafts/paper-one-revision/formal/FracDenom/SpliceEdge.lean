/-
No graph price lies strictly between the endpoints of a cover.
Consequently there is an actual edge realizing the entire jump,
even on sparse hosts. Separation bounds the jump at every fold.
-/
import FracDenom.SpliceOrder
import FracDenom.TailWindow
import FracDenom.ErasureOne

open SimpleGraph Finset
namespace FracDenom.Splice
open Swing Critical Girth

variable {V : Type} [Fintype V] {G T U : SimpleGraph V}
    {g d s : ℕ} {f h : ℕ → ℕ}

theorem Covers.extract (w : Covers f h) (u : Tail.Ramp T U g d f h) :
    ∃ (G : SimpleGraph V) (x y : V), Place G x y g d ∧
      foldPrice G = f ∧ foldPrice (G ⊔ edge x y) = h := by
  let Q (G : SimpleGraph V) := foldPrice G = f
  have he : Q T := funext u.start
  have hu : ¬Q U := fun e => w.strict.ne (e.symm.trans (funext u.finish))
  obtain ⟨G,x,y,hg,hc,hd,hm,hj,h₁,h₂⟩ := Tail.cross u.connected u.le he hu
  have hb := u.between (hg.trans le_sup_left) hj
  exact ⟨G,x,y,⟨hc,hd,hm,DegLE.mono (le_sup_left.trans hj) u.degree,
    u.girth.trans (egirth_anti hj)⟩,h₁,(w.gap _ ⟨_,inferInstance,_,fun _ => rfl⟩
      (fun s => (hb s).1) (fun s => (hb s).2)).resolve_left h₂⟩

theorem Covers.every (w : Covers f h) (hp : 3 ≤ f 1) :
    ∃ d A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ g N : ℕ, A*B^g ≤ N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
        Fintype.card V = N ∧ Place G x y g d ∧
        foldPrice G = f ∧ foldPrice (G ⊔ edge x y) = h := by
  obtain ⟨a,hf⟩ := Low.exists_scale w.low hp
  obtain ⟨d,A,B,ha,hb,t⟩ := Tail.ramp hf w.high w.strict.le
  refine ⟨d,A,B,ha,hb,fun g N hN => ?_⟩
  obtain ⟨V,i,T,U,hV,hu⟩ := t _ _ hN
  obtain ⟨G,x,y,hg,h₁,h₂⟩ := w.extract hu
  exact ⟨V,i,G,x,y,hV,hg,h₁,h₂⟩

theorem Covers.unit (w : Covers f h) (hp : 3 ≤ f 1) (s : ℕ) : h s ≤ f s + 1 := by
  classical
  obtain ⟨d,A,B,_,_,t⟩ := w.every hp
  obtain ⟨V,i,G,x,y,_,hg,h₁,h₂⟩ := t (2*s) _ le_rfl
  obtain ⟨a,hf⟩ := Low.exists_scale w.low hp
  obtain ⟨Ω,j,he,⟨u⟩⟩ := foldPrice.le.mp (congrFun h₁ s).le
  have hz := u.joint_le x y
  have hc : pairCount G x y s (f s) (u.joint x y) :=
    ⟨_,j,inferInstance,u,he,fun _ => rfl⟩
  have ht : pairCount G x y s (f s+1) 0 :=
    Distance.move hc (hf.room _) hg.far (Nat.zero_le _) (by omega) (by omega)
  rw [← h₂]
  exact ((pairCount.join_iff hg.distinct).mp ht).bound

end FracDenom.Splice
