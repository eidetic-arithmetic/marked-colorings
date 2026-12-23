/-
A constant cost at a marked pair transfers to distant
representatives, with bounded degree and exponential order.
No rigidity assumption on the original graph is needed.
-/
import FracDenom.CriticalPaste

open SimpleGraph Finset
namespace FracDenom.Critical
open Girth Swing Selection

variable {V : Type} {G : SimpleGraph V} {x y : V} {f : ℕ → ℕ}

theorem copied (h : Cost (fun s _ => f s)) :
    ∃ D A B : ℕ, ∀ g : ℕ, ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (u v : W),
      Place H u v g D ∧ Fintype.card W ≤ A*B^g ∧ (∀ s, foldPrice H s = f s) ∧
        Law H u v (fun s _ => f s) := by
  classical
  obtain ⟨V,i,G,x,y,hc,hd,hl⟩ := h
  let d := Fintype.card V
  let p := parameter d 1
  let D := d * limit p
  have he : DegLE G d := fun _ => (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card
  have hp : 0 < p := by unfold p parameter; omega
  refine ⟨D,d*(8*p)*(D+1),D+1,fun g => ?_⟩
  obtain ⟨H,hH,hD,hg,hk,_⟩ := uniform_host he 1 (g+1)
  let j : Fin (copies p d (g+1) 1) := ⟨0,hH.positive⟩
  have hn : (D+1)^g < copies p d (g+1) 1 :=
    (Nat.pow_le_pow_right (by positivity : 0 < D+1) (Nat.le_succ g)).trans_lt
      (copies_far hp d (g+1))
  obtain ⟨k,hf⟩ := distant hD hn (x,j) y
  have hm : ¬H.Adj (x,j) (y,k) := fun e => hl.missing (hH.edges e)
  refine ⟨_,inferInstance,H,(x,j),(y,k),⟨hk ⟨x,y,hd⟩ hc,fun e => hd (congrArg Prod.fst e),
    hm,hD,hf.add hg⟩,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    change d * copies p d (g+1) 1 ≤ d*(8*p)*(D+1)*(D+1)^g
    unfold copies
    simp only [one_mul,pow_succ',mul_assoc,D,le_refl]
  · intro s
    rw [hH.prices,hl.minimum s (fun _ _ => le_rfl)]
  intro s z n
  constructor
  · rintro ⟨Ω,a,b,u,hn,hu⟩
    have hh : HasFold H s n := ⟨Ω,a,hn,⟨u⟩⟩
    have hh' := (hH.has.mp hh).bound
    rw [hl.minimum s (fun _ _ => le_rfl)] at hh'
    have hz : u.joint (x,j) (y,k) = z := hu ()
    exact ⟨hz ▸ u.joint_le (x,j) (y,k),hh'⟩
  intro ht
  obtain ⟨Ω,a,b,u,hn,hu⟩ := (hl s z n).mpr ht
  exact ⟨Ω,a,b,u.pull Prod.fst (fun _ _ e => hH.edges e),hn,fun _ => hu ()⟩

theorem blank (h : Cost (fun s _ => f s)) : Builds f f ∅ := by
  obtain ⟨D,A,B,hh⟩ := copied h
  refine ⟨D,A,B,fun g => ?_⟩
  obtain ⟨V,i,G,x,y,hp,hv,_,hl⟩ := hh g
  exact ⟨V,i,G,x,y,hp,hv,fun _ _ _ he => ((hl ..).mp he).2,
    fun _ => ⟨0,(hl ..).mpr ⟨Nat.zero_le _,le_rfl⟩⟩,fun _ _ _ hz => (hl ..).mpr ⟨hz,le_rfl⟩,
    by simp,fun _ => (hl ..).mpr ⟨Nat.zero_le _,Nat.le_succ _⟩⟩

end FracDenom.Critical
