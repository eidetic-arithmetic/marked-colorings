/-
Two arbitrary comparable graph prices can be arranged as the
ends of an interval of connected spanning subgraphs. Fix the
order and girth before selecting a critical edge.
-/
import FracDenom.TailCritical

open Finset SimpleGraph
namespace FracDenom.Tail
open Interpolation Low Girth

variable {f h : ℕ → ℕ} {k : ℕ}

def Real (f : ℕ → ℕ) :=
  ∃ d A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ g N : ℕ, A*B^g ≤ N →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = N ∧ G.Connected ∧ DegLE G d ∧ (g+1:ℕ) ≤ G.egirth ∧
      ∀ s, foldPrice G s = f s

theorem realize (hf : Scale f k) : Real f := by
  have he : Offers f (fun _ (_ : Empty → Palette _ _) => True) := by
    obtain ⟨d,A,B,hu⟩ := seed hf Empty
    refine ⟨d,A,B,fun g => ?_⟩
    obtain ⟨V,i,G,a,hg,hV,hb,h⟩ := hu g
    exact ⟨V,i,G,a,hg,hV,⟨fun s X => ⟨fun _ => trivial,fun _ => h s _ le_rfl X⟩,
      fun s n hn => h _ _ hn.le⟩,hb⟩
  obtain ⟨d,A,B,ha,hb,u⟩ := he.every hf
  refine ⟨d,A,B,ha,hb,fun g n hn => ?_⟩
  obtain ⟨V,i,G,a,hv,q,e⟩ := u _ _ hn
  exact ⟨V,i,G,hv,q.connected,q.degree,q.girth,fun s => le_antisymm
    (((e.budget s Empty.elim).mpr trivial).has.bound) (e.floor (foldPrice.has _ _))⟩

structure Ramp {V : Type} [Fintype V] (G H : SimpleGraph V) (g d : ℕ) (f h : ℕ → ℕ) :
    Prop where
  le : G ≤ H
  connected : G.Connected
  degree : DegLE H d
  girth : (g+1:ℕ) ≤ H.egirth
  start : ∀ s, foldPrice G s = f s
  finish : ∀ s, foldPrice H s = h s

theorem pair {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {g d D : ℕ}
    (hf : Scale f k) (he : ∀ s, f s ≤ h s)
    (hc : G.Connected) (hd : DegLE G d) (hw : (g+1:ℕ) ≤ G.egirth)
    (hu : ∀ s, foldPrice G s = f s)
    (hc' : H.Connected) (hd' : DegLE H D) (hw' : (g+1:ℕ) ≤ H.egirth)
    (hu' : ∀ s, foldPrice H s = h s) (a : V) (b : W) :
    ∃ T, Ramp (Series.graph G T a b) (Series.graph G H a b) g (d+D) f h := by
  obtain ⟨T,ht,hi⟩ := hc'.exists_isTree_le
  refine ⟨T,sup_le_sup_left (embed_mono _ ht) _,Series.connected _ _ _ _ hc hi.connected,
    Series.degree (DegLE.of_le (by omega) hd) (DegLE.of_le (by omega) hd')
      (Nat.add_le_add (hd _) (hd' _)),wedge _ _ hw hw',fun s => ?_,fun s => ?_⟩
  · rw [Series.price,hu,max_eq_left ((Critical.two hi s).bound.trans (hf.room _))]
  rw [Series.price,hu,hu',max_eq_right (he s)]

theorem ramp (hf : Scale f k) (hh : Swing.Price h) (he : ∀ s, f s ≤ h s) :
    ∃ d A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ g N : ℕ, A*B^g ≤ N →
      ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V),
        Fintype.card V = N ∧ Ramp G H g d f h := by
  classical
  obtain ⟨d,a,b,ha,hb,u⟩ := realize hf
  obtain ⟨D,A,B,hA,hB,v⟩ := realize (hf.larger hh he)
  refine ⟨d+D,a+A,max b B,by omega,by omega,fun g N hN => ?_⟩
  have hl : a*b^g+A*B^g ≤ N := by
    rw [add_mul] at hN
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left ..) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right ..) _))).trans hN
  obtain ⟨V,i,G,hV,hc,hd,hw,hg⟩ := u g (a*b^g) le_rfl
  obtain ⟨W,j,H,hW,ht,hD,hy,hH⟩ := v g (N+1-a*b^g) (by omega)
  obtain ⟨x⟩ := hc.nonempty
  obtain ⟨y⟩ := ht.nonempty
  obtain ⟨T,hr⟩ := pair hf he hc hd hw hg ht hD hy hH x y
  exact ⟨_,inferInstance,_,_,by have := Series.order (V := V) y; omega,hr⟩

end FracDenom.Tail
