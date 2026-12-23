/-
A free connected frame at an arbitrary graph price above two.
First give all the sites enough exchanges, then select distant
representatives in a sparse graph preserving all prices.
-/
import FracDenom.LowArms

open SimpleGraph Finset
namespace FracDenom.Low
open Girth Selection Swing Switch Interpolation

variable {k : ℕ} {f : ℕ → ℕ} (h : Scale f k) (I : Type) [Fintype I]

include h in
theorem branches (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
      Nontrivial V ∧ G.Connected ∧ Floor G f ∧
      ∀ s n, f s ≤ n → ∀ (X : Palette n s) (Y : I → Palette n s),
        (∀ i, Close X.val (Y i).val (m*(n-2*s))) → Supports G a Y := by
  classical
  induction m with
  | zero =>
    obtain ⟨V,i,G,u,hc,hg⟩ := h.source
    obtain ⟨x⟩ := hc.nonempty
    refine ⟨V,i,G,fun _ => x,u,hc,fun s _ e => (hg s).ge.trans e.bound,?_⟩
    intro s n hn X Y hy
    obtain ⟨v,hv⟩ := (foldPrice.le.mp ((hg s).trans_le hn)).prescribe (Fintype.card_fin n)
      x X.property
    refine ⟨v,fun i => hv.trans ?_⟩
    exact (show Close X.val (Y i).val 0 by simpa using hy i).eq X.property (Y i).property
  | succ m ih =>
    obtain ⟨V,i,G,a,nt,hc,hf,hg⟩ := ih
    refine ⟨Room V I,inferInstance,extend G a,outer V,?_,connected hc a,keeps hf a,?_⟩
    · obtain ⟨x,y,hd⟩ := nt
      exact ⟨.inl x,.inl y,fun e => hd (Sum.inl.inj e)⟩
    intro s n hn X Y hy
    rw [Nat.succ_mul m] at hy
    choose B hb he hu _ using fun i => middle X.property (Y i).property (hy i)
    exact accepts (hg s n hn X (fun i => ⟨B i,hb i⟩) he) ((h.room s).trans hn) hu

include h in
theorem seed :
    ∃ D A B : ℕ, ∀ g : ℕ, ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (b : I → W),
      Frame H b g D ∧ Fintype.card W ≤ A*B^g ∧ Floor H f ∧
        ∀ s n, f s ≤ n → ∀ X : I → Palette n s, Supports H b X := by
  classical
  obtain ⟨V,i,R,a,nt,hc,hf,hg⟩ := branches h I k
  let d := Fintype.card V
  let p := parameter d 1
  let D := d * limit p
  let b := Fintype.card I+1
  have hD : DegLE R d := fun _ => (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card
  have hp : 0 < p := by unfold p parameter; omega
  have hb : 0 < b := by omega
  refine ⟨D,d*(8*p)*b*(D+1),D+1,fun g => ?_⟩
  obtain ⟨H,hs,hm,hw,_⟩ := host (p := p) (by unfold p parameter; omega) hD (g+1) hb
  have hn := copies_pos hp hb d (g+1)
  have hu : Uniform R 1 H := of_links hs hD hn (by unfold p parameter; omega)
  have ht : Fintype.card I * (D+1)^g < copies p d (g+1) b := by
    apply lt_of_lt_of_le _ (copies_room hp ..)
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)).trans_le
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  obtain ⟨z,hz⟩ := spread hm ht a
  refine ⟨_,inferInstance,H,fun i => (a i,z i),
    ⟨hs.connected hp hn hc,hm,hw,hz⟩,?_,fun s n hr => hf (hu.has.mp hr),?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    change d*copies p d (g+1) b ≤ d*(8*p)*b*(D+1)*(D+1)^g
    simp only [Girth.copies,D,pow_succ',mul_assoc,le_refl]
  intro s n hl X
  obtain ⟨Y⟩ := palette_nonempty (show s ≤ n by have := h.room s; omega)
  obtain ⟨u,hx⟩ := hg s n hl Y X (fun j => reach h hl Y (X j))
  exact ⟨u.pull Prod.fst (fun _ _ e => hs.projects e),hx⟩

end FracDenom.Low
