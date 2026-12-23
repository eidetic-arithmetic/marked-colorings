/-
A free starting graph of prescribed price, independent of the
relation to be imposed later. Every list on every marked site
can already be prescribed with its actual names.
-/
import FracDenom.TableSpread

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Girth Selection Swing

variable {f : ℕ → ℕ} {p L : ℕ}

structure Basis (f : ℕ → ℕ) : Prop where
  room : ∀ s, 3*s ≤ f s
  cost : Cost (fun s _ => f s)

theorem basis (hp : 0 < p) (L : ℕ) : Basis (Critical.budget p L) :=
  ⟨fun _ => by unfold Critical.budget; omega,Critical.standard hp L⟩

theorem Basis.seed (h : Basis f) (I : Type) [Fintype I] :
    ∃ D A B : ℕ, ∀ g : ℕ, ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (b : I → W),
      Frame H b g D ∧ Fintype.card W ≤ A*B^g ∧ Floor H f ∧
        ∀ s n, f s ≤ n → ∀ X : I → Palette n s, Supports H b X := by
  classical
  obtain ⟨V,i,G,x,y,hc,hd,hl⟩ := h.cost
  have he (s) := hl.minimum s (fun _ _ => le_rfl)
  have hf : Floor G f := fun s n hu => (he s).ge.trans hu.bound
  let R := arms I G x
  let d := Fintype.card (Room V I)
  let p := parameter d 1
  let D := d * limit p
  let b := Fintype.card I+1
  have hD : DegLE R d := fun _ => (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card
  have hp : 0 < p := by unfold p parameter; omega
  have hb : 0 < b := by omega
  have nt : Nontrivial (Room V I) := ⟨.inl x,.inl y,fun e => hd (Sum.inl.inj e)⟩
  refine ⟨D,d*(8*p)*b*(D+1),D+1,fun g => ?_⟩
  obtain ⟨H,hs,hm,hg,_⟩ := host (p := p) (by unfold p parameter; omega) hD (g+1) hb
  have hn := copies_pos hp hb d (g+1)
  have hu : Uniform R 1 H := of_links hs hD hn (by unfold p parameter; omega)
  have ht : Fintype.card I * (D+1)^g < copies p d (g+1) b := by
    apply lt_of_lt_of_le _ (copies_room hp ..)
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)).trans_le
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  obtain ⟨z,hz⟩ := spread hm ht (outer V)
  refine ⟨_,inferInstance,H,fun i => (outer V i,z i),
    ⟨hs.connected hp hn (arm_connected hc x I),hm,hg,hz⟩,?_,
    fun s n hr => hf.arms x I (hu.has.mp hr),?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    change d*copies p d (g+1) b ≤ d*(8*p)*b*(D+1)*(D+1)^g
    simp only [copies,D,pow_succ',mul_assoc,le_refl]
  intro s n hsn X
  obtain ⟨u,hu'⟩ := arm_lists (G := G)
    (foldPrice.le.mp ((he s).trans_le hsn)) ((h.room s).trans hsn) x X
  exact ⟨u.pull Prod.fst (fun _ _ e => hs.projects e),hu'⟩

theorem Basis.free (h : Basis f) (I : Type) [Fintype I] (t : ℕ) :
    Viable f t (fun _ : I → Palette (f t) t => True) := by
  obtain ⟨D,A,B,u⟩ := h.seed I
  refine ⟨D,A,B,fun g => ?_⟩
  obtain ⟨V,i,G,a,hg,hv,hf,j⟩ := u g
  exact ⟨V,i,G,a,hg,hv,hf,fun X => iff_true_intro (j _ _ le_rfl X),
    fun _ _ hs _ => j _ _ hs⟩

end FracDenom.Interpolation
