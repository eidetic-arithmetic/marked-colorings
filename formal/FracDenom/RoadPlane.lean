/-
After deleting one old vertex, routes ending there become
pendant paths. Each can be drawn along any surviving edge
at its other endpoint.
-/
import FracDenom.RoadEar

open Finset SimpleGraph
namespace FracDenom.Roads
open PlanarEmbed PlanarTileGrid
variable {V E : Type} (R : Roads V E) {G : SimpleGraph V} {z : V}

def Ready (G : SimpleGraph V) (z : V) (S : Finset E) :=
  ∃ H : SimpleGraph R.Site, IsPlanar H ∧
    (∀ x y, G.Adj x y → H.Adj (.inl x) (.inl y)) ∧
    ∀ f ∈ S, ∀ i < R.len f, R.pt f i ≠ .inl z → R.pt f (i+1) ≠ .inl z →
      H.Adj (R.pt f i) (R.pt f (i+1))

variable [Fintype V] [Fintype E]
variable (hp : IsPlanar G) (hn : ∀ e, 0 < R.num e)
    (hw : ∀ e, ∃ w, G.Adj (R.src e) w ∧ (R.dst e ≠ z → R.dst e = w))
include hp hn hw

theorem ready (S : Finset E) : R.Ready G z S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let emb : V ↪ R.Site := ⟨Sum.inl,Sum.inl_injective⟩
    exact ⟨_,isPlanar_map G emb hp,fun _ _ e => (map_adj ..).mpr ⟨_,_,e,rfl,rfl⟩,by simp⟩
  | @insert e S h ih =>
    obtain ⟨H,hH,ha,hb⟩ := ih
    obtain ⟨w,he,eq⟩ := hw e
    let a : R.Site := .inl (R.src e)
    let b : R.Site := .inl w
    have he' : H.Adj a b := ha _ _ he
    let T := Ear.graph H a b (R.num e)
    have ht : IsPlanar T := Ear.plane hH he' (hn e)
    refine ⟨T.comap (R.redirect e),plane_of_injection ht _ (R.redirect_injective e)
      (fun _ _ h => h),?_,?_⟩
    · intro x y hx
      change T.Adj (R.redirect e (.inl x)) (R.redirect e (.inl y))
      rw [redirect_old,redirect_old]
      exact (Ear.includeOld H a b _).map_adj (ha _ _ hx)
    intro f hf i hi hx hy
    change T.Adj (R.redirect e (R.pt f i)) (R.redirect e (R.pt f (i+1)))
    rcases mem_insert.mp hf with rfl|hf
    · rw [R.redirect_path eq hi.le hx,R.redirect_path eq hi hy]
      exact Ear.joined he'.ne H (Nat.le_of_lt_succ hi)
    have hne : f ≠ e := fun he => h (he ▸ hf)
    rw [redirect_other _ hne,redirect_other _ hne]
    exact (Ear.includeOld H a b _).map_adj (hb f hf i hi hx hy)

theorem planar_off :
    ∃ H : SimpleGraph R.Site, IsPlanar H ∧
      ∀ x y, x ≠ Sum.inl z → y ≠ Sum.inl z → R.graph.Adj x y → H.Adj x y := by
  obtain ⟨H,hH,_,he⟩ := R.ready hp hn hw univ
  refine ⟨H,hH,?_⟩
  rintro x y hx hy ⟨f,i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact he _ (mem_univ _) _ hi hx hy
  exact (he _ (mem_univ _) _ hi hy hx).symm

end FracDenom.Roads
