/-
Convert the active relation into equality by duplication.
At other prices it suffices to send each copy to its assigned
endpoint list, since these two lists are close.
-/
import FracDenom.LowSignal

open SimpleGraph Finset
namespace FracDenom.Low
open Interpolation Switch

variable {f : ℕ → ℕ} {t n g d k e m l : ℕ}

theorem doubled {R : Palette n t → Palette n t → Prop} (h : Active R) (hn : 2*t < n)
    (x : Palette n t) (X : Bool → Palette n t) :
    (∃ Y : Twice n t → Palette n t,
      (∀ i j, R i.1 j.1 → R (Y i) (Y j)) ∧ Y ∘ Prod.mk x = X) ↔ binary Eq X := by
  classical
  constructor
  · rintro ⟨Y,hy,rfl⟩
    have hh := near_rigid (X := x) (f := fun z => Y (z,false))
      (g := fun z => Y (z,decide (z = x))) hn h.symmetry h.loopless h.nonempty
      (fun _ _ e => hy _ _ e) (fun _ _ e => hy _ _ e) (fun y he => by simp [he])
    simpa [binary] using hh
  intro he
  obtain ⟨p,hp⟩ := transitive x (X false)
  refine ⟨fun y => permute p y.1,fun _ _ r => h.symmetry p _ _ r,?_⟩
  funext i
  cases i
  · exact hp
  exact hp.trans he

theorem either {X : Bool → Palette n t} (h : near (X false) (X true)) (i j : Bool) :
    near (X i) (X j) := by
  cases i <;> cases j
  · exact near_self _
  · exact h
  · exact Close.symm h (X false).property (X true).property
  exact near_self _

theorem local_eq (h : Scale f k) (ht : 0 < t)
    (u : FreeAt f (Twice (f t) t) g d m)
    {R : Binary f t} (v : Local f t (g+1) e l R) (hr : Active R) :
    Local f t g (d+pairs (f t) t*e) (m+pairs (f t) t*l) Eq := by
  classical
  have hn := h.strict ht
  obtain ⟨x⟩ := palette_nonempty (show t ≤ f t by omega)
  let S := fun i j : Twice (f t) t => R i.1 j.1
  obtain ⟨V,i,G,a,hg,hv,_,ha,hs⟩ := system u v S (fun i => hr.loopless i.1)
  have hi : Function.Injective (Prod.mk x : Bool → Twice (f t) t) :=
    fun _ _ h => congrArg Prod.snd h
  refine ⟨V,i,G,_,hg.thin hi,hv,?_,?_⟩
  · intro X
    simp only [supports_thin,ha,S,doubled hr hn]
  intro s n hl hu X he
  exact supports_thin.mpr ⟨fun i => X i.2,hs hl hu _ (fun i j _ => either he i.2 j.2),rfl⟩

theorem local_supply (h : Scale f k) (ht : 0 < t) (hp : Swing.Price (bump f t)) :
    ∃ d A B : ℕ, ∀ g : ℕ, Local f t g d (A*B^g) Eq := by
  obtain ⟨d,a,b,hb⟩ := seed h (Twice (f t) t)
  obtain ⟨e,A,B,hk⟩ := signal h hp
  let w := pairs (f t) t
  refine ⟨d+w*e,a+w*(A*B),max b B,fun g => ?_⟩
  obtain ⟨R,hr,hu⟩ := hk (g+1)
  obtain ⟨V,i,G,u,hg,hv,he⟩ := local_eq h ht (d := d) (m := a*b^g) (hb g) hu hr
  exact ⟨V,i,G,u,hg,hv.trans (merge_size ..),he⟩

end FracDenom.Low
