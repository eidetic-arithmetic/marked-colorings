/-
Reuse an attachment of a path along an edge. All vertices of
a selected route except possibly the last are sent to that path.
-/
import FracDenom.RoadGraph
import FracDenom.EarPlane

open SimpleGraph
namespace FracDenom.Roads
open PlanarEmbed
open Classical
noncomputable section

variable {V E W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem plane_of_injection (h : IsPlanar H) (p : V → W) (hi : Function.Injective p)
    (he : ∀ ⦃x y⦄, G.Adj x y → H.Adj (p x) (p y)) : IsPlanar G := by
  obtain ⟨f,hf,hv,hs⟩ := h
  exact ⟨f ∘ p,hf.comp hi,
    fun _ _ _ e a b => hv _ _ _ (he e) (hi.ne a) (hi.ne b),
    fun _ _ _ _ e g a b c d => hs _ _ _ _ (he e) (he g) (hi.ne a) (hi.ne b) (hi.ne c) (hi.ne d)⟩

variable (R : Roads V E) {e f : E} {j : ℕ}

def redirect (e : E) (x : R.Site) : Ear.Vertex R.Site (R.num e) :=
  if h : ∃ i, x = Sum.inr ⟨e,i⟩ then .inr h.choose else .inl x

theorem stay {x : R.Site} (h : ∀ i, x ≠ Sum.inr ⟨e,i⟩) :
    R.redirect e x = .inl x := by
  unfold redirect
  rw [dite_eq_right (not_exists.mpr h)]

@[simp] theorem redirect_old (e : E) (x : V) : R.redirect e (.inl x) = .inl (.inl x) :=
  R.stay (by simp)

theorem redirect_other (he : f ≠ e) (j : ℕ) :
    R.redirect e (R.pt f j) = .inl (R.pt f j) :=
  R.stay (fun _ h => he (R.inner h).1)

theorem redirect_injective (e : E) : Function.Injective (R.redirect e) := by
  intro x y h
  unfold redirect at h
  split_ifs at h with hx hy hy
  · rw [hx.choose_spec,hy.choose_spec,Sum.inr.inj h]
  exact Sum.inl.inj h

theorem redirect_path {z w : V} (hw : R.dst e ≠ z → R.dst e = w)
    (hj : j ≤ R.len e) (hz : R.pt e j ≠ .inl z) :
    R.redirect e (R.pt e j) = Ear.row (Sum.inl (R.src e) : R.Site) (.inl w) (R.num e) j := by
  by_cases h : j = 0
  · subst j; rw [Ear.start,R.start,redirect_old]
  by_cases h' : j = R.len e
  · subst j
    rw [R.finish] at hz
    rw [R.finish,redirect_old,hw (by simpa using hz),len,Ear.finish]
  have hu : j ≤ R.num e := by unfold len at *;omega
  let a : Fin (R.num e) := ⟨j-1,by omega⟩
  have ha : a.val+1 = j := Nat.sub_add_cancel (by omega)
  rw [← ha,R.interior,Ear.at_new]
  unfold redirect
  split
  · rename_i hh
    exact congrArg Sum.inr (show hh.choose = a by simp)
  rename_i hh; exact (hh ⟨a,rfl⟩).elim

end
end FracDenom.Roads
