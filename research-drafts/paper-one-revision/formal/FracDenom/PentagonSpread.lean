/-
A choice survives a change of context if each site retains
an unchanged site at distance at most one.
-/
import FracDenom.PentagonChoice

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}
variable {U : Site → ListAt a → Prop} {f : Slot a ≃ Name a} {q : Color}

def paint (q : Color) (i j : Site) : Color :=
  if j = i then q else if j = i+2 ∨ j = i+1 then q+1 else q-1

set_option maxHeartbeats 800000 in
theorem paint_spec : ∀ (q : Color) (i j : Site),
    paint q i j ≠ paint q i (j+2) ∧ (paint q i j = q ↔ j = i) := by decide +kernel

theorem Test.force (h : Test V) (he : ∀ i c, V i (patch e i c) → c = q) :
    Forced V e q := by
  refine fun i c => ⟨he i c,?_⟩
  rintro rfl
  obtain ⟨j,hj⟩ := h.hits (proper_patch e (fun j => (paint_spec c i j).1))
  have hm := he _ _ hj
  have hji := (paint_spec c i j).2.mp hm
  subst j
  rwa [hm] at hj

theorem Forced.spread (hh : Forced U e q) (h : Test V)
    (hc : ∀ i : Site, ∃ j, (j = i ∨ j = i+2 ∨ i = j+2) ∧
      ∀ c, U j (patch e j c) ↔ V j (patch f j c)) : Forced V f q := by
  apply h.force
  intro i c hi
  obtain ⟨j,hj,he⟩ := hc i
  have hu := (he q).mp ((hh j q).mpr rfl)
  rcases hj with rfl|rfl|rfl
  · exact (hh _ c).mp ((he c).mpr hi)
  · exact by_contra fun hn => h.blocked (patch_disjoint _ _ hn) hi hu
  exact by_contra fun hn => h.blocked (patch_disjoint _ _ (Ne.symm hn)) hu hi

theorem Forced.site (hh : Forced U e q) (h : Test V)
    (hc : ∀ i j : Site, i ≠ j → (∀ X, U i X ↔ V i X) ∨ (∀ X, U j X ↔ V j X)) :
    Forced V e q := by
  apply hh.spread h
  intro i
  rcases hc i (i+2) ((show ∀ i : Site, i ≠ i+2 by decide +kernel) _) with hi|hi
  · exact ⟨i,Or.inl rfl,fun _ => hi _⟩
  exact ⟨i+2,Or.inr (Or.inl rfl),fun _ => hi _⟩

end FracDenom.Pentagon
