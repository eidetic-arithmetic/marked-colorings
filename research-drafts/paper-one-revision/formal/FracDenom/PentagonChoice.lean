/-
Nonzero winding forces at least one choice at each site.
Independence then forces the same singleton at every site.
-/
import FracDenom.PentagonAverage

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}

theorem proper_patch (e : Slot a ≃ Name a) {b : Site → Color} (hb : ∀ i, b i ≠ b (i+2)) :
    Proper (fun i => patch e i (b i)) := fun i => patch_disjoint e i (hb i)

theorem Test.short_steps (h : Test V) (e : Slot a ≃ Name a) (r : ℕ) :
    Steps (short V e r) := by
  intro j
  rw [short,short,← add_assoc]
  unfold next
  refine (h.close (proper_patch e (proper_pick (r+j))) (proper_patch e (proper_pick (r+j+1)))
    (S := {-(2*((r+j:ℕ):Site))-1}) ?_).trans (card_singleton _).le
  intro i hi
  have he : pick (r+j) i = pick (r+j+1) i := by
    rw [picker,← changes 0 (r+j) _ (by simpa using hi),← picker]
  rw [he]

theorem short_closed (V : Site → ListAt a → Prop) (e : Slot a ≃ Name a) (r : ℕ) :
    short V e r (3*(5*size a)) = short V e r 0 := by
  have hh : Function.Periodic (short V e r) (5*size 0) := by
    intro z
    rw [short,short,← add_assoc]
    simp_rw [pick_shift]
  rw [show 3*(5*size a) = size a * (5*size 0) by unfold size; ring]
  exact hh.nat_mul_eq _

def Forced (V : Site → ListAt a → Prop) (e : Slot a ≃ Name a) (q : Color) :=
  ∀ i c, V i (patch e i c) ↔ c = q

theorem Test.unique (h : Test V) (hp : ∀ i, ∃ c, V i (patch e i c)) :
    ∃ q, Forced V e q := by
  choose f hf using hp
  have he (i) (c) (hc : V i (patch e i c)) : c = f (i+2) :=
    by_contra fun hn => h.blocked (patch_disjoint e i hn) hc (hf (i+2))
  have step (i) : f i = f (i+2) := he _ _ (hf i)
  have same (i) : f i = f 0 := by
    have hh : ∀ j : Site, j = 0 ∨ j = 0+2 ∨ j = 0+2+2 ∨ j = 0+2+2+2 ∨ j = 0+2+2+2+2 :=
      by decide +kernel
    rcases hh i with rfl|rfl|rfl|rfl|rfl <;> simp only [← step]
  refine ⟨f 0,fun i c => ⟨fun hc => (he i c hc).trans (same _),?_⟩⟩
  rintro rfl
  rw [← same i]
  exact hf _

theorem Test.choose (h : Test V) (hw : winding (long V 1 r) (5*size a) ≠ 0) :
    ∃ e q, Forced V e q := by
  obtain ⟨e,he⟩ := h.three hw
  refine ⟨e,h.unique ?_⟩
  intro i
  by_contra! hn
  apply he
  apply fixed (i := i) (h.short_steps e r) _ (short_closed V e r)
  intro j
  unfold short
  rw [h.read (proper_patch _ (proper_pick _)),h.read (proper_patch _ (proper_pick _))]
  simp [hn]

end FracDenom.Pentagon
