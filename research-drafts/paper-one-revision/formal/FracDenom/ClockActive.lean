/-
First vary the order of the active letters while keeping the reference letter fixed.
-/
import FracDenom.ClockWindowSwap

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}

def play (e : Slot h a ≃ Name h a) (p : Equiv.Perm (Color h)) : Slot h a ≃ Name h a :=
  (Equiv.sumCongr p (Equiv.refl _)).trans e

def shuffled (p : Equiv.Perm (Color h)) (X : Active h) : Active h :=
  ⟨X.val.map p.toEmbedding,by rw [card_map,X.property]⟩

theorem play_patch (e : Slot h a ≃ Name h a) (p : Equiv.Perm (Color h)) (i : Site h)
    (X : Active h) :
    patch (play e p) i X = patch e i (shuffled p X) := by
  apply Subtype.ext
  ext x
  obtain ⟨c|w,rfl⟩ := (play e p).surjective x
  · rw [active]
    change _ ↔ e (.inl (p c)) ∈ _
    exact ((active e i (shuffled p X) (p c)).trans (mem_map' p.toEmbedding)).symm
  rw [bin]
  exact (bin e i (shuffled p X) w).symm

theorem play_mul (e : Slot h a ≃ Name h a) (p g : Equiv.Perm (Color h)) :
    play e (p*g) = play (play e p) g := by ext (x|x) <;> rfl

theorem play_one (e : Slot h a ≃ Name h a) : play e 1 = e := by ext (x|x) <;> rfl

theorem Chosen.swap (hc : Chosen V e q) (v : Test V)
    (k : Color h) (hk : k ≠ q) (hk' : k+1 ≠ q) :
    Chosen V (play e (Equiv.swap k (k+1))) q := by
  apply v.force
  intro i y hi
  by_contra hn
  have hp := v.wide
  obtain ⟨z,hz,ht⟩ := swap_window (by omega : 0 < h-1) hn hk hk'
  rw [play_patch] at hi
  apply v.blocked (patch_disjoint (by omega) _ i ?_) hi ((hc _ z).mpr hz)
  rw [Finset.disjoint_left]
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
  exact ht _ hw

theorem Chosen.order (hc : Chosen V e q) (v : Test V)
    (p : Equiv.Perm (Color h)) (he : p q = q) : Chosen V (play e p) q := by
  let P : Equiv.Perm (Color h) → Prop := fun g => Chosen V (play e g) q
  have step (k : Color h) (hk : k ≠ q) (hl : k+1 ≠ q) : exchange P k (k+1) := by
    apply step_exchange
    intro g hg
    unfold P
    rw [play_mul]
    exact Chosen.swap hg v k hk hl
  apply (fix_all (off_path step) p he).mp
  unfold P
  rwa [play_one]

theorem window_form (hp : 3 ≤ h) (q : Color h) (X : Active h) :
    ∃ (p : Equiv.Perm (Color h)) (y : Color h), p q = q ∧ shuffled p (windowAt y) = X := by
  obtain ⟨y,p,he,hv⟩ : ∃ (y : Color h) (p : Equiv.Perm (Color h)), p q = q ∧
      ∀ z, p z ∈ X.val ↔ z ∈ arc (h-1) y := by
    by_cases hx : q ∈ X.val
    · exact ⟨q,Pentagon.marked_relabel ((windowAt q).property.trans X.property.symm)
        (self_mem (by omega) _) hx⟩
    have ha : q ∉ arc (h-1) (q+1) := by
      have ht := front_full (h := h-1) (q+1)
      rw [add_sub_cancel_right] at ht; exact ht
    obtain ⟨g,hg,ht⟩ := Pentagon.marked_relabel (A := (arc (h-1) (q+1))ᶜ) (D := X.valᶜ)
      (by rw [card_compl,card_compl,arc_card (by unfold period; omega),X.property])
      (mem_compl.mpr ha) (mem_compl.mpr hx)
    exact ⟨q+1,g,hg,by simpa only [mem_compl,not_iff_not] using ht⟩
  refine ⟨p,y,he,Subtype.ext ?_⟩
  ext z
  obtain ⟨u,rfl⟩ := p.surjective z
  exact (mem_map' p.toEmbedding).trans (hv u).symm

theorem Chosen.full (hc : Chosen V e q) (v : Test V) : Forced V e q := by
  intro i X
  obtain ⟨p,y,he,rfl⟩ := window_form v.wide q X
  rw [← play_patch,hc.order v p he i y]
  have hv : p q ∈ (shuffled p (windowAt y)).val ↔ q ∈ arc (h-1) y := mem_map' p.toEmbedding
  rwa [he,iff_comm] at hv

end FracDenom.OddPal
