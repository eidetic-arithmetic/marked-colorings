/-
First vary the order of the active letters while keeping the reference letter fixed.
-/
import FracDenom.OrbitWindowSwap

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}
variable {U : Site p → ListAt p a → Prop} {f : Slot p a ≃ Name p a} {q : Color p}
open Pentagon (exchange)

def play (e : Slot p a ≃ Name p a) (π : Equiv.Perm (Color p)) : Slot p a ≃ Name p a :=
  (Equiv.sumCongr π (Equiv.refl _)).trans e

def shuffled (π : Equiv.Perm (Color p)) (X : Active p) : Active p :=
  ⟨X.val.map π.toEmbedding,by rw [card_map,X.property]⟩

theorem play_patch (e : Slot p a ≃ Name p a) (π : Equiv.Perm (Color p)) (i : Site p)
    (X : Active p) :
    patch (play e π) i X = patch e i (shuffled π X) := by
  apply Subtype.ext
  ext x
  obtain ⟨c|w,rfl⟩ := (play e π).surjective x
  · rw [active]
    change _ ↔ e (.inl (π c)) ∈ _
    exact ((active e i (shuffled π X) (π c)).trans (mem_map' π.toEmbedding)).symm
  rw [bin]
  exact (bin e i (shuffled π X) w).symm

theorem play_mul (e : Slot p a ≃ Name p a) (π g : Equiv.Perm (Color p)) :
    play e (π*g) = play (play e π) g := by ext (x|x) <;> rfl

theorem play_one (e : Slot p a ≃ Name p a) : play e 1 = e := by ext (x|x) <;> rfl

theorem Chosen.swap (hc : Chosen V e q) (v : Test V)
    (k : Color p) (hk : k ≠ q) (hk' : k+1 ≠ q) :
    Chosen V (play e (Equiv.swap k (k+1))) q := by
  apply v.force
  intro i y hi
  by_contra hn
  obtain ⟨z,hz,ht⟩ := swap_window hn hk hk'
  rw [play_patch] at hi
  apply v.blocked (edges i) (patch_disjoint _ (edges i) ?_) hi ((hc _ z).mpr hz)
  rw [Finset.disjoint_left]
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
  exact ht _ hw

theorem Chosen.order (hc : Chosen V e q) (v : Test V)
    (π : Equiv.Perm (Color p)) (he : π q = q) : Chosen V (play e π) q := by
  let P : Equiv.Perm (Color p) → Prop := fun g => Chosen V (play e g) q
  have step (k : Color p) (hk : k ≠ q) (hl : k+1 ≠ q) : exchange P k (k+1) := by
    apply OddPal.step_exchange
    intro g hg
    unfold P
    rw [play_mul]
    exact Chosen.swap hg v k hk hl
  apply (OddPal.fix_all (off_path step) π he).mp
  unfold P
  rwa [play_one]

theorem front_full (i : Color p) : i-1 ∉ arc p.m i := by
  rw [Rings.mem_val,show i-1-i= -(1:Color p) by abel,
    show -(1:Color p) = ↑(p.n-1) by
      rw [Nat.cast_sub (by have := p.right.three; omega),ZMod.natCast_self,Nat.cast_one,zero_sub],
    ZMod.val_natCast_of_lt (by have := p.right.three; omega)]
  have := p.right.room
  omega

theorem window_form (q : Color p) (X : Active p) :
    ∃ (π : Equiv.Perm (Color p)) (y : Color p), π q = q ∧ shuffled π (windowAt y) = X := by
  obtain ⟨y,π,he,hv⟩ : ∃ (y : Color p) (π : Equiv.Perm (Color p)), π q = q ∧
      ∀ z, π z ∈ X.val ↔ z ∈ arc p.m y := by
    by_cases hx : q ∈ X.val
    · exact ⟨q,Pentagon.marked_relabel ((windowAt q).property.trans X.property.symm)
        (self_mem p.right.den _) hx⟩
    have ha : q ∉ arc p.m (q+1) := by
      have ht := front_full (q+1)
      rw [add_sub_cancel_right] at ht; exact ht
    obtain ⟨g,hg,ht⟩ := Pentagon.marked_relabel (A := (arc p.m (q+1))ᶜ) (D := X.valᶜ)
      (by rw [card_compl,card_compl,arc_card (by have := p.right.room; omega),X.property])
      (mem_compl.mpr ha) (mem_compl.mpr hx)
    exact ⟨q+1,g,hg,by simpa only [mem_compl,not_iff_not] using ht⟩
  refine ⟨π,y,he,Subtype.ext ?_⟩
  ext z
  obtain ⟨u,rfl⟩ := π.surjective z
  exact (mem_map' π.toEmbedding).trans (hv u).symm

theorem Chosen.full (hc : Chosen V e q) (v : Test V) : Forced V e q := by
  intro i X
  obtain ⟨π,y,he,rfl⟩ := window_form q X
  rw [← play_patch,hc.order v π he i y]
  have hv : π q ∈ (shuffled π (windowAt y)).val ↔ q ∈ arc p.m y := mem_map' π.toEmbedding
  rwa [he,iff_comm] at hv

end FracDenom.Orbit
