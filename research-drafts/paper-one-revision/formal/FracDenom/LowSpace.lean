/-
At a fixed price strictly above two, a fixed number of exchanges
of capacity n-2s suffice to connect arbitrary endpoint lists.
-/
import FracDenom.ErasureTest

open SimpleGraph Finset
namespace FracDenom.Low
open Swing Rings Switch Interpolation

variable {k a b n s m : ℕ} {f j : ℕ → ℕ}

structure Scale (f : ℕ → ℕ) (k : ℕ) : Prop where
  fits : Price f
  pos : 0 < k
  slope : ∀ s, (2*k+1)*s ≤ k*f s

theorem scale (hf : Price f) (hr : Ratio a b) (hl : ∀ s, a*s ≤ b*f s) :
    Scale f b :=
  ⟨hf,hr.den,fun s => (Nat.mul_le_mul_right _ hr.room).trans (hl s)⟩

theorem Scale.larger (h : Scale f k) (he : Price j) (hu : ∀ s, f s ≤ j s) :
    Scale j k :=
  ⟨he,h.pos,fun s => (h.slope s).trans (Nat.mul_le_mul_left _ (hu s))⟩

theorem Scale.room (h : Scale f k) (s : ℕ) : 2*s ≤ f s := by
  have hl := h.slope s
  rw [add_mul,one_mul,mul_comm 2 k,mul_assoc] at hl
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right ..).trans hl) h.pos

theorem Scale.strict (h : Scale f k) (hs : 0 < s) : 2*s < f s := by
  have hl := h.slope s
  rw [add_mul,one_mul,mul_comm 2 k,mul_assoc] at hl
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (Nat.lt_add_of_pos_right hs) hl)

theorem Scale.cap (h : Scale f k) (hn : f s ≤ n) : s ≤ k*(n-2*s) := by
  have hl := (h.slope s).trans (Nat.mul_le_mul_left k hn)
  rw [add_mul,one_mul,mul_comm 2 k,mul_assoc] at hl
  rw [Nat.mul_sub]
  omega

theorem Scale.source (h : Scale f k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Nontrivial V ∧ G.Connected ∧ ∀ s, foldPrice G s = f s := by
  obtain ⟨p,_,hp⟩ := Erasure.choose_step h.fits 0
  have hr : Ratio (2*k+1) k := ⟨h.pos,by omega,by simp⟩
  have he := (Erasure.recognizes hp h.slope).mp h.fits
  refine ⟨_,inferInstance,_,?_,Palettes.connected hr _,he⟩
  apply Fintype.one_lt_card_iff_nontrivial.mp
  have hl := (HasFold.each (Erasure.product hp (Erasure.none p) h.slope) 1).bound
  rw [he,one_mul] at hl
  exact Nat.lt_of_le_of_lt (by decide : 1 ≤ 2*1) ((h.strict Nat.one_pos).trans_le hl)

def near (X Y : Palette n s) := Close X.val Y.val (n-2*s)

theorem nearby (hn : 2*s ≤ n) {X Y : Palette n s} (h : near X Y) :
    ∃ Z : Palette n s, Disjoint Z.val X.val ∧ Disjoint Z.val Y.val := by
  have ht : s ≤ (X.val ∪ Y.val)ᶜ.card := by
    have := Close.union h Y.property
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨Z,hz,hc⟩ := exists_subset_card_eq ht
  exact ⟨⟨Z,hc⟩,disjoint_left.mpr (fun _ hu hv => mem_compl.mp (hz hu) (mem_union_left _ hv)),
    disjoint_left.mpr (fun _ hu hv => mem_compl.mp (hz hu) (mem_union_right _ hv))⟩

theorem near_self (X : Palette n s) : near X X := by simp [near,Close]

theorem reach (h : Scale f k) (hn : f s ≤ n) (X Y : Palette n s) :
    Close X.val Y.val (k*(n-2*s)) :=
  (card_le_card sdiff_subset).trans (X.property.trans_le (h.cap hn))

end FracDenom.Low
