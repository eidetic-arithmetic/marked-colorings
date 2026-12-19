/-
A finite release test. A positive coefficient leaves a positive
remainder, so every strict sample retains positive slack.
-/
import FracDenom.FullSamples

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings

variable {M V : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    {p k L : ℕ} {G : SimpleGraph V} {a : M → V}

def Directions (p k : ℕ) (H : AddSubmonoid (Record M)) :=
  ∀ z, Valid p k z → ∃ d : ℕ, 0 < d ∧ d • z ∈ H

namespace Sample
variable {S : Word M → Prop} {x : Sample M}

theorem remainder (n d : ℕ) (hd : 0 < d) :
    ∃ r q : ℕ, n = r + q*d ∧ r ≤ d ∧ (0 < n → 0 < r) := by
  cases n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n =>
    refine ⟨n%d+1,n/d,?_,Nat.mod_lt n hd,by simp⟩
    rw [mul_comm (n/d),add_right_comm,Nat.mod_add_div]

theorem basis (p k : ℕ) (S : Word M → Prop) :
    ∃ F : Finset (Sample M), (∀ x ∈ F, Good p k S x) ∧
      ∀ y, Good p k S y → ∃ n : Sample M → ℕ, y = ∑ x ∈ F, n x • x := by
  obtain ⟨E,hE,hf⟩ := (AddSubmonoid.fg_iff _).mp (finite (p := p) (k := k) (S := S))
  let F := hf.toFinset
  have hF : AddSubmonoid.closure (F : Set (Sample M)) = space p k S := by
    simpa [F] using hE
  refine ⟨F,fun x hx => ?_,fun y hy => ?_⟩
  · change x ∈ space p k S
    rw [← hF]; exact AddSubmonoid.subset_closure hx
  · change y ∈ space p k S at hy
    rw [← hF,AddSubmonoid.mem_closure_finset] at hy
    exact ⟨hy.choose,hy.choose_spec.2.symm⟩

theorem release {F : Finset (Sample M)} (hF : ∀ x ∈ F, Good p k S x)
    (d : Sample M → ℕ) (hd : ∀ x, 0 < d x)
    (hl : ∑ x ∈ F, d x * grade x ≤ k*L)
    (he : Free G a p k L)
    (ht : ∀ x ∈ F, slack x = 0 → d x • x ∈ seen G a)
    (n : Sample M → ℕ) (hs : 0 < slack (∑ x ∈ F, n x • x)) :
    ∑ x ∈ F, n x • x ∈ seen G a := by
  classical
  choose r q hr hr' hp using fun x => remainder (n x) (d x) (hd x)
  let w := ∑ x ∈ F, r x • x
  have hw : w ∈ space p k S := AddSubmonoid.sum_mem _ fun x hx =>
    AddSubmonoid.nsmul_mem _ (hF x hx) _
  have hi : 0 < slack w := by
    simp only [slack,Sample,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hs
    obtain ⟨x,hx,hg⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs
    change 0 < w (some none)
    simp only [w,Sample,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (Nat.mul_pos (hp x (Nat.pos_of_mul_pos_right hg))
      (Nat.pos_of_mul_pos_left hg)).trans_le (single_le_sum (f := fun i =>
        r i * i (some none)) (fun _ _ => Nat.zero_le _) hx)
  have hgrade : grade w ≤ k*L := by
    simp only [w,grade,Sample,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact le_trans (sum_le_sum (fun x _ => Nat.mul_le_mul_right _ (hr' x))) hl
  have hx : ∑ x ∈ F, n x • x = w + ∑ x ∈ F, q x • (d x • x) := by
    unfold w
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [hr,add_smul,mul_smul]
  rw [hx]
  refine (seen G a).add_mem (short he hw hi hgrade) (AddSubmonoid.sum_mem _ ?_)
  intro x hx
  apply AddSubmonoid.nsmul_mem
  rcases (Nat.zero_le (slack x)).eq_or_lt with hz|hz
  · exact ht x hx hz.symm
  apply AddSubmonoid.nsmul_mem
  exact short he (hF x hx) hz (((Nat.le_mul_of_pos_left _ (hd x)).trans
    (single_le_sum (f := fun i => d i * grade i) (fun _ _ => Nat.zero_le _) hx)).trans hl)

theorem scale (d : ℕ) : grade (d • x) = d*grade x ∧ width (d • x) = d*width x ∧
    col (d • x) = d • col x := by
  refine ⟨rfl,?_,rfl⟩
  simp [width,col,mul_sum]

theorem periods (h : Ratio p k) {H : AddSubmonoid (Record M)} (hd : Directions p k H) :
    ∃ d : Sample M → ℕ, (∀ x, 0 < d x) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a : M → V),
    (∀ t z, (t,z) ∈ H → Seen G a (k*t) (p*t) z) →
    ∀ x, Good p k S x → slack x = 0 → d x • x ∈ seen G a := by
  classical
  have hh (x : Sample M) : ∃ d : ℕ, 0 < d ∧
      (Good p k S x → slack x = 0 → ∃ t, grade x = k*t ∧ width x = p*t ∧
        d • (t,col x) ∈ H) := by
    by_cases hi : Good p k S x ∧ slack x = 0
    · obtain ⟨t,hg,hw,hv⟩ := tight h hi.1 hi.2
      obtain ⟨d,hp,he⟩ := hd _ hv
      exact ⟨d,hp,fun _ _ => ⟨t,hg,hw,he⟩⟩
    · exact ⟨1,by decide,fun he hz => (hi ⟨he,hz⟩).elim⟩
  choose d hp he using hh
  refine ⟨d,hp,?_⟩
  intro V i j G a e x hx hz
  obtain ⟨t,hg,hw,hm⟩ := he x hx hz
  change Seen G a (grade (d x • x)) (width (d x • x)) (col (d x • x))
  obtain ⟨h₁,h₂,h₃⟩ := scale (x := x) (d x)
  rw [h₁,h₂,h₃,hg,hw,mul_left_comm (d x) k,mul_left_comm (d x) p]
  exact e (d x*t) _ hm

end Sample
end FracDenom.Tables
