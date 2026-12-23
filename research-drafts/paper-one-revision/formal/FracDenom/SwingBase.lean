/-
One extra payment on the first period separates the finite
prefix from the periodic tail. The ordinary price does not
depend on which exceptions are requested.
-/
import FracDenom.SwingSignal
import FracDenom.SwingPeak

open Finset
namespace FracDenom.Swing

variable {p r s : ℕ} {e : ℕ → ℕ} {E : Set ℕ}

def base (p s : ℕ) := (8*p+6)*s + 2*p*off p s + first p s

open Classical in
noncomputable def bill (p : ℕ) (E : Set ℕ) (s z : ℕ) :=
  base p s + if z = 0 ∧ s ∈ E then 1 else 0

theorem base_eq (p s : ℕ) (hs : p ∣ s) : base p s = (8*p+6)*s := by
  have hl := Nat.le_of_dvd (n := s) (m := p)
  have he : ¬(0 < s ∧ s < p) := fun h => h.2.not_ge (hl h.1 hs)
  simp [base,first,off,hs,he]

theorem base_le (p s : ℕ) : (8*p+6)*s ≤ base p s := by unfold base; omega

theorem base_strict (p s : ℕ) (h : ¬p ∣ s) (hp : 0 < p) :
    (8*p+6)*s < base p s := by
  simp only [base,off,h,ite_false,mul_one]
  omega

theorem backdrop (hp : 0 < p) : Cost (fun s _ => base p s) := by
  have h := Price.sum (univ : Finset (Fin (2*p))) (fun _ s => 3*s+off p s+s)
    (fun _ _ => (Price.period hp).add Price.one)
  convert (Cost.free.add (Price.early hp)).add h using 1
  funext s z
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold base
  ring

theorem Peak.early (h : Peak p r e) (hp : 0 < p) :
    Cost (fun s z => (8*p+6)*s+e s+first p s+(if z = 0 then first p s else 0)) := by
  convert ((Cost.early hp).add (Price.early hp)).add h.price using 1
  funext s z
  unfold charge
  ring

theorem Peak.late (h : Peak p r e) (hp : 0 < p) :
    Cost (fun s z => (8*p+6)*s+e s+(if z = 0 then off p s else 0)) := by
  convert ((Cost.period hp).add Price.three).add h.price using 1
  funext s z
  unfold charge
  ring

def earlySet (p r : ℕ) := {s : ℕ | s < p ∧ s%p = r}
def late (p r : ℕ) := {s : ℕ | p ≤ s ∧ s%p = r}

theorem Cost.once (hr : Away p r) : Cost (bill p (earlySet p r)) := by
  obtain ⟨e,h⟩ := peak hr
  have hp := hr.pos.trans hr.lt
  convert (backdrop hp).paste (h.early hp) using 1
  funext s z
  have he : s ∈ earlySet p r ↔ s < p ∧ s%p = r := Iff.rfl
  have hsmall := h.small s
  have hhigh := h.high s
  have := hr.pos
  by_cases hd : p ∣ s
  · have hh := Nat.mod_eq_zero_of_dvd hd
    have hh' : ¬ (0 < s ∧ s < p) := fun ht => ht.2.not_ge (Nat.le_of_dvd ht.1 hd)
    simp only [bill,he,max_def,base_eq p s hd,h.zero s hd,first,hh',ite_false,add_zero,ite_self]
    split_ifs <;> omega
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => hd (by rw [e]; exact dvd_zero _)
  simp only [bill,he,max_def,base,off,hd,ite_false,mul_one,first]
  split_ifs <;> omega

theorem Cost.tail (hr : Away p r) : Cost (bill p (late p r)) := by
  obtain ⟨e,h⟩ := peak hr
  have hp := hr.pos.trans hr.lt
  convert (backdrop hp).paste (h.late hp) using 1
  funext s z
  have he : s ∈ late p r ↔ p ≤ s ∧ s%p = r := Iff.rfl
  have hsmall := h.small s
  have hhigh := h.high s
  have := hr.pos
  by_cases hd : p ∣ s
  · have hh := Nat.mod_eq_zero_of_dvd hd
    simp only [bill,he,max_def,base_eq p s hd,h.zero s hd,off,hd,ite_true,add_zero,ite_self]
    split_ifs <;> omega
  have hs : 0 < s := Nat.pos_of_ne_zero fun e => hd (by rw [e]; exact dvd_zero _)
  simp only [bill,he,max_def,base,off,hd,ite_false,mul_one,first]
  split_ifs <;> omega

end FracDenom.Swing
