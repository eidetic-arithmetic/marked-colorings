/-
A disjoint pair of lists pays one additional symbol precisely
outside a nonzero additive monoid. Closing the pair gives the
corresponding ordinary graph price.
-/
import FracDenom.SwingPaste
import FracDenom.ParitySignal

open Finset SimpleGraph
namespace FracDenom.Swing
open Parity

variable {p : ℕ} {F : ℕ → ℕ → ℕ} {d : ℕ → ℕ}

def first (p s : ℕ) := if 0 < s ∧ s < p then 1 else 0
def off (p s : ℕ) := if p ∣ s then 0 else 1
def charge (d : ℕ → ℕ) (s z : ℕ) := 3*s + if z = 0 then d s else 0

theorem Cost.close (h : Cost F) : Price (fun s => F s 0) := by
  obtain ⟨V,i,G,x,y,_,hd,he⟩ := h
  exact ⟨_,i,_,he.edge hd⟩

theorem Cost.signal (T : AddSubmonoid ℕ) (hp : 0 < p) (ht : p ∈ T)
    (hd : ∀ s, d s ≤ 1) (he : ∀ s, d s = 0 ↔ s ∈ T) : Cost (charge d) := by
  obtain ⟨C,_⟩ := catalog (show T ≤ ⊤ from le_top) hp ht
  let B := (C.full ∪ C.extra).sup id
  obtain ⟨N,hn⟩ := exists_nat_ge (Tray.budgetN C.cost 1 B p)
  obtain ⟨V,i,j,G,x,y,_,h⟩ := C.signal hp ht
    (fun _ hm => le_sup (f := id) (mem_union.mpr (Or.inl hm)))
    (fun _ hm => le_sup (f := id) (mem_union.mpr (Or.inr hm))) hn
  refine ⟨_,i,G,x,y,(h 0).connected,(h 0).distinct,?_⟩
  intro s z n
  have hz := hd s
  constructor
  · intro hw
    obtain ⟨A,l,k,u,hu,hu'⟩ := hw
    have hl := (h s).low s
    have hle : foldPrice G s ≤ n := HasFold.bound ⟨A,l,hu,⟨u⟩⟩
    have hm : z ≤ s := (show u.joint x y = z from hu' ()).symm.trans_le (u.joint_le _ _)
    refine ⟨hm,?_⟩
    unfold charge
    split
    · rename_i he'
      by_cases hn' : n = 3*s
      · have hf := ((h s).tight s z).mp ⟨A,l,k,u,hu.trans hn',hu'⟩
        rw [(he s).mpr (hf.2.2 he')]
        omega
      omega
    omega
  · rintro ⟨hz',ha⟩
    unfold charge at ha
    by_cases hb : z = 0 → s ∈ T
    · exact pairCount.pad (((h s).tight s z).mpr ⟨hz',trivial,hb⟩) (by omega)
    have hs : 0 < s := Nat.pos_of_ne_zero fun e => hb (fun _ => e ▸ T.zero_mem)
    have he' := he s
    exact pairCount.pad ((h s).spare s hs le_rfl z hz') (by split_ifs at ha <;> grind)

theorem Cost.free : Cost (fun s _ => 3*s) := by
  have ht : Cost (charge (fun _ => 0)) := Cost.signal ⊤ (by decide : 0 < 1) trivial
    (by simp) (fun _ => iff_of_true rfl trivial)
  convert ht using 1
  funext s z
  simp [charge]

theorem Cost.early (hp : 0 < p) : Cost (charge (first p)) := by
  let T : AddSubmonoid ℕ := {
    carrier := {s | s = 0 ∨ p ≤ s}
    zero_mem' := Or.inl rfl
    add_mem' := by simp only [Set.mem_ofPred_eq]; intros; omega }
  refine signal T hp (Or.inr le_rfl) (fun s => ?_) (fun s => ?_)
  · unfold first; split <;> omega
  change first p s = 0 ↔ s = 0 ∨ p ≤ s
  unfold first
  split <;> omega

theorem Cost.period (hp : 0 < p) : Cost (charge (off p)) := by
  let T : AddSubmonoid ℕ := {
    carrier := {s | p ∣ s}
    zero_mem' := dvd_zero _
    add_mem' := dvd_add }
  refine signal T hp (dvd_refl _) (fun s => ?_) (fun s => ?_)
  · unfold off; split <;> omega
  change off p s = 0 ↔ p ∣ s
  simp [off]

theorem Price.early (hp : 0 < p) : Price (fun s => 3*s+first p s) := by
  simpa [charge] using (Cost.early hp).close

theorem Price.period (hp : 0 < p) : Price (fun s => 3*s+off p s) := by
  simpa [charge] using (Cost.period hp).close

theorem Price.three : Price (fun s => 3*s) := Cost.free.close

end FracDenom.Swing
