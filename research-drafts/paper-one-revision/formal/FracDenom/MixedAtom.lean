/-
Exact surgery on the tight monoid at an arbitrary price.
Every surviving nonzero additive submonoid is possible, with
a one-name penalty precisely on the other tight folds.
-/
import FracDenom.MixedUnit
import FracDenom.AtomLaw

open Finset SimpleGraph
namespace FracDenom.Mixed
open Swing Atoms Interpolation

variable {f : ℕ → ℕ} {p k s t d : ℕ} {h : Base f p k} {T : AddSubmonoid ℕ}

open scoped Classical in
noncomputable def edit (h : Base f p k) (S : Set ℕ) (s : ℕ) :=
  f s + if s ∈ h.tight ∧ s ∉ S then 1 else 0

theorem one (h : Base f p k) (S : Set ℕ) (s : ℕ) :
    f s ≤ edit h S s ∧ edit h S s ≤ f s+1 := by unfold edit; split <;> omega

theorem equal (h : Base f p k) (S : Set ℕ) (s : ℕ) :
    edit h S s = f s ↔ (s ∈ h.tight → s ∈ S) := by
  classical
  by_cases e : s ∈ h.tight <;> simp [edit,e]

theorem kept_price (h : Base f p k) (hd : 0 < d) (he : d ∈ T) :
    Price (edit h (T : Set ℕ)) := by
  have hm : Antitone (fun _ : Finset Empty => T) := fun _ _ _ => le_rfl
  obtain ⟨V,i,G,a,_,u⟩ := weak (keep h hm hd he Empty)
  refine ⟨V,i,G ∅,fun s => price (u ∅) h.scale s (one h _ s).1 (one h _ s).2 ?_⟩
  rw [equal]
  exact ⟨fun ⟨_,hx⟩ => hx,fun hx => ⟨Empty.elim,hx⟩⟩

theorem edit_iff (h : Base f p k) (S : Set ℕ) :
    Price (edit h S) ↔ ∃ T : AddSubmonoid ℕ, (∃ d, 0 < d ∧ d ∈ T) ∧
      ∀ s, s ∈ T ↔ s ∈ h.tight ∧ s ∈ S := by
  constructor
  · intro hg
    let b := retained h hg (fun s => (one h S s).1) (fun s => (one h S s).2)
    refine ⟨b.tight,b.touch,fun s => ?_⟩
    rw [retain_iff h b (fun s => (one h S s).1),equal]
    tauto
  rintro ⟨U,⟨d,hd,he⟩,hu⟩
  convert kept_price h hd he using 1
  funext s
  have e : edit h S s = f s ↔ edit h U s = f s := by
    rw [equal,equal]
    change _ ↔ (s ∈ h.tight → s ∈ U)
    rw [hu]; tauto
  have := one h S s
  have := one h (U : Set ℕ) s
  omega

theorem delete (h : Base f p k) (ht : 0 < t) (ha : Atom h.tight t) :
    Price (bump f t) := by
  let T : AddSubmonoid ℕ :=
    { carrier := {s | s ∈ h.tight ∧ s ≠ t}
      zero_mem' := ⟨h.tight.zero_mem,ht.ne⟩
      add_mem' := by
        intro a b ea eb
        refine ⟨h.tight.add_mem ea.1 eb.1,fun e => ?_⟩
        rcases ha.2 a ea.1 b eb.1 e with rfl|rfl
        · exact eb.2 (by simpa using e)
        · exact ea.2 (by simpa using e) }
  have he : t+t ∈ T := ⟨h.tight.add_mem ha.1 ha.1,by omega⟩
  convert kept_price h (Nat.add_pos_left ht t) he using 1
  funext s
  have hu : s ∈ (T : Set ℕ) ↔ s ∈ h.tight ∧ s ≠ t := Iff.rfl
  by_cases eq : s = t
  · subst s; simp [bump,edit,hu,ha.1]
  by_cases hv : s ∈ h.tight <;> simp [bump,edit,hu,eq,hv]

theorem atom (h : Base f p k) (ht : 0 < t) (he : t ∈ h.tight) :
    Price (bump f t) ↔ Atom h.tight t := by
  refine ⟨fun u => ⟨he,?_⟩,delete h ht⟩
  intro a ea b eb e
  by_contra! hh
  have hu := Nat.mul_lt_mul_of_pos_left
    (raised u (Nat.pos_of_ne_zero hh.1) (Nat.pos_of_ne_zero hh.2) e.symm) h.den
  rw [← h.on.mp he,mul_add,← h.on.mp ea,← h.on.mp eb,← mul_add,e] at hu
  exact lt_irrefl _ hu

end FracDenom.Mixed
