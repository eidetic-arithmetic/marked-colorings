/-
Extend a finite table by declaring all larger degrees admissible.
Finite generation follows by splitting off a single block at a time.
-/
import FracDenom.DiagramIff

namespace FracDenom.Diagram

variable {m H : ℕ} {J : Type}

def Fits (p : Data m) := ∀ i, p.2 i ≤ p.1

lemma Fits.add {p q : Data m} (hp : Fits p) (hq : Fits q) : Fits (p+q) :=
  fun i => Nat.add_le_add (hp i) (hq i)

/-- The part of the predicate outside the admissible box or
at degrees at least H is ignored. -/
structure Table (P : Finset J → Data m → Prop) (H : ℕ) : Prop where
  zero : ∀ T, P T 0
  sum : ∀ T p q, Fits p → Fits q → P T p → P T q →
    p.1+q.1 < H → P T (p+q)
  antitone : ∀ ⦃T U⦄, T ⊆ U → ∀ p, Fits p → p.1 < H → P U p → P T p

variable {P : Finset J → Data m → Prop} (h : Table P H)

def Table.fill (h : Table P H) (T : Finset J) : AddSubmonoid (Data m) where
  carrier := {p | Fits p ∧ (p.1 < H → P T p)}
  zero_mem' := ⟨fun _ => le_rfl,fun _ => h.zero T⟩
  add_mem' := by
    rintro p q ⟨hp,he⟩ ⟨hq,hf⟩
    exact ⟨hp.add hq,fun hl => h.sum T p q hp hq
      (he ((Nat.le_add_right ..).trans_lt hl))
      (hf ((Nat.le_add_left ..).trans_lt hl)) hl⟩

lemma Table.coe (T : Finset J) (p : Data m) :
    p ∈ h.fill T ↔ Fits p ∧ (p.1 < H → P T p) := Iff.rfl

theorem Table.tail (T : Finset J) {p : Data m} (hp : Fits p) (hl : H ≤ p.1) :
    p ∈ h.fill T := ⟨hp,fun he => (he.not_ge hl).elim⟩

theorem split {s : ℕ} {z : Fin m → ℕ} (hz : Fits (s,z)) (hs : 2*H ≤ s) :
    ∃ p q : Data m, Fits p ∧ Fits q ∧ p.1 = H ∧ H ≤ q.1 ∧ (s,z) = p+q := by
  refine ⟨(H,fun i => min (z i) H),(s-H,fun i => z i-min (z i) H),
    fun _ => min_le_right _ _,fun i => ?_,rfl,show H ≤ s-H by omega,
    Prod.ext (show s = H+(s-H) by omega) (funext fun i => ?_)⟩
  · have : z i ≤ s := hz i
    change z i-min (z i) H ≤ s-H
    omega
  · change z i = min (z i) H + (z i-min (z i) H)
    omega

variable {D : AddSubmonoid (Data m)}

theorem finite_of_tail (hh : 0 < H) (hb : ∀ p ∈ D, Fits p)
    (ht : ∀ p, Fits p → H ≤ p.1 → p ∈ D) : D.FG := by
  let S := {p : Data m | p ∈ D ∧ p.1 < 2*H}
  have hf : S.Finite := by
    refine (Set.finite_Iic (2*H,fun _ : Fin m => 2*H)).subset ?_
    intro p hp
    exact ⟨hp.2.le,fun i => (hb p hp.1 i).trans hp.2.le⟩
  apply (AddSubmonoid.fg_iff D).mpr
  refine ⟨S,le_antisymm (AddSubmonoid.closure_le.mpr fun _ hp => hp.1) ?_,hf⟩
  rintro ⟨s,z⟩ hsz
  induction s using Nat.strong_induction_on generalizing z with
  | ind s ih =>
    by_cases hl : s < 2*H
    · exact AddSubmonoid.subset_closure (show (s,z) ∈ S from ⟨hsz,hl⟩)
    obtain ⟨p,q,hp,hq,he,hf,hs⟩ := split (hb _ hsz) (le_of_not_gt hl)
    rw [hs]
    have eq : s = p.1+q.1 := congrArg Prod.fst hs
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure
      (show p ∈ S from ⟨ht p hp he.ge,by rw [he]; omega⟩))
      (ih q.1 (by omega) q.2 (ht q hq hf))

theorem Table.regular (hh : 0 < H) : Regular h.fill := by
  refine ⟨?_,fun _ _ hp => hp.1,fun T =>
    finite_of_tail hh (fun _ hp => hp.1) (fun _ => h.tail T)⟩
  intro T U he p hp
  exact ⟨hp.1,fun hl => h.antitone he _ hp.1 hl (hp.2 hl)⟩

theorem Table.realize [Fintype J] (hh : 0 < H) : Attainable h.fill H :=
  (h.regular hh).realize hh

end FracDenom.Diagram
