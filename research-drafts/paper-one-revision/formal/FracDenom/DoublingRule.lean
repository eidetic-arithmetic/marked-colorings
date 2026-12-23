/-
An odd coloring of the pairs has three smaller groups and a single triangle.
-/
import FracDenom.EdgeGridReduce

open Finset
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t : ℕ} {Ω : Type} [Fintype Ω]
variable {Z e f : Finset (Fin (2*c))} {a b i : Fin (2*c)} {o : Ω}
variable {l : Ω → Option (Fin (2*c) ⊕ Fin c)}
variable {F H : Finset (Fin (2*c)) → Finset Ω}

abbrev Letters (c : ℕ) := Fin (2*c)
abbrev Label (c : ℕ) := Option (Letters c ⊕ Fin c)

structure Coloring (k : ℕ) (F : Finset (Letters c) → Finset Ω) : Prop where
  size : ∀ e : Finset (Letters c), e.card = 2 → (F e).card = 2*k+1
  apart : ∀ ⦃e f : Finset (Letters c)⦄, e.card = 2 → f.card = 2 → Disjoint e f →
    Disjoint (F e) (F f)

structure Rule (k : ℕ) (Z : Finset (Letters c)) (l : Ω → Label c) : Prop where
  three : Z.card = 3
  single : (tags l none).card = 1
  low : ∀ v ∈ Z, (tags l (some (.inl v))).card = k
  high : ∀ v ∉ Z, (tags l (some (.inl v))).card = k+1
  never : ∀ u r, l u ≠ some (.inr r)

def Allowed (Z : Finset (Letters c)) (l : Ω → Label c) (e : Finset (Letters c)) (o : Ω) :=
  (∃ x ∈ e, l o = some (.inl x)) ∨ (l o = none ∧ e ⊆ Z)

def Follows (Z : Finset (Letters c)) (l : Ω → Label c) (F : Finset (Letters c) → Finset Ω) :=
  ∀ ⦃e : Finset (Letters c)⦄, e.card = 2 → ∀ ⦃o⦄, o ∈ F e → Allowed Z l e o

theorem Coloring.array (p : Coloring k F) (hc : 3 ≤ c)
    (n : Fintype.card Ω + 2 = 2*c*(k+1)) :
    EdgeGrid.Array (2*k+1) (fun _ : Fin c => F) where
  size := by simpa using hc
  double := by simp
  names := by rw [n,Fintype.card_fin]; ring
  lists := fun _ => p.size
  apart := fun _ _ _ _ a b _ => p.apart a b

theorem Coloring.mark (p : Coloring k F) (hc : 3 ≤ c)
    (n : Fintype.card Ω + 2 = 2*c*(k+1)) (o : Ω) :
    ∃ w : Label c, Marks (fun _ : Fin c => F) o w ∧ ∀ r, w ≠ some (.inr r) := by
  let r : Fin c := ⟨0,by omega⟩
  by_cases z : (trace (fun _ : Fin c => F) o r).Nonempty
  · obtain ⟨w,g⟩ := (p.array hc n).marks o
    refine ⟨w,g,?_⟩
    rintro i rfl
    let d : Fin c := ⟨1,by omega⟩
    have h : r = d := (g r z).symm.trans (g d z)
    have := congrArg Fin.val h
    simp [r,d] at this
  refine ⟨some (.inl ⟨0,by omega⟩),?_,by simp⟩
  exact fun _ _ he => (z ⟨_,he⟩).elim

open Majority in
theorem Coloring.rule (p : Coloring k F) (hc : 3 ≤ c)
    (n : Fintype.card Ω + 2 = 2*c*(k+1)) : ∃ Z l, Rule k Z l ∧ Follows Z l F := by
  choose l hl nw using p.mark hc n
  let r : Fin c := ⟨0,by omega⟩
  have j : 3 ≤ Fintype.card (Letters c) := by rw [Fintype.card_fin]; omega
  obtain ⟨α,g⟩ := minimum j (fun x => (tags l (some (.inl x))).card)
  let P := rem (fun x => (tags l (some (.inl x))).card) α
  have lift : Charge (fun _ : Fin c => F) l α 0 P (fun _ => 0) (tags l none)
      (trace (fun _ : Fin c => F)) := by
    refine ⟨fun x => (Nat.add_sub_of_le (g.low x)).symm,fun i => ?_,rfl,hl,rfl⟩
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun u hu => nw u i (mem_tags.mp hu))
  obtain ⟨h,q⟩ := lift.reduce (p.array hc n) g.zero ⟨r,rfl⟩
  have := q.cover.ceiling
  have := q.cost
  have a : h = 1 := by omega
  have b : α = k := by omega
  subst h α
  have m := q.cover.one
  refine ⟨zeros P,l,⟨m.three,m.single,?_,?_,nw⟩,?_⟩
  · intro x hx
    rw [q.point,mem_zeros.mp hx,Nat.add_zero]
  · intro x hx
    have u := m.small x
    have v : P x ≠ 0 := fun y => hx (mem_zeros.mpr y)
    rw [q.point,show P x = 1 by omega]
  intro e d o h
  rcases q.see (r:=r) d h with a|a|⟨u,v⟩
  · exact .inl a
  · exact (nw _ _ a).elim
  rw [m.triangle o u r] at v
  exact .inr ⟨mem_tags.mp u,(mem_powersetCard.mp v).1⟩

end FracDenom.Doubling
