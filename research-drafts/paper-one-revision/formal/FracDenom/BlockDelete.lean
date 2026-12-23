/-
Eliminate one column for every prescribed nonempty block.
The distinguished block has no total equation. Its variables
all survive. A row with binary entries becomes ternary.
-/
import FracDenom.CostPoint

open Finset
namespace FracDenom.Blocks
noncomputable section
open Classical

variable {C B U : Type} (l : C → B) (o : B)

def live (b : B) := b ≠ o ∧ ∃ j, l j = b

def pick (b : B) (h : live l o b) : C := h.2.choose

theorem label (b : B) (h : live l o b) : l (pick l o b h) = b := h.2.choose_spec

def pivot (i : C) := ∃ (b : B) (h : live l o b), pick l o b h = i
abbrev Rest := {i // ¬pivot l o i}

def center {R : Type} [Zero R] (f : C → R) (b : B) : R :=
  if h : live l o b then f (pick l o b h) else 0

def diff {R : Type} [AddCommGroup R] (f : C → R) (i : Rest l o) :=
  f i.val - center l o f (l i.val)

theorem pinned {R : Type} [Zero R] {i : C} (h : pivot l o i) (f : C → R) :
    center l o f (l i) = f i := by
  obtain ⟨b,hb,rfl⟩ := h
  rw [label l o,center,dite_eq_left hb]

theorem ternary (f : C → ℤ) (h : ∀ i, f i = 0 ∨ f i = 1)
    (i : Rest l o) : diff l o f i ^ 2 ≤ 1 := by
  have e (b) : center l o f b = 0 ∨ center l o f b = 1 := by
    unfold center
    split
    · exact h _
    · exact Or.inl rfl
  unfold diff
  rcases h i.val with he|he <;> rcases e (l i.val) with hd|hd <;> norm_num [he,hd]

def block [DecidableEq B] (b : B) (j : C) : ℤ := if b ≠ o ∧ l j = b then 1 else 0
def rows [DecidableEq B] (A : U → C → ℤ) : U ⊕ B → C → ℤ := Sum.elim A (block l o)

def project : (C → ℝ) →ₗ[ℝ] (Rest l o → ℝ) where
  toFun f := diff l o f
  map_add' x y := by
    funext i; simp only [Pi.add_apply,diff,center]
    split <;> ring
  map_smul' r x := by
    funext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,diff,center]
    split <;> ring

theorem onto : Function.Surjective (project l o) := by
  intro y
  let f (i : C) := if h : ¬pivot l o i then y ⟨i,h⟩ else 0
  have he (b) : center l o f b = 0 := by
    unfold center
    split
    · next h =>
      have hp : pivot l o (pick l o b h) := ⟨b,h,rfl⟩
      exact dite_eq_right (not_not.mpr hp)
    · rfl
  refine ⟨f,?_⟩
  funext i
  change f i.val - center l o f (l i.val) = _
  rw [he,sub_zero]
  exact dite_eq_left i.property

theorem mapped (v : C → ℤ) :
    project l o (fun j => (v j : ℝ)) = fun j => ((diff l o v j : ℤ) : ℝ) := by
  funext i
  change _ - center l o _ _ = ((v i.val - center l o v (l i.val) : ℤ) : ℝ)
  rw [Int.cast_sub]
  unfold center
  split <;> simp

variable [DecidableEq B]

theorem erased (b : B) : project l o (fun j => (block l o b j : ℝ)) = 0 := by
  rw [mapped]
  funext i
  have h : block l o b i.val = center l o (block l o b) (l i.val) := by
    unfold center
    split
    · next h => simp only [block,label]
    · next h =>
      unfold block
      exact ite_eq_right (fun e => h ⟨fun hn => e.1 (e.2.symm.trans hn),i.val,rfl⟩)
  simp only [diff,h,sub_self,Int.cast_zero,Pi.zero_apply]

theorem span (A : U → C → ℤ)
    (h : Submodule.span ℝ (Set.range fun (i : U ⊕ B) (j : C) =>
      (rows l o A i j : ℝ)) = ⊤) :
    Submodule.span ℝ (Set.range fun (i : U) (j : Rest l o) =>
      ((diff l o (A i) j : ℤ) : ℝ)) = ⊤ := by
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨f,rfl⟩ := onto l o y
  have hf : f ∈ Submodule.span ℝ (Set.range fun (i : U ⊕ B) (j : C) =>
      (rows l o A i j : ℝ)) := by rw [h]; trivial
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    cases i with
    | inl u =>
      rw [mapped]
      exact Submodule.subset_span ⟨u,rfl⟩
    | inr b =>
      change project l o (fun j => (block l o b j : ℝ)) ∈ _
      rw [erased]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end
end FracDenom.Blocks
