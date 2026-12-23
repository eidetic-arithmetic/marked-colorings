/-
A table gives the rows of a factor. An extra factor strictly
above the line distinguishes every label and switch endpoint
while making all switch pairs nonedges in the initial product.
-/
import FracDenom.FullRead
import FracDenom.FullList
import FracDenom.DiagramSwitches

open Finset SimpleGraph
namespace FracDenom.Tables
open Palettes Rings Diagram

variable {I J M : Type} [Fintype M] [DecidableEq M] {p k : ℕ}

theorem rows {z : Record M} (e : Valid p k z) (D : Layer p k) (hn : D.n = p*z.1)
    (hs : D.s = k*z.1) :
    ∃ a : M → State D, ∀ b, hist (fun x => fun j => decide (x ∈ (a j).val)) univ b = z.2 b := by
  obtain ⟨f,_,he⟩ := list_of_counts z.2 (e.total.trans hn.symm)
  let a (j : M) : State D :=
    ⟨univ.filter (fun x => f x j),
      (he (fun b => b j)).trans ((e.count j).trans hs.symm)⟩
  refine ⟨a,fun b => ?_⟩
  have hf : (fun x => fun j => decide (x ∈ (a j).val)) = f := by
    funext x j; simp [a]
  rw [hf,hist,he (fun w => w = b)]
  simp [sum_filter]

theorem dummy (h : Ratio p k) (X : Type) [Fintype X] :
    ∃ (D : Layer p k) (a : X → State D), ¬Exact D ∧ Function.Injective a ∧
      ∀ i j, ¬Disjoint (a i).val (a j).val := by
  let n := 2*p+Fintype.card X+1
  have hl : p*2 < k*n := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ h.den)
    unfold n; omega
  let D : Layer p k := ⟨n,2,by decide,hl.le⟩
  let o : Letter D := ⟨0,Nat.succ_pos _⟩
  let r (x : X) : Letter D := ⟨(Fintype.equivFin X x).val+1,by
    change _ < 2*p+Fintype.card X+1; have := (Fintype.equivFin X x).isLt; omega⟩
  have hr (x) : r x ≠ o := fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)
  let a (x : X) : State D := ⟨{o,r x},card_pair (hr x).symm⟩
  refine ⟨D,a,hl.ne,?_,fun i j hd => Finset.disjoint_left.mp hd
    (show o ∈ (a i).val from mem_insert_self ..) (mem_insert_self ..)⟩
  intro i j e
  have he : r i ∈ (a j).val := by rw [← e]; simp [a]
  have hr' : r i = r j := (mem_singleton.mp ((mem_insert.mp he).resolve_left (hr i)))
  exact (Fintype.equivFin X).injective (Fin.ext (Nat.succ.inj (congrArg Fin.val hr')))

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {D : Family J M}
    (A : ListOf p k D I)

structure Layout (A : ListOf p k D I) where
  P : Option I → Layer p k
  a : M → Palettes.Point P
  e : J → Palettes.Point P × Palettes.Point P
  exact : ∀ i, Exact (P (some i))
  dead : ¬Exact (P none)
  size : ∀ i, (P (some i)).s = k*(A.gen i).1
  value : ∀ i b, panel a (some i) b = (A.gen i).2 b
  test : ∀ i j, Disjoint ((e j).1 (some i)).val ((e j).2 (some i)).val ↔ j ∈ A.label i
  switches : Diagram.Optional (Palettes.graph P) e
  marks : Function.Injective a

omit [DecidableEq I] in
theorem layout (h : Ratio p k) : Nonempty (Layout A) := by
  let X := M ⊕ J × Bool
  obtain ⟨R,d,hd,hi,ha⟩ := dummy h X
  let N (i : I) : Layer p k :=
    ⟨p*(A.gen i).1,k*(A.gen i).1,Nat.mul_pos h.den (A.positive i),le_of_eq (by ring)⟩
  choose u hu using fun i => rows (A.valid i) (N i) rfl rfl
  have hl (i) : 2*(N i).s ≤ Fintype.card (Letter (N i)) := by
    rw [Fintype.card_fin]; exact ((N i).room h).le
  choose B C hb hc he using fun i => Distant.two_sets (hl i)
  let P : Option I → Layer p k := fun r => r.elim R N
  let a (j : M) : Palettes.Point P
    | none => d (.inl j)
    | some i => u i j
  let b (j : J) (v : Bool) : Palettes.Point P
    | none => d (.inr (j,v))
    | some i => if v ∧ j ∈ A.label i then ⟨C i,hc i⟩ else ⟨B i,hb i⟩
  let e (j) := (b j false,b j true)
  refine ⟨⟨P,a,e,fun _ => by change p*(k*_) = k*(p*_); ring,hd,fun _ => rfl,
    fun i => hu i,?_,⟨?_,?_⟩,?_⟩⟩
  · intro i j
    by_cases hj : j ∈ A.label i
    · simp [e,b,hj]; exact he i
    · have hne : B i ≠ ∅ := card_pos.mp ((N i).pos.trans_eq (hb i).symm) |>.ne_empty
      simp [e,b,hj]; exact fun e => hne (disjoint_self.mp e)
  · have hm (j : J × Bool) : Diagram.endpoint e j none = d (.inr j) := by
      rcases j with ⟨j,_|_⟩ <;> rfl
    intro x y he
    exact Sum.inr.inj (hi ((hm x).symm.trans ((congrFun he none).trans (hm y))))
  · exact fun j h => ha (.inr (j,false)) (.inr (j,true)) (h none)
  · exact fun _ _ h => Sum.inl.inj (hi (congrFun h none))

end FracDenom.Tables
