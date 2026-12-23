/-
Represent a prescribed exchange followed by a shortest
two-step change of context as four consecutive windows.
-/
import FracDenom.FareySlots

open Finset
namespace FracDenom.Farey
open Palettes Rings

variable {V : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {p k : ℕ}

structure Run (k : ℕ) (a b x y z w : V) (R S T : Finset V) : Prop where
  size : R.card+1 = k
  ne : a ≠ b
  a₀ : a ∉ R
  b₀ : b ∉ R
  first : Change x y R S
  next : Change z w S T
  out : z ∈ R
  new : w ∉ R
  ya : y ≠ a
  yb : y ≠ b
  wa : w ≠ a
  wb : w ≠ b

theorem under (e : Change x y R S) (ha : a ∉ R) (hy : y ≠ a) :
    Change x y (insert a R) (insert a S) := by
  have hx : x ≠ a := fun h => ha (h ▸ e.old)
  exact ⟨mem_insert_of_mem e.old,by simp [hy,e.fresh],mem_insert_of_mem e.used,
    by simp [hx,e.lost],fun z hu hv => by simp only [mem_insert,e.keep z hu hv]⟩

theorem exchange (hab : a ≠ b) (ha : a ∉ R) (hb : b ∉ R) :
    Change a b (insert a R) (insert b R) :=
  ⟨mem_insert_self ..,by simp [hab.symm,hb],mem_insert_self ..,by simp [hab,ha],
    fun z hz hw => by simp [hz,hw]⟩

theorem windows [Fintype V] [NeZero p] (hp : Fintype.card V = p) (h : Ratio p k)
    (hk : 3 ≤ k) (r : Run k a b x y z w R S T) :
    ∃ e : ZMod p ≃ V, (arc k 0).map e.toEmbedding = insert a R ∧
      (arc k 1).map e.toEmbedding = insert b R ∧
      (arc k 2).map e.toEmbedding = insert b S ∧
      (arc k 3).map e.toEmbedding = insert b T := by
  have hx : a ≠ x := fun t => r.a₀ (t.symm ▸ r.first.old)
  have hz : a ≠ z := fun t => r.a₀ (t.symm ▸ r.out)
  have hxz : x ≠ z := fun t => r.first.lost (t.symm ▸ r.next.old)
  have hyw : y ≠ w := fun t => r.next.fresh (t ▸ r.first.used)
  have ha : (insert a R).card = k := by rw [card_insert_of_notMem r.a₀,r.size]
  obtain ⟨e,h₀,he⟩ := slots hp h hk ha (distinct hx hz hxz)
    (distinct r.yb.symm r.wb.symm hyw)
    (by intro i; fin_cases i <;> simp [r.first.old,r.out])
    (by intro i; fin_cases i <;> simp [r.ne.symm,r.b₀,r.ya,r.first.fresh,r.wa,r.new])
  have hc (i : Fin 3) := moved e (slide h (i.val:ZMod p))
  have hh (i : Fin 3) : Change (![a,x,z] i) (![b,y,w] i)
      ((arc k (i.val:ZMod p)).map e.toEmbedding)
      ((arc k ((i.val:ZMod p)+1)).map e.toEmbedding) := by
    have hu := hc i
    rw [(he i).1,(he i).2] at hu
    exact hu
  have h₁ := hh 0
  have h₂ := hh 1
  have h₃ := hh 2
  norm_num at h₁ h₂ h₃
  rw [h₀] at h₁
  have u := h₁.unique (exchange r.ne r.a₀ r.b₀)
  rw [u] at h₂
  have v := h₂.unique (under r.first r.b₀ r.yb)
  rw [v] at h₃
  have hb : b ∉ S := by simp [r.first.entry,r.yb.symm,r.b₀]
  exact ⟨e,h₀,u,v,h₃.unique (under r.next hb r.wb)⟩

end FracDenom.Farey
