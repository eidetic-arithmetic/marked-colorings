/-
The static part uses two common cells and a fixed number of cells
per mark. Only the order of a single band depends on the horizon.
-/
import FracDenom.SharedProgram

open SimpleGraph Finset Classical
namespace FracDenom.Shared
open Rings Distant

def degree (p : ℕ) := Distant.bound p + 1 + (2*Girth.allowance p+1)
def count (m r : ℕ) := 2 + m*r
def fixed (p g m r : ℕ) := count m r * Distant.order p g (count m r)

variable {V W M : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype M] [Nonempty M]
    {p k g L d c : ℕ} {H : SimpleGraph W} {x y : W}

theorem complement {b : Bool → V} (h : Function.Injective b) :
    Fintype.card {v // v ∉ Set.range b} = Fintype.card V - 2 := by
  rw [Fintype.card_subtype_compl (fun v => v ∈ Set.range b)]
  have he : Fintype.card {v // v ∈ Set.range b} = 2 :=
    (Fintype.card_congr (Equiv.ofInjective b h)).symm.trans Fintype.card_bool
  rw [he]

theorem Gate.number (A : Gate V p k) (M : Type) [Fintype M] :
    Fintype.card (A.Site M) = count (Fintype.card M) (Fintype.card V-2) := by
  unfold Gate.Site Bouquet.Vertex
  rw [Fintype.card_sum,Fintype.card_prod,
    complement A.inj,Fintype.card_bool]
  rfl

theorem attach (h : Ratio p k) (A : Gate V p k) (M : Type) [Fintype M] [Nonempty M]
    (hl : 0 < L) (e : Band p k 1 1 L H x y) (hc : H.Connected)
    (hw : (g+1:ℕ) ≤ H.egirth) (hd : DegLE H (2*Girth.allowance p+1)) (hn : x ≠ y) :
    HasProgram p k g L (degree p)
      (fixed p g (Fintype.card M) (Fintype.card V-2) + (Fintype.card W-2)) M := by
  obtain ⟨U,i,j,hu,⟨C⟩⟩ := cell h g (A.Site M)
  let b (i : Bool) := if i then y else x
  have hb : Function.Injective b := by
    rintro (_|_) (_|_) <;> simp [b,hn,hn.symm]
  let R : Bridge V U W M p k g L (bound p) (2*Girth.allowance p+1) :=
    ⟨A,C.identity,H,b,hb,e,hc,hw,hd⟩
  refine ⟨R.Site,inferInstance,inferInstance,R.board,R.keys,R.mark,?_,R.program h hl⟩
  change Fintype.card ((A.Site M × U) ⊕ {v // v ∉ Set.range b}) = _
  rw [Fintype.card_sum,Fintype.card_prod,complement hb,hu,A.number]
  rfl

theorem add_budget (h : Ratio p k) (A : Gate V p k) (M : Type) [Fintype M] [Nonempty M]
    (g : ℕ) (hl : 0 < L) : ∃ N, HasProgram p k g L (degree p) N M ∧
      (N:ℝ) ≤ fixed p g (Fintype.card M) (Fintype.card V-2) +
        budget p k 1 L * Girth.layers p (g+1) := by
  obtain ⟨W,i,j,G,x,y,e,he⟩ := interval h (u := 1) (v := 1) one_pos le_rfl (by decide) hl
  obtain ⟨U,r,t,H,a,b,_,hu,f⟩ := Girth.build h e one_pos (g+1)
  refine ⟨_,attach h A M hl f.toBand f.connected
    (f.wide.trans (egirth_anti le_sup_left)) (DegLE.of_le (Nat.le_succ _) f.degree) f.distinct,?_⟩
  rw [Nat.cast_add]
  apply add_le_add_right
  have hl' : ((Fintype.card U-2:ℕ):ℝ) ≤ Fintype.card U := by exact_mod_cast Nat.sub_le ..
  apply hl'.trans
  rw [hu,Nat.cast_mul]
  gcongr

end FracDenom.Shared
