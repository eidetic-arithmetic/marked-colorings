/-
One site per unordered pair, including the diagonal. Move the first
diagonal site over the top-left corner. The line of the last label
contains all the columns. This exposes all outputs in one drawing.
-/
import FracDenom.BoardTracks

namespace FracDenom.Board

structure Numbering (U : Type) where
  num : U → ℕ
  inj : Function.Injective num
  first : U
  last : U
  low : num first = 0
  high : ∀ x, num x ≤ num last

namespace Numbering
variable {U : Type}

theorem exists_first [Fintype U] (a : U) : ∃ R : Numbering U, R.first = a := by
  classical
  have n : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨a⟩
  let e := Fintype.equivFin U
  let f := e.trans (Equiv.swap (e a) ⟨0,n⟩)
  let z : Fin (Fintype.card U) := ⟨Fintype.card U - 1, by omega⟩
  refine ⟨⟨fun u => (f u).val,fun _ _ h => f.injective (Fin.ext h), a, f.symm z, ?_, ?_⟩,rfl⟩
  · simp [f]
  · intro x
    rw [f.apply_symm_apply]
    exact Nat.le_sub_one_of_lt (f x).isLt

variable (R : Numbering U)

abbrev Site := { p : U × U // R.num p.2 ≤ R.num p.1 }

def row (w : R.Site) := w.val.1
def col (w : R.Site) := w.val.2

@[ext] lemma site_ext {w z : R.Site} (hr : R.row w = R.row z) (hc : R.col w = R.col z) :
    w = z := Subtype.ext (Prod.ext hr hc)

def diag (x : U) : R.Site := ⟨(x,x),le_rfl⟩
def top (x : U) : R.Site := ⟨(R.last,x),R.high x⟩

def unordered (w : R.Site) := s(R.row w,R.col w)

lemma unordered_injective : Function.Injective R.unordered := by
  intro x y h
  rcases Sym2.eq_iff.mp h with h | ⟨h,k⟩
  · exact R.site_ext h.1 h.2
  have a : R.num (R.col x) ≤ R.num (R.row x) := x.property
  have b : R.num (R.col y) ≤ R.num (R.row y) := y.property
  rw [h,k] at a
  have e := R.inj (a.antisymm b)
  exact R.site_ext (h.trans e.symm) (k.trans e)

lemma unordered_surjective : Function.Surjective R.unordered := by
  intro t
  induction t using Sym2.ind with
  | _ x y =>
    rcases le_total (R.num y) (R.num x) with h | h
    · exact ⟨⟨(x,y),h⟩,rfl⟩
    · exact ⟨⟨(y,x),h⟩,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩

theorem card [Fintype U] : Fintype.card R.Site = (Fintype.card U + 1).choose 2 := by
  classical
  exact (Fintype.card_congr
    (Equiv.ofBijective R.unordered ⟨R.unordered_injective,R.unordered_surjective⟩)).trans Sym2.card

def height (x : U) : ℕ := if R.num x = 0 then R.num R.last + 1 else R.num x

lemma height_injective : Function.Injective R.height := by
  intro x y h
  have a := R.high x
  have b := R.high y
  apply R.inj
  unfold height at h
  split_ifs at h <;> omega

def key (d : Bool) (w : R.Site) :=
  if d then R.height (R.row w) else R.num (R.col w)

def layout : Layout R.Site where
  key := R.key
  inj := by
    intro d u v a b
    cases d
    · exact R.site_ext (R.height_injective b) (R.inj a)
    · exact R.site_ext (R.height_injective a) (R.inj b)
  closed := by
    intro d u v x y huv hxy hlu hru hlx hrx
    cases d
    · have h : R.row u = R.row v := R.height_injective huv
      have he : R.num (R.col x) ≤ R.num (R.row u) := by
        rw [h]
        exact le_trans (le_of_lt hru) v.property
      exact ⟨⟨(R.row u,R.col x), he⟩,rfl,rfl⟩
    · have h : R.row x = R.row y := R.height_injective hxy
      have he : R.num (R.col u) ≤ R.num (R.row x) := by
        rw [h]
        exact le_trans (le_of_lt hrx) y.property
      exact ⟨⟨(R.row x,R.col u), he⟩,rfl,rfl⟩

def label (d : Bool) (u : R.Site) : U := if d then R.col u else R.row u
def direction (x : U) : Bool := R.num x != 0
def preferred (x : U) : R.Site := if R.num x = 0 then R.diag x else R.top x

lemma pref_label (x : U) : R.label (R.direction x) (R.preferred x) = x := by
  by_cases h : R.num x = 0 <;> simp [direction,preferred,label,h,row,col,top,diag]

def tracks : Tracks R.layout U where
  label := R.label
  same := by
    intro d u v h
    cases d
    · exact R.height_injective h
    · exact R.inj h
  axis := R.direction
  site := R.preferred
  id_at := R.pref_label
  connected := by
    intro T f hf ht d w
    have hd (b : Bool) (u : R.Site) : f b u = f false (R.diag (R.label b u)) := by
      cases b
      · exact hf false _ _ rfl
      · exact (hf true u (R.diag (R.label true u)) rfl).trans (ht _ rfl).symm
    rw [hd d w,hd (R.direction _),R.pref_label]

theorem covers (G : SimpleGraph U) : R.tracks.Covers G := by
  intro x y _
  rcases le_total (R.num y) (R.num x) with h | h
  · exact ⟨⟨(x,y),h⟩,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(y,x),h⟩,.inr ⟨rfl,rfl⟩⟩

abbrev Vertex := R.Site × Tile.Pin

theorem vertex_card [Fintype U] :
    Fintype.card R.Vertex = 164 * (Fintype.card U + 1).choose 2 := by
  rw [Fintype.card_prod,R.card,Fintype.card_fin,mul_comm]

end Numbering
end FracDenom.Board
