/-
The ten new vertices and the old attachment point. The loose setting
omits exactly one edge. Every vertex lies on a triangle in both settings.
-/
import FracDenom.SwitchPages

open Finset SimpleGraph
namespace FracDenom.Switch

abbrev Node := Option (Fin 10)
abbrev u : Node := some 1
abbrev out : Node := some 3
abbrev v : Node := some 9

def base : List (Node × Node) :=
  [(some 4,some 5),(none,some 4),(none,some 5),
   (some 0,some 4),(some 0,some 5),(some 1,some 4),(some 1,some 5),
   (some 6,some 7),(some 0,some 6),(some 0,some 7),(some 2,some 6),(some 2,some 7),
   (some 8,some 9),(some 3,some 8),(some 3,some 9),
   (some 2,some 8),(some 2,some 9),(some 1,some 8)]

def loose : SimpleGraph Node := fromRel fun x y => (x,y) ∈ base
def tile (on : Bool) : SimpleGraph Node := if on then loose ⊔ edge u v else loose

instance : DecidableRel loose.Adj := by unfold loose; infer_instance

lemma missing : ¬ loose.Adj u v := by decide +kernel
lemma loose_le (on) : loose ≤ tile on := by cases on; exact le_rfl; exact le_sup_left

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

lemma tile_triangle (on : Bool) (x : Node) : TriangleAt (tile on) x := by
  have h : ∀ i : Node, ∃ j k : Node, loose.Adj i j ∧ loose.Adj i k ∧ loose.Adj j k := by
    decide +kernel
  obtain ⟨a,b,g,e,f⟩ := h x
  exact ⟨a,b,loose_le on g,loose_le on e,loose_le on f⟩

lemma tile_degree (on : Bool) (x : Node) :
    ((tile on).neighborSet x).ncard ≤ if x = none ∨ x = out then 2 else 4 := by
  let S := univ.filter fun y => loose.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  refine (ncard_le_finset (S := S) ?_).trans ?_
  · intro y h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases on
    · exact Or.inl h
    · rcases h with h|h
      · exact Or.inl h
      · exact Or.inr ((edge_adj ..).mp h).1
  unfold S
  revert x; decide +kernel

private def depth : Node → ℕ
  | none => 0
  | some i => ![2,2,4,4,1,1,3,3,3,5] i

lemma reachable (on : Bool) (x : Node) : (tile on).Reachable none x := by
  have h : ∀ i, i ≠ none → ∃ j, depth j < depth i ∧ loose.Adj j i := by decide +kernel
  suffices aux : ∀ n i, depth i ≤ n → (tile on).Reachable none i from aux _ _ le_rfl
  intro n
  induction n with
  | zero =>
    intro i hi
    by_cases he : i = none
    · subst i; exact .rfl
    obtain ⟨_,hj,-⟩ := h i he
    omega
  | succ n ih =>
    intro i hi
    by_cases he : i = none
    · subst i; exact .rfl
    obtain ⟨j,hj,hji⟩ := h i he
    exact (ih j (by omega)).trans (loose_le on hji).reachable

variable {Ω : Type} {s : ℕ} {on : Bool} {Y B : Finset Ω}

def read (f : Fold (tile on) Ω s) : Pages s on (f.colors none) (f.colors out) :=
  let h : ∀ ⦃x y⦄, loose.Adj x y → Disjoint (f.colors x) (f.colors y) :=
    fun _ _ e => f.separate (loose_le on e)
  { t := f.colors (some 0)
    u := f.colors u
    r := f.colors (some 2)
    tsize := f.size _
    usize := f.size _
    rsize := f.size _
    l := ⟨f.colors (some 4),f.colors (some 5),f.size _,f.size _,h (by decide)⟩
    m := ⟨f.colors (some 6),f.colors (some 7),f.size _,f.size _,h (by decide)⟩
    h := ⟨f.colors (some 8),f.colors (some 9),f.size _,f.size _,h (by decide)⟩
    ly := ⟨h (by decide),h (by decide)⟩
    lt := ⟨h (by decide),h (by decide)⟩
    lu := ⟨h (by decide),h (by decide)⟩
    mt := ⟨h (by decide),h (by decide)⟩
    mr := ⟨h (by decide),h (by decide)⟩
    hb := ⟨h (by decide),h (by decide)⟩
    hr := ⟨h (by decide),h (by decide)⟩
    hu := h (by decide)
    switch := fun h' => f.separate (by subst on; exact Or.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩)) }

namespace Pages
variable (P : Pages s on Y B)

def colors : Node → Finset Ω
  | none => Y
  | some i => ![P.t,P.u,P.r,B,P.l.p,P.l.q,P.m.p,P.m.q,P.h.p,P.h.q] i

lemma proper : ∀ e ∈ base, Disjoint (P.colors e.1) (P.colors e.2) := by
  simp only [base,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨P.l.sep,P.ly.1,P.ly.2,P.lt.1,P.lt.2,P.lu.1,P.lu.2,
    P.m.sep,P.mt.1,P.mt.2,P.mr.1,P.mr.2,P.h.sep,P.hb.1,P.hb.2,P.hr.1,P.hr.2,P.hu⟩

def write (hy : Y.card = s) (hb : B.card = s) : Fold (tile on) Ω s where
  colors := P.colors
  size := by
    rintro (_ | i)
    · exact hy
    fin_cases i
    · exact P.tsize
    · exact P.usize
    · exact P.rsize
    · exact hb
    · exact P.l.left
    · exact P.l.right
    · exact P.m.left
    · exact P.m.right
    · exact P.h.left
    · exact P.h.right
  separate := by
    intro x y h
    have h0 (e : loose.Adj x y) : Disjoint (P.colors x) (P.colors y) := by
      rcases (fromRel_adj ..).mp e with ⟨_,e|e⟩
      · exact P.proper _ e
      · exact (P.proper _ e).symm
    cases on
    · exact h0 h
    · rcases h with h | h
      · exact h0 h
      rcases (edge_adj ..).mp h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
      · exact P.switch rfl
      · exact (P.switch rfl).symm

end Pages
end FracDenom.Switch
