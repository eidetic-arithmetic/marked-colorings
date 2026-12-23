/-
A triangular array with a band of neighboring layers and a final
group of full rows. Its first label remains above the corner, and
the last row is still available for exposing all the other tips.
-/
import FracDenom.BoardTriangle

open SimpleGraph
namespace FracDenom.Board.Lane

abbrev Label (n w : ℕ) := Fin (n+1) × Fin (w+1)

def rank {n w : ℕ} (x : Label n w) := x.1.val*(w+1) + x.2.val

variable {n w : ℕ} {x y : Label n w}

lemma lt (e : x.1.val < y.1.val) : rank x < rank y := by
  have hh := Nat.mul_le_mul_right (w+1) (show x.1.val + 1 ≤ y.1.val from e)
  rw [Nat.succ_mul] at hh
  unfold rank
  omega

lemma level (e : rank x ≤ rank y) : x.1.val ≤ y.1.val :=
  le_of_not_gt (fun h => e.not_gt (lt h))

lemma inj (e : rank x = rank y) : x = y := by
  have ee := (level e.le).antisymm (level e.ge)
  exact Prod.ext (Fin.ext ee) (Fin.ext (by unfold rank at e; rw [ee] at e; omega))

def numbering (n w : ℕ) : Numbering (Label n w) where
  num := rank
  inj := fun _ _ => inj
  first := (0,0)
  last := (Fin.last n, Fin.last w)
  low := by simp [rank]
  high x := by
    unfold rank
    simp only [Fin.val_last]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

def Allowed (x y : Label n w) : Prop := x.1.val ≤ y.1.val+1 ∨ x.1.val = n

instance (x y : Label n w) : Decidable (Allowed x y) := by unfold Allowed; infer_instance

abbrev Site (n w : ℕ) :=
  {u : (numbering n w).Site // Allowed u.val.1 u.val.2}

def row (u : Site n w) := u.val.val.1
def col (u : Site n w) := u.val.val.2

def diag (x : Label n w) : Site n w := ⟨⟨(x,x),le_rfl⟩,Or.inl (Nat.le_succ _)⟩
def top (x : Label n w) : Site n w :=
  ⟨(numbering n w).top x,Or.inr (Fin.val_last n)⟩

lemma convex (u v : Site n w) (z : Label n w)
    (hr : row u = row v) (hl : rank (col u) ≤ rank z) (hh : rank z ≤ rank (col v)) :
    ∃ a : Site n w, col a = z ∧ row a = row u := by
  have he : rank z ≤ rank (row u) := by rw [hr]; exact hh.trans v.val.property
  have ha : Allowed (row u) z := u.property.imp_left fun h =>
    h.trans (Nat.succ_le_succ (level hl))
  exact ⟨⟨⟨(row u,z),he⟩,ha⟩,rfl,rfl⟩

def layout (n w : ℕ) : Layout (Site n w) where
  key d u := (numbering n w).key d u.val
  inj := fun d _ _ e h =>
    Subtype.ext ((numbering n w).layout.inj d _ _ e h)
  closed := by
    intro d u v x y huv hxy hlu hru hlx hrx
    cases d
    · have hr : row u = row v := (numbering n w).height_injective huv
      obtain ⟨a,ha,hb⟩ := convex u v (col x) hr hlu.le hru.le
      change ∃ z : Site n w, rank (col z) = rank (col x) ∧
        (numbering n w).height (row z) = (numbering n w).height (row u)
      exact ⟨a,by rw [ha],by rw [hb]⟩
    · have hr : row x = row y := (numbering n w).height_injective hxy
      obtain ⟨a,ha,hb⟩ := convex x y (col u) hr hlx.le hrx.le
      change ∃ z : Site n w, (numbering n w).height (row z) =
        (numbering n w).height (row x) ∧ rank (col z) = rank (col u)
      exact ⟨a,by rw [hb],by rw [ha]⟩

def label (d : Bool) (u : Site n w) := if d then col u else row u

def preferred (x : Label n w) := if rank x = 0 then diag x else top x

lemma pref_label (x : Label n w) :
    label ((numbering n w).direction x) (preferred x) = x :=
by
  by_cases e : rank x = 0 <;>
    simp [preferred,label,Numbering.direction,numbering,e,row,col,diag,top,Numbering.top]

def tracks (n w : ℕ) : Tracks (layout n w) (Label n w) where
  label := label
  same := by
    intro d u v h
    cases d
    · exact (numbering n w).height_injective h
    · exact inj h
  axis := (numbering n w).direction
  site := preferred
  id_at := pref_label
  connected := by
    intro T f hf ht d u
    have hd (b : Bool) (a : Site n w) : f b a = f false (diag (label b a)) := by
      cases b
      · exact hf false _ _ rfl
      · exact (hf true a (diag (label true a)) rfl).trans (ht _ rfl).symm
    rw [hd d u,hd (Numbering.direction _ _) _,pref_label]

def Local (G : SimpleGraph (Label n w)) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → Allowed x y

theorem covers {G : SimpleGraph (Label n w)} (h : Local G) : (tracks n w).Covers G := by
  intro x y e
  rcases le_total (rank y) (rank x) with hl|hl
  · exact ⟨⟨⟨(x,y),hl⟩,h e⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨⟨(y,x),hl⟩,h e.symm⟩,Or.inr ⟨rfl,rfl⟩⟩

end FracDenom.Board.Lane
