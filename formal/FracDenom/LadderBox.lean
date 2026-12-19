/-
In normalized row and column coordinates, even the bounding boxes
of two edges with no common endpoint are disjoint. Allow a single
vertex as a degenerate edge to get both other embedding conditions.
-/
import FracDenom.LadderCell

namespace FracDenom.Ladder
noncomputable section

variable {D a b c d : ℕ} {x y u v : Pin D} {r s p q t : ℝ}

def Overlap (r s p q : ℝ) :=
  ¬ (r < p ∧ r < q ∧ s < p ∧ s < q) ∧ ¬ (p < r ∧ p < s ∧ q < r ∧ q < s)

theorem Overlap.symm (h : Overlap r s p q) : Overlap p q r s := ⟨h.2,h.1⟩

theorem Overlap.equal (h : Overlap r r s s) : r = s := by
  rcases lt_trichotomy r s with he|he|he
  · exact (h.1 ⟨he,he,he,he⟩).elim
  · exact he
  · exact (h.2 ⟨he,he,he,he⟩).elim

theorem Overlap.boundary (h : Overlap r s p p) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : p = 0 ∨ p = 1) : r = p ∨ s = p := by
  by_contra! ht
  rcases hp with rfl|rfl
  · exact h.2 ⟨hr.lt_of_ne ht.1.symm,hs.lt_of_ne ht.2.symm,hr.lt_of_ne ht.1.symm,hs.lt_of_ne ht.2.symm⟩
  · exact h.1 ⟨hr'.lt_of_ne ht.1,hr'.lt_of_ne ht.1,hs'.lt_of_ne ht.2,hs'.lt_of_ne ht.2⟩

def Close (a b : ℕ) := a ≤ b+1 ∧ b ≤ a+1

def grade (n j : ℕ) := (j:ℝ)/n

theorem grade_strict {n} (hn : 0 < n) : StrictMono (grade n) :=
  fun _ _ e => div_lt_div_of_pos_right (by exact_mod_cast e) (by exact_mod_cast hn)

theorem Overlap.common {n : ℕ} (hn : 0 < n) (h : Overlap (grade n a) (grade n b) (grade n c) (grade n d))
    (ha : Close a b) (hb : Close c d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [Overlap,(grade_strict hn).lt_iff_lt] at h
  unfold Close at *
  omega

def vert (x : Pin D) := grade (6*D) x.row
def hor (x : Pin D) := grade (span D x.row) x.col

theorem vert_lo (x : Pin D) : 0 ≤ vert x := by unfold vert grade; positivity
theorem hor_lo (x : Pin D) : 0 ≤ hor x := by unfold hor grade; positivity

theorem vert_hi (hd : 0 < D) (x : Pin D) : vert x ≤ 1 :=
  (div_le_one (by positivity : (0:ℝ) < ((6*D:ℕ):ℝ))).mpr (by exact_mod_cast x.hr)

theorem span_pos (hd : 0 < D) (i : ℕ) : 0 < span D i := by have := minimum D i; omega

theorem hor_hi (hd : 0 < D) (x : Pin D) : hor x ≤ 1 :=
  (div_le_one (by exact_mod_cast span_pos hd x.row : (0:ℝ) < span D x.row)).mpr (by exact_mod_cast x.hc)

theorem coords_eq (hd : 0 < D) (hr : x.row = y.row) (hc : hor x = hor y) : x = y := by
  unfold hor at hc
  rw [hr] at hc
  exact Pin.ext hr ((grade_strict (span_pos hd _)).injective hc)

def RowEdge (x y : Pin D) := x.row = y.row ∧ Close x.col y.col
def SideEdge (x y : Pin D) := Close x.row y.row ∧ hor x = hor y ∧ (hor x = 0 ∨ hor x = 1)

theorem shape (hd : 0 < D) (e : x = y ∨ (block D).Adj x y) : RowEdge x y ∨ SideEdge x y := by
  rcases e with rfl|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨rfl,by unfold Close; omega⟩
  · exact .inl ⟨a,by unfold Consec at b; unfold Close; omega⟩
  right
  refine ⟨by unfold Consec at a; unfold Close; omega,?_⟩
  rcases b with ⟨b,c⟩|⟨b,c⟩
  · simp [hor,grade,b,c]
  · have hx : (span D x.row : ℝ) ≠ 0 := by exact_mod_cast (span_pos hd x.row).ne'
    have hy : (span D y.row : ℝ) ≠ 0 := by exact_mod_cast (span_pos hd y.row).ne'
    simp [hor,grade,b,c,div_self hx,div_self hy]

def Meet (x y u v : Pin D) := x = u ∨ x = v ∨ y = u ∨ y = v

theorem Meet.symm (h : Meet x y u v) : Meet u v x y := by
  unfold Meet at *
  rcases h with rfl|rfl|rfl|rfl <;> simp

theorem mixed (hd : 0 < D) (h : RowEdge x y) (e : SideEdge u v)
    (hr : Overlap (vert x) (vert y) (vert u) (vert v))
    (hc : Overlap (hor x) (hor y) (hor u) (hor v)) : Meet x y u v := by
  unfold vert at hr
  rw [← h.1] at hr
  rw [← e.2.1] at hc
  have ha := Overlap.common (by omega : 0 < 6*D) hr (by unfold Close; omega) e.1
  have hb := hc.boundary (hor_lo _) (hor_hi hd _) (hor_lo _) (hor_hi hd _) e.2.2
  have hx : x.row = u.row ∨ x.row = v.row := by tauto
  rcases hx with hx|hx <;> rcases hb with hb|hb
  · exact .inl (coords_eq hd hx hb)
  · exact .inr (.inr (.inl (coords_eq hd (h.1.symm.trans hx) hb)))
  · exact .inr (.inl (coords_eq hd hx (hb.trans e.2.1)))
  · exact .inr (.inr (.inr (coords_eq hd (h.1.symm.trans hx) (hb.trans e.2.1))))

end
end FracDenom.Ladder
