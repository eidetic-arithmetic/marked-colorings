/-
To include vertex-edge and vertex-vertex tests in the same
argument as edge-edge tests, regard a point as a segment of
length zero. The path then has only two types of pieces.
-/
import FracDenom.EarApex

open SimpleGraph
namespace FracDenom.Ear
open Theta PlanarEmbed PlanarDeg4Embed

variable {V : Type} {G : SimpleGraph V} {a b : V} {f : V → Pt} {p q : Pt}
    {n i j : ℕ} {x y u v : Vertex V n}

noncomputable def plot (f : V → Pt) (a : V) (q : Pt) (n : ℕ) : Vertex V n → Pt :=
  Sum.elim f (fun k => segPoint (f a) q ((↑(k.val+1 : ℕ):ℝ)/n))

theorem plot_row (f : V → Pt) (a b : V) (q : Pt) (hi : i ≤ n) :
    plot f a q n (row a b n i) = segPoint (f a) q (i/n) := by
  by_cases hz : i = 0
  · subst i; rw [start]; simp [plot,Theta.start]
  rw [at_interior (by omega) hi]
  change segPoint _ _ ((↑(i-1+1 : ℕ):ℝ)/n) = _
  rw [show i-1+1 = i by omega]

theorem tip (f : V → Pt) (a b : V) (q : Pt) (hn : 0 < n) :
    plot f a q n (row a b n n) = q := by
  rw [plot_row _ _ _ _ le_rfl,div_self (by positivity),Theta.finish]

def Original (G : SimpleGraph V) {n : ℕ} (x y : Vertex V n) :=
  ∃ u v, Piece G u v ∧ x = .inl u ∧ y = .inl v

def Leg (a b : V) {n : ℕ} (x y : Vertex V n) :=
  ∃ i j, i ≤ j ∧ j ≤ i+1 ∧ j ≤ n ∧ Ends x y (row a b n i) (row a b n j)

def End (a b : V) {n : ℕ} (x y : Vertex V n) := Ends x y (row a b n n) (.inl b)

theorem classify (e : Piece (graph G a b n) x y) : Original G x y ∨ Leg a b x y ∨ End a b x y := by
  rcases e with rfl|e
  · cases x with
    | inl z => exact .inl ⟨z,z,.inl rfl,rfl,rfl⟩
    | inr i =>
      exact .inr (.inl ⟨i.val+1,i.val+1,le_rfl,by omega,i.isLt,
        .inl ⟨(at_new i).symm,(at_new i).symm⟩⟩)
  rcases kinds e with ⟨u,v,he,rfl,rfl⟩|⟨k,hk,h⟩
  · exact .inl ⟨u,v,.inr he,rfl,rfl⟩
  rcases hk.eq_or_lt with rfl|hl
  · rw [finish] at h
    exact .inr (.inr h)
  · exact .inr (.inl ⟨k,k+1,by omega,le_rfl,hl,h⟩)

theorem direct {F : Vertex V n → Pt} (e : Ends x y u v) (h : p ∈ ClosedSeg (F x) (F y)) :
    p ∈ ClosedSeg (F u) (F v) := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact ClosedSeg_symm h

theorem apart {x' y' : Vertex V n} (h : Apart x y u v) (e : Ends x y x' y') :
    Apart x' y' u v := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem leg_range (hn : 0 < n) (he : i ≤ j) (hj : j ≤ n)
    (h : p ∈ ClosedSeg (plot f a q n (row a b n i)) (plot f a q n (row a b n j))) :
    p ∈ ClosedSeg (f a) q ∧ ∃ t : ℝ, (i:ℝ)/n ≤ t ∧ t ≤ (j:ℝ)/n ∧ p = segPoint (f a) q t := by
  rw [plot_row f _ _ _ (he.trans hj),plot_row f _ _ _ hj] at h
  obtain ⟨t,ht,ht',hp⟩ := portion h
    (div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity))
  exact ⟨⟨t,(by positivity : (0:ℝ) ≤ (i:ℝ)/n).trans ht,
      ht'.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hj)),hp⟩,
    t,ht,ht',hp⟩

theorem end_range (hn : 0 < n) (e : End a b x y)
    (h : p ∈ ClosedSeg (plot f a q n x) (plot f a q n y)) : p ∈ ClosedSeg q (f b) := by
  have := direct e h
  rw [tip f _ _ _ hn] at this
  exact this

end FracDenom.Ear
