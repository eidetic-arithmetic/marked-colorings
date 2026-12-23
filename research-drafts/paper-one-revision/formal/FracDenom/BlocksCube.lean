/-
The first square of a cube and its cyclic rotations.
-/
import FracDenom.BlocksCompare

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

structure Cube (t d : ℕ) (W : I → I → I → Finset Ω) : Prop where
  room : Room I Ω t d
  size : ∀ x y z, (W x y z).card = t
  apart : ∀ {x y z a b c}, x ≠ a → y ≠ b → z ≠ c → Disjoint (W x y z) (W a b c)

omit [DecidableEq I] [DecidableEq Ω] in
theorem Cube.rot (p : Cube t d W) : Cube t d (fun x y z => W z x y) where
  room := p.room
  size _ _ _ := p.size _ _ _
  apart ha hb hc := p.apart hc ha hb

noncomputable def Cube.face (p : Cube t d W) : Square t d (fun j i => W i j j) :=
  (arrange p.room ⟨fun _ _ => p.size _ _ _,fun h k => p.apart k h h⟩).some

omit [DecidableEq I] [DecidableEq Ω] in
theorem Cube.map (p : Cube t d W) (a b c : Equiv.Perm I) :
    Cube t d (fun x y z => W (a x) (b y) (c z)) where
  room := p.room
  size _ _ _ := p.size _ _ _
  apart hx hy hz := p.apart (a.injective.ne hx) (b.injective.ne hy) (c.injective.ne hz)

theorem Cube.rotate_map (p : Cube t d W) (a b c : Equiv.Perm I) :
    (p.map a b c).rot.face.b = (p.rot.map b c a).face.b := rfl

theorem permutes (U : Equiv.Perm I → I → I → Finset Ω)
    (v : ∀ a, Square t d (U a)) (a : Equiv.Perm I)
    (h : ∀ a b : Equiv.Perm I, ∀ i, a i = b i → ∀ j, U a i j = U b i j) :
    (v a).b = (v 1).b := by
  induction a using Equiv.Perm.swap_induction_on with
  | one => rfl
  | swap_mul a x y _ ih =>
    apply Eq.trans _ ih
    apply Square.rows_eq _ _ (a.symm x) (a.symm y)
    intro i hx hy j
    apply h
    simp only [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne (mt a.eq_symm_apply.mpr hx)
      (mt a.eq_symm_apply.mpr hy)

theorem Cube.permute (p : Cube t d W) (a b c : Equiv.Perm I) :
    (p.map a b c).face.b = p.face.b := by
  have hy := permutes (fun e j i => W (a i) (e j) (c j)) (fun e => (p.map a e c).face) b
    (fun _ _ _ he _ => by rw [he])
  have hz := permutes (fun e j i => W (a i) j (e j)) (fun e => (p.map a 1 e).face) c
    (fun _ _ _ he _ => by rw [he])
  have hx : (p.map a 1 1).face.r = p.face.r := by
    apply permutes (fun e i j => W (e i) j j) (fun e => (p.map e 1 1).face.turn) a
    intro _ _ _ he _
    rw [he]
  have ha := (p.map a 1 1).face.split
  have hb := p.face.split
  exact hy.trans (hz.trans (by omega))

end FracDenom.Blocks
