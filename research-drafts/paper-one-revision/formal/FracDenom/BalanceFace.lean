/-
Empty triangular regions measured by three affine coordinates.
Inserting the centroid leaves three pairwise disjoint open regions.
-/
import FracDenom.PlanarEmbed

noncomputable section
namespace FracDenom.Balance
open PlanarEmbed

abbrev Point := ℝ × ℝ

structure Gauge where
  val : Point → ℝ
  along : ∀ p q t, val (segPoint p q t) = (1-t)*val p+t*val q

instance : CoeFun Gauge (fun _ => Point → ℝ) := ⟨Gauge.val⟩

def Gauge.sub (a b : Gauge) : Gauge :=
  ⟨fun p => a p - b p,fun p q t => by rw [a.along,b.along]; ring⟩

def Gauge.triple (a : Gauge) : Gauge :=
  ⟨fun p => 3*a p,fun p q t => by rw [a.along]; ring⟩

structure Face (x y z : Point) where
  a : Gauge
  b : Gauge
  c : Gauge
  ax : a x = 1
  ay : a y = 0
  az : a z = 0
  bx : b x = 0
  by' : b y = 1
  bz : b z = 0
  cx : c x = 0
  cy : c y = 0
  cz : c z = 1

def start : Face (0,0) (2,0) (1,1) :=
  ⟨⟨fun p => (2-p.1-p.2)/2,fun p q t => by simp only [segPoint]; ring⟩,
   ⟨fun p => (p.1-p.2)/2,fun p q t => by simp only [segPoint]; ring⟩,
   ⟨fun p => p.2,fun _ _ _ => rfl⟩,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

def corner (x y z p : Point) := p = x ∨ p = y ∨ p = z

def center (x y z : Point) := segPoint (segPoint x y (1/2)) z (1/3)

variable {x y z p q w : Point}

namespace Face

def swap (f : Face x y z) : Face y x z :=
  ⟨f.b,f.a,f.c,f.by',f.bx,f.bz,f.ay,f.ax,f.az,f.cy,f.cx,f.cz⟩

def turn (f : Face x y z) : Face x z y :=
  ⟨f.a,f.c,f.b,f.ax,f.az,f.ay,f.cx,f.cz,f.cy,f.bx,f.bz,f.by'⟩

def inner (f : Face x y z) (u : Point) := 0 < f.a u ∧ 0 < f.b u ∧ 0 < f.c u

theorem swap_inner (f : Face x y z) : f.swap.inner p ↔ f.inner p :=
  ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem turn_inner (f : Face x y z) : f.turn.inner p ↔ f.inner p :=
  ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

theorem ne (f : Face x y z) : x ≠ y := by
  intro e
  exact one_ne_zero (f.ax.symm.trans ((congrArg f.a.val e).trans f.ay))

theorem mid (f : Face x y z) :
    f.a (center x y z) = 1/3 ∧ f.b (center x y z) = 1/3 ∧ f.c (center x y z) = 1/3 := by
  simp only [center,Gauge.along,f.ax,f.ay,f.az,f.bx,f.by',f.bz,f.cx,f.cy,f.cz]
  norm_num

theorem center_in (f : Face x y z) : f.inner (center x y z) := by
  unfold inner
  rw [f.mid.1,f.mid.2.1,f.mid.2.2]; norm_num

def child (f : Face x y z) (hw : f.a w = 1/3 ∧ f.b w = 1/3 ∧ f.c w = 1/3) : Face x y w :=
  ⟨f.a.sub f.c,f.b.sub f.c,f.c.triple,
    by simp [Gauge.sub,f.ax,f.cx],by simp [Gauge.sub,f.ay,f.cy],by simp [Gauge.sub,hw],
    by simp [Gauge.sub,f.bx,f.cx],by simp [Gauge.sub,f.by',f.cy],by simp [Gauge.sub,hw],
    by simp [Gauge.triple,f.cx],by simp [Gauge.triple,f.cy],by norm_num [Gauge.triple,hw]⟩

def one (f : Face x y z) := f.child f.mid
def two (f : Face x y z) : Face x z (center x y z) :=
  f.turn.child ⟨f.mid.1,f.mid.2.2,f.mid.2.1⟩
def three (f : Face x y z) : Face y z (center x y z) :=
  f.swap.turn.child ⟨f.mid.2.1,f.mid.2.2,f.mid.1⟩

theorem child_inner (f : Face x y z) {hw : f.a w = 1/3 ∧ f.b w = 1/3 ∧ f.c w = 1/3}
    (h : (f.child hw).inner p) : f.inner p := by
  change 0 < f.a p - f.c p ∧ 0 < f.b p - f.c p ∧ 0 < 3*f.c p at h
  unfold inner; exact ⟨by linarith,by linarith,by linarith⟩

theorem disjoint₁₂ (f : Face x y z) (h : f.one.inner p) (g : f.two.inner p) : False :=
  (lt_asymm (sub_pos.mp (show 0 < f.b p - f.c p from h.2.1))
    (sub_pos.mp (show 0 < f.c p - f.b p from g.2.1)))

theorem disjoint₁₃ (f : Face x y z) (h : f.one.inner p) (g : f.three.inner p) : False :=
  (lt_asymm (sub_pos.mp (show 0 < f.a p - f.c p from h.1))
    (sub_pos.mp (show 0 < f.c p - f.a p from g.2.1)))

theorem disjoint₂₃ (f : Face x y z) (h : f.two.inner p) (g : f.three.inner p) : False :=
  (lt_asymm (sub_pos.mp (show 0 < f.a p - f.b p from h.1))
    (sub_pos.mp (show 0 < f.b p - f.a p from g.1)))

end Face
end FracDenom.Balance
