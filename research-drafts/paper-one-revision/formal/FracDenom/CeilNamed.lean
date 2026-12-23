/-
The exact extension criterion on named lists. A common multiple
of the denominators is needed only to recover the real interval.
-/
import FracDenom.CeilMany

open SimpleGraph
namespace FracDenom.Rounded
open Balance Excess Halves FixedTrim

variable {V Ω : Type} [Fintype Ω] [DecidableEq Ω] {G : SimpleGraph V}
    {a b c w : V} {m s n j u z : ℕ} {D : Band} {L : List Band}

def Exact (G : SimpleGraph V) (a b : V) (D : Band) (L : List Band) :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s m : ℕ}, Fintype.card Ω = 8*m → s = 3*m →
    ∀ X Y : State Ω s,
    (∃ F : Fold G Ω s, F.colors a = X.val ∧ F.colors b = Y.val) ↔
      D.atScale m (meet X Y) ∧ Fits L m

theorem counts (h : RootLists 1 (showBand D L) G a b c w)
    (hn : Fintype.card Ω = 8*m) (hs : s = 3*m) (F : Fold G Ω s) :
    F.joint a c = s ∧ F.joint b w = s ∧ D.atScale m (F.joint a b) ∧ Fits L m := by
  let R := fun i => (⟨F.colors i,F.size i⟩ : State Ω s)
  have hr : Seam.Valid G apart R := fun _ _ g => F.separate g
  obtain ⟨ha,g⟩ := h.read (m := m) hn hs R hr
  exact ⟨F.joint_full.mpr (congrArg Subtype.val ha),g⟩

theorem named (h : RootLists 1 (showBand D L) G a b c w) : Exact G a b D L := by
  intro Ω _ _ s m hn hs X Y
  constructor
  · rintro ⟨F,e,f⟩
    obtain ⟨_,_,g,t⟩ := counts h hn hs F
    rw [Fold.joint,e,f] at g
    exact ⟨g,t⟩
  rintro ⟨g,t⟩
  have hh : (showBand D L).holds true m X Y Y := ⟨by simp [meet,Y.property],g,t⟩
  obtain ⟨F,hF,ha,hb,_⟩ := h.fill hn hs X Y Y hh
  exact ⟨⟨fun i => (F i).val,fun i => (F i).property,fun _ _ e => hF e⟩,
    congrArg Subtype.val ha,congrArg Subtype.val hb⟩

theorem Exact.available (h : Exact G a b D L) :
    HasFold G (3*m) (8*m) ↔ Fits (D :: L) m := by
  classical
  rw [fits_cons]
  constructor
  · rintro ⟨Ω,i,hn,⟨F⟩⟩
    obtain ⟨u,v⟩ := (h hn rfl ⟨F.colors a,F.size a⟩ ⟨F.colors b,F.size b⟩).mp ⟨F,rfl,rfl⟩
    exact ⟨⟨_,u⟩,v⟩
  rintro ⟨⟨z,u⟩,v⟩
  have hn := Fintype.card_fin (8*m)
  obtain ⟨X,Y,e⟩ := can_meet (Ω := Fin (8*m)) (k := 3*m) (by omega) (Band.cap u)
  obtain ⟨F,_⟩ := (h hn rfl X Y).mpr (by rw [e]; exact ⟨u,v⟩)
  exact ⟨_,inferInstance,hn,⟨F⟩⟩

theorem both (h : RootLists 1 (showBand D L) G a b c w) (m : ℕ) :
    Forced G a c (8*m) (3*m) (3*m) ∧ Forced G b w (8*m) (3*m) (3*m) := by
  have t (i : ℕ) (F : Fold G (Fin (8*m*i)) (3*m*i)) :=
    counts h ((Fintype.card_fin _).trans (mul_assoc _ _ _)) (mul_assoc _ _ _) F
  exact ⟨fun i _ F => (t i F).1,fun i _ F => (t i F).2.1⟩

theorem Band.scale (D : Band) (j : ℕ) :
    D.atScale (D.q*j) z ↔ D.x*j ≤ z ∧ z ≤ D.y*j := by
  unfold Band.atScale
  rw [mul_left_comm D.x,mul_left_comm D.y,mul_le_mul_iff_right₀ D.pos,
    mul_le_mul_iff_right₀ D.pos]

theorem common (L : List Band) : ∃ d, 0 < d ∧ ∀ j, Fits L (d*j) := by
  induction L with
  | nil => exact ⟨1,by decide,by simp [Fits]⟩
  | cons D L ih =>
    obtain ⟨d,hd,f⟩ := ih
    refine ⟨D.q*d,Nat.mul_pos D.pos hd,fun j => fits_cons.mpr ⟨⟨D.x*(d*j),?_⟩,?_⟩⟩
    · rw [mul_assoc,D.scale]
      exact ⟨le_rfl,Nat.mul_le_mul_right _ D.sorted⟩
    rw [mul_comm D.q,mul_assoc]
    exact f _

theorem Exact.common_named (h : Exact G a b D L) (f : ∀ j, Fits L (u*j)) :
    Named G a b (8*(D.q*u)) (3*(D.q*u)) (D.x*u) (D.y*u) := by
  intro Ω _ _ j hn X Y
  rw [h (hn.trans (mul_assoc _ _ _)) (mul_assoc _ _ _),mul_assoc D.q,D.scale,
    mul_assoc D.x,mul_assoc D.y]
  have g := f (D.q*j)
  rw [mul_left_comm] at g
  simp only [g,and_true]

end FracDenom.Rounded
