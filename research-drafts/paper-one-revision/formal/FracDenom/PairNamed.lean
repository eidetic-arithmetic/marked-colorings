/-
A relation on scale and count. It is read on actual lists,
including at a scale for which no count is admissible.
-/
import FracDenom.QuotaGraph

open SimpleGraph
namespace FracDenom.PairTable
open Balance Excess Halves FixedTrim

abbrev Table := ℕ → ℕ → Prop

variable {V Ω : Type} [Fintype Ω] [DecidableEq Ω] {G : SimpleGraph V}
    {a b c w : V} {m s n z : ℕ} {D : Table}

def front (D : Table) : Rule :=
  ⟨@fun _ _ k _ m X T U => meet T U = k ∧ D m (meet X T)⟩

def Named (G : SimpleGraph V) (a b : V) (D : Table) :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s m : ℕ}, Fintype.card Ω = 8*m → s = 3*m →
    ∀ X Y : State Ω s,
    (∃ F : Fold G Ω s, F.colors a = X.val ∧ F.colors b = Y.val) ↔ D m (meet X Y)

def entry (G : SimpleGraph V) (a b : V) (m z : ℕ) :=
  ∃ F : Fold G (Fin (8*m)) (3*m), F.joint a b = z

theorem counts (h : RootLists 1 (front D) G a b c w)
    (hn : Fintype.card Ω = 8*m) (hs : s = 3*m) (F : Fold G Ω s) :
    F.joint a c = s ∧ F.joint b w = s ∧ D m (F.joint a b) := by
  let R := fun i => (⟨F.colors i,F.size i⟩ : State Ω s)
  have hr : Seam.Valid G apart R := fun _ _ g => F.separate g
  obtain ⟨ha,g⟩ := h.read (m := m) hn hs R hr
  exact ⟨F.joint_full.mpr (congrArg Subtype.val ha),g⟩

theorem check_named (h : RootLists 1 (front D) G a b c w) : Named G a b D := by
  intro Ω _ _ s m hn hs X Y
  constructor
  · rintro ⟨F,e,f⟩
    have g := (counts h hn hs F).2.2
    rwa [Fold.joint,e,f] at g
  intro g
  have hh : (front D).holds true m X Y Y := ⟨by simp [meet,Y.property],g⟩
  obtain ⟨F,hF,ha,hb,_⟩ := h.fill hn hs X Y Y hh
  exact ⟨⟨fun i => (F i).val,fun i => (F i).property,fun _ _ e => hF e⟩,
    congrArg Subtype.val ha,congrArg Subtype.val hb⟩

theorem copies (h : RootLists 1 (front D) G a b c w) (m : ℕ) :
    Forced G a c (8*m) (3*m) (3*m) ∧ Forced G b w (8*m) (3*m) (3*m) := by
  have t (i : ℕ) (F : Fold G (Fin (8*m*i)) (3*m*i)) :=
    counts h ((Fintype.card_fin _).trans (mul_assoc _ _ _)) (mul_assoc _ _ _) F
  exact ⟨fun i _ F => (t i F).1,fun i _ F => (t i F).2.1⟩

theorem Named.read (h : Named G a b D) (hn : Fintype.card Ω = 8*m) (hs : s = 3*m)
    (F : Fold G Ω s) : D m (F.joint a b) :=
  (h hn hs ⟨F.colors a,F.size a⟩ ⟨F.colors b,F.size b⟩).mp ⟨F,rfl,rfl⟩

theorem Named.iff (h : Named G a b D) : entry G a b m z ↔ z ≤ 3*m ∧ D m z := by
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨(Finset.card_le_card Finset.inter_subset_left).trans (F.size a).le,
      h.read (Fintype.card_fin _) rfl F⟩
  rintro ⟨l,u⟩
  have hn := Fintype.card_fin (8*m)
  obtain ⟨X,Y,e⟩ := can_meet (Ω := Fin (8*m)) (k := 3*m) (by omega) l
  obtain ⟨F,p,q⟩ := (h hn rfl X Y).mpr (e.symm ▸ u)
  exact ⟨F,by rw [Fold.joint,p,q]; exact e⟩

theorem Named.available (h : Named G a b D) :
    HasFold G (3*m) (8*m) ↔ ∃ z, z ≤ 3*m ∧ D m z := by
  classical
  constructor
  · rintro ⟨Ω,i,hn,⟨F⟩⟩
    exact ⟨_,(Finset.card_le_card Finset.inter_subset_left).trans (F.size a).le,
      h.read hn rfl F⟩
  rintro ⟨z,t⟩
  obtain ⟨F,_⟩ := h.iff.mpr t
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨F⟩⟩

end FracDenom.PairTable
