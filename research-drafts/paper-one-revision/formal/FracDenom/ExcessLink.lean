/-
Compression with arbitrary protected vertices. A link asks for
a walk of a specified length in a symmetric target relation.
-/
import FracDenom.LadderLines

open SimpleGraph Finset
namespace FracDenom.Excess
open Ladder

variable {A V : Type} {R : A → A → Prop} {a b : A} {j k : ℕ}

theorem backwards (hs : ∀ x y, R x y → R y x) (p : Trip R j a b) : Trip R j b a := by
  obtain ⟨f,hf,hg,he⟩ := p
  refine ⟨fun i => f (j-i),by simpa,by simpa,?_⟩
  intro i hi
  have h := hs _ _ (he (j-(i+1)) (by omega))
  rwa [show j-(i+1)+1 = j-i by omega] at h

theorem cut (p : Trip R (j+k) a b) : ∃ c, Trip R j a c ∧ Trip R k c b := by
  obtain ⟨f,hf,hg,he⟩ := p
  exact ⟨f j,⟨f,hf,rfl,fun i h => he i (by omega)⟩,
    fun i => f (j+i),rfl,hg,fun i h => he (j+i) (by omega)⟩

theorem walk_to (ht : ∀ x, ∃ y, R x y) (a : A) (j : ℕ) : ∃ b, Trip R j a b := by
  induction j generalizing a with
  | zero => exact ⟨_,Trip.nil R a⟩
  | succ j ih =>
    obtain ⟨y,h⟩ := ht a
    obtain ⟨b,p⟩ := ih y
    exact ⟨b,Trip.cons h p⟩

theorem one : Trip R 1 a b ↔ R a b := by
  constructor
  · rintro ⟨f,hf,hg,he⟩
    rw [← hf,← hg]
    exact he 0 (by omega)
  exact fun h => Trip.cons h (Trip.nil _ b)

theorem eq_end (p : Trip Eq j a b) : a = b := by
  obtain ⟨f,hf,hg,he⟩ := p
  rw [← hf,← hg]
  clear hf hg
  induction j with
  | zero => rfl
  | succ j ih => exact (ih fun i h => he i (by omega)).trans (he _ (by omega))

structure Link (V : Type) where
  x : V
  y : V
  len : ℕ
  deriving DecidableEq

variable {G : SimpleGraph V} {S : Finset V} {E : Finset (Link V)} {v : V} {l : Link V}
    {X : V → A}

def Good (R : A → A → Prop) (E : Finset (Link V)) (X : V → A) :=
  ∀ l ∈ E, Trip R l.len (X l.x) (X l.y)

def Represents (G : SimpleGraph V) (S : Finset V) (E : Finset (Link V)) :=
  ∀ (A : Type) (R : A → A → Prop), (∀ x y, R x y → R y x) → (∀ x, ∃ y, R x y) →
    ∀ X : V → A, Good R E X ↔
    ∃ Y : V → A, (∀ ⦃i j⦄, G.Adj i j → R (Y i) (Y j)) ∧ ∀ v ∈ S, Y v = X v

def Within (S : Finset V) (E : Finset (Link V)) :=
  ∀ l ∈ E, l.x ∈ S ∧ l.y ∈ S

theorem Represents.cross (h : Represents G S E) (hg : G.Connected)
    {w : V} (hv : v ∈ S) (hw : w ∈ S) (hn : v ≠ w) :
    ∃ l ∈ E, (l.x = v ∧ l.y ≠ v) ∨ (l.y = v ∧ l.x ≠ v) := by
  classical
  by_contra! h'
  let X i := decide (i = v)
  have hc : Good Eq E X := by
    intro l hl
    have he : l.x = v ↔ l.y = v := by
      have := h' l hl
      tauto
    refine ⟨fun _ => X l.x,rfl,?_,fun _ _ => rfl⟩
    simp [X,he]
  obtain ⟨Y,hy,hz⟩ :=
    (h Bool Eq (fun _ _ e => e.symm) (fun a => ⟨a,rfl⟩) X).mp hc
  have same : ∀ i j, G.Walk i j → Y i = Y j := by
    intro i j p
    induction p with
    | nil => rfl
    | cons e _ ih => exact (hy e).trans ih
  obtain ⟨p⟩ := hg.preconnected v w
  have := same v w p
  rw [hz _ hv,hz _ hw] at this
  simp [X,hn.symm] at this

theorem start [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ E, Within univ E ∧ Represents G univ E ∧ E.card ≤ G.edgeFinset.card := by
  classical
  have h : ∀ p : Sym2 V, ∃ i j, p = s(i,j) :=
    fun p => Sym2.inductionOn p (fun i j => ⟨i,j,rfl⟩)
  choose x y hxy using h
  let f (p : Sym2 V) : Link V := ⟨x p,y p,1⟩
  refine ⟨G.edgeFinset.image f,fun _ _ => ⟨mem_univ _,mem_univ _⟩,?_,card_image_le⟩
  intro A R hs _ X
  constructor
  · intro hc
    refine ⟨X,?_,fun _ _ => rfl⟩
    intro i j he
    have hi : s(i,j) ∈ G.edgeFinset := mem_edgeFinset.mpr he
    have ht := one.mp (hc _ (mem_image_of_mem f hi))
    change R (X (x s(i,j))) (X (y s(i,j))) at ht
    rcases Sym2.eq_iff.mp (hxy s(i,j)) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rwa [← h₁,← h₂] at ht
    rw [← h₁,← h₂] at ht
    exact hs _ _ ht
  · rintro ⟨Y,hy,hz⟩ l hl
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
    rw [hxy p,mem_edgeFinset] at hp
    apply one.mpr
    change R (X (x p)) (X (y p))
    rw [← hz _ (mem_univ _),← hz _ (mem_univ _)]
    exact hy hp

end FracDenom.Excess
