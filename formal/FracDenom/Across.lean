/-
The entire integral extension spectrum. The grade is the actual
fold. The palette size counts the blank word as well.
-/
import FracDenom.FullRemainder

open SimpleGraph Finset
namespace FracDenom.Tables.Across
open Rings

variable {M V W Ω : Type} [Fintype M] [DecidableEq M]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype Ω] [DecidableEq Ω] {s n p k : ℕ} {z : Record M} {G : SimpleGraph V}
    {a : M → V} {H : SimpleGraph W} {b : M → W}

def size (z : Record M) := ∑ w, z.2 w

def laws (G : SimpleGraph V) (a : M → V) : AddSubmonoid (Record M) where
  carrier := {z | Seen G a z.1 (size z) z.2}
  zero_mem' := by
    change Seen G a 0 (size 0) 0
    simpa [size] using (Seen.zero (G := G) (a := a))
  add_mem' := by
    intro x y hx hy
    change Seen G a (x.1+y.1) (size (x+y)) (x.2+y.2)
    rw [show size (x+y) = size x + size y from by simp [size,sum_add_distrib]]
    exact Seen.add hx hy

structure Fits (p k : ℕ) (z : Record M) : Prop where
  lower : p*z.1 ≤ k*size z
  count : ∀ i, ∑ w ∈ univ.filter (fun w : Word M => w i), z.2 w = z.1

def Separates (E : AddSubmonoid (Record M)) :=
  ∀ i j, i ≠ j → ∃ z ∈ E, ∃ w, z.2 w ≠ 0 ∧ w i ≠ w j

structure Input (p k : ℕ) (E : AddSubmonoid (Record M)) : Prop where
  finite : E.FG
  valid : ∀ z ∈ E, Fits p k z

theorem mem : z ∈ laws G a ↔ Seen G a z.1 (size z) z.2 := Iff.rfl

theorem named (X : M → Finset Ω) : (s,data X) ∈ laws G a ↔
    ∃ f : Fold G Ω s, ∀ i, f.colors (a i) = X i := by
  rw [mem,show size (s,data X) = Fintype.card Ω from data_total X,seen_named]

theorem assign (f : Fold G Ω s) : (s,observe a f.mult) ∈ laws G a := by
  have he : Fintype.card Ω = size (s,observe a f.mult) := by
    rw [data_of_fold]; exact (data_total _).symm
  exact ⟨Ω,inferInstance,inferInstance,f,he,rfl⟩

theorem reverse (q : G →g H) (hq : ∀ i, q (a i) = b i) : laws H b ≤ laws G a := by
  intro z hz
  exact (mem.mp hz).lift fun _ _ _ _ f => ⟨f.pull q (fun _ _ e => q.map_adj e),
    fun i => by simp [Fold.pull,hq]⟩

theorem Fits.lists (hz : Fits p k z) :
    ∃ X : M → Finset (Fin (size z)), (∀ i, (X i).card = z.1) ∧ data X = z.2 :=
  Sample.lists (S := fun _ => True) (p := p) (k := k)
    (x := Sample.pack z.1 (k*size z-p*z.1) z.2)
    ⟨Nat.add_sub_of_le hz.lower,hz.count,fun _ _ => trivial⟩

theorem Fits.blank (hz : Fits p k z) (he : z.1 = 0) : z ∈ laws G a := by
  obtain ⟨X,hx,hd⟩ := hz.lists
  have : (z.1,data X) ∈ laws G a := (named X).mpr
    ⟨⟨fun _ => ∅,fun _ => he.symm,fun _ _ _ => by simp⟩,
      fun i => (card_eq_zero.mp ((hx i).trans he)).symm⟩
  rwa [hd] at this

theorem separates (e : Function.Injective a) : Separates (laws G a) := by
  let f : Fold G V 1 := ⟨fun v => {v},fun _ => card_singleton _,
    fun _ _ h => disjoint_singleton.mpr h.ne⟩
  intro i j he
  refine ⟨_,assign f, membership (f.colors ∘ a) (a i),?_,?_⟩
  · change observe a f.mult _ ≠ 0
    rw [data_of_fold]
    apply Nat.ne_of_gt
    exact card_pos.mpr ⟨a i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · simp [membership,f,e.ne he]

theorem positive (G : SimpleGraph V) (a : M → V) : ∃ z ∈ laws G a, 0 < z.1 := by
  let f : Fold G V 1 := ⟨fun v => {v},fun _ => card_singleton _,
    fun _ _ h => disjoint_singleton.mpr h.ne⟩
  exact ⟨_,assign f,one_pos⟩

theorem allowed (hk : 0 < k) (hl : (p:ℝ)/k ≤ fracChromaticNumber G)
    (hz : z ∈ laws G a) : Fits p k z := by
  obtain ⟨Ω,i,j,f,hn,hu⟩ := mem.mp hz
  constructor
  · rcases (Nat.zero_le z.1).eq_or_lt with he|he
    · simp [← he]
    have hd := hl.trans ((show HasFold G z.1 (size z) from ⟨Ω,i,hn,⟨f⟩⟩).ratio he)
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (k:ℝ)] at hd
    exact_mod_cast hd
  · intro j
    rw [← hu,data_of_fold,data_count]
    exact f.size _

end FracDenom.Tables.Across
