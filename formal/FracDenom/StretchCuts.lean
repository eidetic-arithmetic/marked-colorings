/-
A multiset of oriented cuts, written as multiplicities of
subsets. The number of failures on a link is additive.
-/
import FracDenom.StretchMetric
import FracDenom.Across

open SimpleGraph Finset
namespace FracDenom.Stretch
open Excess Tables

variable {V M Ω : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {k d D n : ℕ}

abbrev Cuts (V : Type) := Finset V → ℕ

def count (w : Cuts V) := ∑ S, w S
def load (w : Cuts V) (v : V) := ∑ S ∈ univ.filter (fun S : Finset V => v ∈ S), w S
def wrong (n : ℕ) (x y : V) (S : Finset V) :=
  if n%2 = 0 then ¬ (x ∈ S ↔ y ∈ S) else (x ∈ S ↔ y ∈ S)

instance (n : ℕ) (x y : V) (S : Finset V) : Decidable (wrong n x y S) := by
  unfold wrong; split <;> infer_instance

def cost (w : Cuts V) (n : ℕ) (x y : V) := ∑ S ∈ univ.filter (wrong n x y), w S

def Covers (G : SimpleGraph V) (D : ℕ) (w : Cuts V) :=
  ∀ ⦃x y⦄, G.Adj x y → cost w 1 x y ≤ D

structure Flat (k d : ℕ) (w : Cuts V) : Prop where
  size : count w = 2*k+d
  same : ∀ v, load w v = k

variable [Fintype M]

def Frame (G : SimpleGraph V) (a : M → V) (D d : ℕ) (z : Record M) :=
  ∃ w : Cuts V, Flat z.1 d w ∧ Covers G D w ∧ Tables.observe a w = z.2

variable [Fintype Ω] [DecidableEq Ω]

abbrev Lists (V Ω : Type) (k : ℕ) := Excess.Core.Lists V Ω k

theorem count_mult {H : SimpleGraph V} (F : Fold H Ω k) :
    count F.mult = Fintype.card Ω := by simpa [count] using F.sum_mult (fun _ => True)

theorem load_mult {H : SimpleGraph V} (F : Fold H Ω k) (v : V) :
    load F.mult v = k := by
  rw [load,F.sum_mult (fun S => v ∈ S)]
  simp [F.size]

theorem cost_mult {H : SimpleGraph V} (F : Fold H Ω k) (n : ℕ) (x y : V) :
    cost F.mult n x y = miss n (F.colors x) (F.colors y) := by
  rw [cost,F.sum_mult (wrong n x y),miss]
  have eq : (univ.filter (fun o => ¬(x ∈ F.cls o ↔ y ∈ F.cls o))).card =
      Two.dist (F.colors x) (F.colors y) := by
    rw [Two.dist,← card_union_of_disjoint]
    · congr 1; ext o; simp; tauto
    exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1
  split <;> rename_i h
  · simpa only [wrong,h,ite_true] using eq
  simp only [wrong,h,ite_false]
  have hu := card_filter_add_card_filter_not
    (s := (univ : Finset Ω)) (fun o => x ∈ F.cls o ↔ y ∈ F.cls o)
  rw [eq,card_univ] at hu
  omega

variable {w u : Cuts V} {a : M → V} {z q : Record M} {s e E : ℕ}

theorem Flat.expand (hw : Flat k d w) : ∃ F : Lists V (Fin (2*k+d)) k, w = F.mult := by
  obtain ⟨g,_,he⟩ := list_of_counts w hw.size
  let c (v : V) := univ.filter fun i => v ∈ g i
  have hs v : (c v).card = k := (he (fun S => v ∈ S)).trans (hw.same v)
  let F : Lists V _ k := ⟨c,hs,fun _ _ e => False.elim e⟩
  refine ⟨F,?_⟩
  have h (i) : F.cls i = g i := by ext; simp [F,Fold.cls,c]
  funext A
  simp only [Fold.mult,h]
  rw [he (fun J => J = A)]
  simp [sum_filter]

theorem Flat.add (hw : Flat k d w) (hu : Flat s e u) : Flat (k+s) (d+e) (w+u) := by
  constructor
  · rw [show count (w+u) = count w+count u by simp [count,sum_add_distrib],hw.size,hu.size]
    omega
  intro v
  rw [show load (w+u) v = load w v+load u v by simp [load,sum_add_distrib],hw.same,hu.same]

theorem Covers.add (hw : Covers G D w) (hu : Covers G E u) : Covers G (D+E) (w+u) := by
  intro i j h
  simpa [cost,sum_add_distrib] using Nat.add_le_add (hw h) (hu h)

theorem Frame.add (hz : Frame G a D d z) (hq : Frame G a E e q) :
    Frame G a (D+E) (d+e) (z+q) := by
  obtain ⟨w,hw,hu,he⟩ := hz
  obtain ⟨v,hv,hv',hf⟩ := hq
  refine ⟨w+v,hw.add hv,hu.add hv',?_⟩
  rw [Prod.snd_add,← he,← hf]
  funext b; simp [Tables.observe,sum_add_distrib]

theorem Frame.copies (hz : Frame G a D d z) (s : ℕ) :
    Frame G a (s*D) (s*d) (s • z) := by
  induction s with
  | zero =>
    simp only [zero_mul,zero_smul]
    exact ⟨0,⟨by simp [count],fun i => by simp [load]⟩,fun _ _ _ => by simp [cost],
      by ext; simp [Tables.observe]⟩
  | succ s ih =>
    rw [Nat.succ_mul,Nat.succ_mul,succ_nsmul]
    exact ih.add hz

variable [DecidableEq M]

theorem observed_count (a : M → V) (w : Cuts V) (k : ℕ) :
    Across.size (k,Tables.observe a w) = count w := by
  change ∑ b, ∑ S ∈ univ.filter (fun S => bits a S = b), w S = _
  rw [sum_fiberwise]; rfl

theorem Frame.size (hz : Frame G a D d z) : Across.size z = 2*z.1 + d := by
  obtain ⟨w,hw,_,hf⟩ := hz
  exact (show z = (z.1,Tables.observe a w) from Prod.ext rfl hf.symm) ▸
    (observed_count a w z.1).trans hw.size

end FracDenom.Stretch
