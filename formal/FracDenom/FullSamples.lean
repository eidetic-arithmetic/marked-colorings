/-
The monoid of possible assignments in the closed half-space.
Keep the excess price as a coordinate, so that coordinatewise
subtraction is legitimate. One may also forbid individual words.
-/
import FracDenom.FullCost
import FracDenom.FoldSum

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings

variable {M V Ω : Type} [Fintype M] [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {G : SimpleGraph V} {a : M → V} {s m n t p k L : ℕ} {u v : Word M → ℕ}

theorem Seen.add (h : Seen G a s m u) (e : Seen G a t n v) :
    Seen G a (s+t) (m+n) (u+v) := by
  obtain ⟨A,i,j,f,hf,rfl⟩ := h
  obtain ⟨B,r,l,g,hg,rfl⟩ := e
  refine ⟨_,inferInstance,inferInstance,f.sum g,by simp [hf,hg],?_⟩
  rw [data_of_fold,data_of_fold,data_of_fold]
  funext w
  simp only [Pi.add_apply,data,hist,← card_disjSum]
  congr 1
  have he (o : A) : membership ((f.sum g).colors ∘ a) (.inl o) =
      membership (f.colors ∘ a) o := by funext i; simp [membership,Fold.sum]
  have hd (o : B) : membership ((f.sum g).colors ∘ a) (.inr o) =
      membership (g.colors ∘ a) o := by funext i; simp [membership,Fold.sum]
  ext o; cases o <;> simp [he,hd]

theorem Seen.zero : Seen G a 0 0 0 := by
  let f : Fold G Empty 0 := ⟨fun _ => ∅,fun _ => rfl,fun _ _ _ => by simp⟩
  refine ⟨_,inferInstance,inferInstance,f,by simp,?_⟩
  rw [data_of_fold]
  funext w; simp [data,hist]

variable [DecidableEq M]

theorem data_total (X : M → Finset Ω) : ∑ b, data X b = Fintype.card Ω := by
  simpa only [card_univ,data,hist] using
    (card_eq_sum_card_fiberwise (s := (univ : Finset Ω)) (t := univ) (f := membership X)
      (fun _ _ => mem_univ _)).symm

theorem data_count (X : M → Finset Ω) (i : M) :
    ∑ b ∈ univ.filter (fun b : Word M => b i), data X b = (X i).card := by
  have he (b : Word M) : (if b i then data X b else 0) =
      ∑ o ∈ univ.filter (fun o => membership X o = b), (if o ∈ X i then 1 else 0 : ℕ) := by
    have h : data X b = ∑ _o ∈ univ.filter (fun o => membership X o = b), (1:ℕ) := by
      simp [data,hist]
    rw [h,Finset.ite_sum_zero]
    refine sum_congr rfl fun o ho => ?_
    rw [← (mem_filter.mp ho).2]
    simp [membership]
  rw [sum_filter]
  simp_rw [he]
  rw [sum_fiberwise]
  simp

abbrev Sample (M : Type) := Option (Option (Word M)) → ℕ
namespace Sample

def pack (s δ : ℕ) (u : Word M → ℕ) : Sample M := fun x => x.elim s (fun y => y.elim δ u)
def col (x : Sample M) (b : Word M) := x (some (some b))
def width (x : Sample M) := ∑ b, col x b
def grade (x : Sample M) := x none
def slack (x : Sample M) := x (some none)

structure Good (p k : ℕ) (S : Word M → Prop) (x : Sample M) : Prop where
  budget : p * grade x + slack x = k * width x
  count : ∀ i, ∑ b ∈ univ.filter (fun b : Word M => b i), col x b = grade x
  allow : ∀ b, col x b ≠ 0 → S b

variable {S : Word M → Prop} {x y : Sample M}

theorem zero : Good p k S 0 := by
  constructor <;> simp [width,grade,col,slack]

theorem add (x y : Sample M) (hx : Good p k S x) (hy : Good p k S y) :
    Good p k S (x+y) := by
  have hc : col (x+y) = col x + col y := rfl
  constructor
  · change p*(grade x + grade y) + (slack x + slack y) = k*∑ b, col (x+y) b
    rw [hc,mul_add,add_add_add_comm,hx.budget,hy.budget,← mul_add]
    simp [width,sum_add_distrib]
  · intro i; simp [hc,sum_add_distrib,hx.count i,hy.count i,grade]
  · intro b h
    by_cases hz : col x b = 0
    · exact hy.allow b (by simpa [hc,hz] using h)
    · exact hx.allow b hz

theorem sub (x y : Sample M) (hx : Good p k S x) (hy : Good p k S y) (hle : y ≤ x) :
    Good p k S (x-y) := by
  have hh : x-y+y = x := funext fun i => Nat.sub_add_cancel (hle i)
  have h₁ : grade (x-y) + grade y = grade x := congrArg grade hh
  have h₂ : slack (x-y) + slack y = slack x := congrArg slack hh
  have h₃ (b) : col (x-y) b + col y b = col x b := congrArg (fun z => col z b) hh
  constructor
  · apply Nat.add_right_cancel (m := k*width y)
    conv => lhs; rw [← hy.budget,add_add_add_comm,← mul_add,h₁,h₂,hx.budget]
    rw [← mul_add,width,width,width,← sum_add_distrib]
    simp_rw [h₃]
  · intro i
    apply Nat.add_right_cancel (m := grade y)
    rw [h₁,← hy.count i,← sum_add_distrib]
    simp_rw [h₃,hx.count]
  · intro b hb
    exact hx.allow b (by rw [← h₃]; omega)

def space (p k : ℕ) (S : Word M → Prop) := solMonoid (Good p k S) zero add

theorem finite : (space p k S).FG := solMonoid_fg _ _ _ sub

theorem tight (h : Ratio p k) (hx : Good p k S x) (hz : slack x = 0) :
    ∃ t, grade x = k*t ∧ width x = p*t ∧ Valid p k (t,col x) := by
  have e := hx.budget
  rw [hz,add_zero] at e
  obtain ⟨t,hg,hn⟩ := Distant.grid_eq h e
  exact ⟨t,hg,hn,hn,fun i => (hx.count i).trans hg⟩

theorem lists (hx : Good p k S x) :
    ∃ X : M → Finset (Fin (width x)), (∀ i, (X i).card = grade x) ∧ data X = col x := by
  obtain ⟨f,_,he⟩ := list_of_counts (col x) (show ∑ b, col x b = width x from rfl)
  let X (i : M) := univ.filter fun o => f o i
  refine ⟨X,fun i => (he _).trans (hx.count i),?_⟩
  have hf : membership X = f := by funext o j; simp [X,membership]
  funext b
  rw [data,hf,hist,he (fun w => w = b)]
  simp [sum_filter]

theorem encode (X : M → Finset Ω) (hx : ∀ i, (X i).card = s) (hn : p*s ≤ k*Fintype.card Ω)
    (hS : ∀ o, S (membership X o)) :
    Good p k S (pack s (k*Fintype.card Ω-p*s) (data X)) := by
  constructor
  · change p*s + (k*Fintype.card Ω-p*s) = k*(∑ b, data X b)
    rw [data_total,Nat.add_sub_of_le hn]
  · exact fun i => (data_count X i).trans (hx i)
  · intro b hb
    obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero (show data X b ≠ 0 from hb))
    exact (mem_filter.mp ho).2 ▸ hS o

def seen (G : SimpleGraph V) (a : M → V) : AddSubmonoid (Sample M) where
  carrier := {x | Seen G a (grade x) (width x) (col x)}
  zero_mem' := by
    change Seen G a 0 (width (0 : Sample M)) 0
    simpa [width,col] using (Seen.zero (G := G) (a := a))
  add_mem' := by
    intro x y hx hy
    change Seen G a (grade (x+y)) (width (x+y)) (col (x+y))
    have he : width (x+y) = width x + width y := by simp [width,col,sum_add_distrib]
    rw [he]
    exact Seen.add hx hy

theorem short (he : Free G a p k L) (hx : Good p k S x) (hs : 0 < slack x)
    (hl : grade x ≤ k*L) : x ∈ seen G a := by
  obtain ⟨X,hX,hu⟩ := lists hx
  suffices ∃ f : Fold G (Fin (width x)) (grade x), ∀ i, f.colors (a i) = X i by
    have ht := (seen_named X).mpr this
    rw [Fintype.card_fin,hu] at ht
    exact ht
  rcases (Nat.zero_le (grade x)).eq_or_lt with hg|hg
  · exact ⟨⟨fun _ => ∅,fun _ => hg,fun _ _ _ => by simp⟩,
      fun i => (card_eq_zero.mp ((hX i).trans hg.symm)).symm⟩
  · exact he hg hl (by rw [Fintype.card_fin,← hx.budget]; omega) X hX

end Sample
end FracDenom.Tables
