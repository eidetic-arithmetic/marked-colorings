/-
Reading back every old list. Away from the threshold one still
gets a quantitative lower bound at the same palette size.
-/
import FracDenom.LadderLift
import FracDenom.ThetaRatio

open Finset
namespace FracDenom.Ladder
open Theta (Slots Assigned Port)

variable {D s n k d : ℕ} {Ω V : Type} {G : SimpleGraph V} {t : Slots V}
    [Fintype Ω] [DecidableEq Ω]

def read (f : Fold (net D G t) Ω k) (v : V) :=
  core (cell f v) 0 ∩ core (cell f v) (3*D)

omit [Fintype Ω] in
theorem at_corner (f : Fold (net D G t) Ω k) (v : V) (p : Port) :
    read f v ⊆ f.colors (v,corner D p) := by
  unfold read core
  rw [show 2*(3*D) = 6*D by omega]
  fin_cases p
  · exact inter_subset_left.trans inter_subset_left
  · exact inter_subset_left.trans inter_subset_right
  · exact inter_subset_right.trans inter_subset_right
  · exact inter_subset_right.trans inter_subset_left

omit [Fintype Ω] in
theorem separate (f : Fold (net D G t) Ω k) {x y} (h : G.Adj x y) :
    Disjoint (read f x) (read f y) :=
  (f.separate (point_iff.mpr h)).mono (at_corner f x _) (at_corner f y _)

theorem extract (f : Fold (net D G t) Ω k) (hn : Fintype.card Ω = 2*k+d) :
    ∃ g : Fold G Ω (k-(D*d+3*D*((3*D+1)*d-k))), ∀ v, g.colors v ⊆ read f v := by
  have h (v) : k-(D*d+3*D*((3*D+1)*d-k)) ≤ (read f v).card := by
    have hs := core_size (cell f v) hn (Nat.zero_le _)
    have he := loss (cell f v) hn le_rfl
    have hh := card_sdiff_add_card_inter (core (cell f v) 0) (core (cell f v) (3*D))
    unfold read
    omega
  choose X hx he using fun v => exists_subset_card_eq (h v)
  exact ⟨⟨X,he,fun x y e => (separate f e).mono (hx x) (hx y)⟩,hx⟩

theorem signal (hd : 0 < D) (f : Fold (net D G t) Ω k)
    (hn : Fintype.card Ω = 2*k+d) (hk : k = (3*D+1)*d) :
    ∃ g : Fold G Ω ((2*D+1)*d), ∀ v, g.colors v = read f v ∧
      ∀ i ≤ 3*D, core (cell f v) i = g.colors v := by
  have hr (v) : read f v = core (cell f v) 0 := by
    unfold read
    rw [(exact_core (cell f v) hn hd hk le_rfl).1,inter_self]
  have hc (v) : (read f v).card = (2*D+1)*d := by
    rw [hr]
    exact (exact_core (cell f v) hn hd hk (Nat.zero_le _)).2
  refine ⟨⟨read f,hc,fun _ _ => separate f⟩,fun v => ⟨rfl,fun i hi => ?_⟩⟩
  exact (exact_core (cell f v) hn hd hk hi).1.trans (hr v).symm

theorem replicate (D : ℕ) (f : Fold G Ω s) (hn : Fintype.card Ω = 3*s) (ht : Assigned G t) :
    ∃ F : Fold (net D G t) (Ω × Label D) ((3*D+1)*s),
      ∀ v i, i ≤ 3*D → core (cell F v) i = copies D (f.colors v) := by
  rw [show (3*D+1)*s = s+D*(3*s) by ring]
  exact lift D f hn le_rfl ht

theorem lift_fold (D : ℕ) (ht : Assigned G t) (h : HasFold G s n) (hs : 3*s ≤ n) :
    HasFold (net D G t) (s+D*n) ((2*D+1)*n) := by
  classical
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := h
  obtain ⟨g,_⟩ := lift D f hn hs ht
  exact ⟨Ω × Label D,inferInstance,by rw [Fintype.card_prod,labels_size,hn,mul_comm],⟨g⟩⟩

theorem read_fold [Nonempty V] (hd : 0 < D) (h : HasFold (net D G t) k n) :
    ∃ d : ℕ, n = 2*k+d ∧ k ≤ (3*D+1)*d ∧ HasFold G (k-(D*d+3*D*((3*D+1)*d-k))) n := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := h
  have he := Two.edge_lower (rail₀ (D := D) (i := 0) (by omega))
    (s := k) (n := n) ⟨Ω,_,hn,⟨cell f v⟩⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨g,_⟩ := extract f hn
  exact ⟨d,rfl,floor (cell f v) hn hd,Ω,i,hn,⟨g⟩⟩

end FracDenom.Ladder
