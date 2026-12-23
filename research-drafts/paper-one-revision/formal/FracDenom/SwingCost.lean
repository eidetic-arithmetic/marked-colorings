/-
Two closure operations. The scalar price need not come from a
connected graph. Every two-mark construction stays connected.
-/
import FracDenom.SwingJoin

open Finset SimpleGraph
namespace FracDenom.Swing

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {x y : V}
    {f g : ℕ → ℕ} {F K : ℕ → ℕ → ℕ} {s z n : ℕ}

def Price (f : ℕ → ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ∀ s, foldPrice G s = f s

def Law (G : SimpleGraph V) (x y : V) (F : ℕ → ℕ → ℕ) :=
  ∀ s z n, pairCount G x y s n z ↔ z ≤ s ∧ F s z ≤ n

def Cost (F : ℕ → ℕ → ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
    G.Connected ∧ x ≠ y ∧ Law G x y F

theorem Law.missing (h : Law G x y F) : ¬ G.Adj x y := by
  intro he
  obtain ⟨_,_,_,u,_,hu⟩ := (h 1 1 (F 1 1)).mpr ⟨le_rfl,le_rfl⟩
  have hl : u.joint x y = 1 := hu ()
  rw [u.joint_zero.mpr (u.separate he)] at hl
  omega

theorem Law.named (h : Law G x y F) {A : Type} [Fintype A] [DecidableEq A]
    {X Y : Finset A} (hx : X.card = s) (hy : Y.card = s) :
    PairSets G x y s X Y ↔ F s (X ∩ Y).card ≤ Fintype.card A := by
  rw [PairSets.iff hx hy,h,and_iff_right ((card_le_card inter_subset_left).trans_eq hx)]

theorem Law.edge [Fintype V] (h : Law G x y F) (hd : x ≠ y) (s : ℕ) :
    foldPrice (G ⊔ edge x y) s = F s 0 := by
  classical
  apply eq_of_forall_ge_iff
  intro n
  rw [foldPrice.le,← pairCount.join_iff hd,h,and_iff_right (Nat.zero_le _)]

theorem Law.minimum [Fintype V] (h : Law G x y F) (s : ℕ)
    (hl : ∀ z ≤ s, F s s ≤ F s z) : foldPrice G s = F s s := by
  classical
  apply le_antisymm
  · obtain ⟨A,i,_,u,hn,_⟩ := (h s s (F s s)).mpr ⟨le_rfl,le_rfl⟩
    exact HasFold.bound ⟨A,i,hn,⟨u⟩⟩
  obtain ⟨A,i,hn,⟨u⟩⟩ := foldPrice.has G s
  exact (hl _ (u.joint_le x y)).trans ((h s (u.joint x y) _).mp
    ⟨_,i,inferInstance,u,hn,fun _ => rfl⟩).2

theorem link_price [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (s : ℕ) :
    foldPrice (link G H) s = foldPrice G s + foldPrice H s := by
  classical
  apply le_antisymm
  · obtain ⟨A,i,ha,⟨u⟩⟩ := foldPrice.has G s
    obtain ⟨B,j,hb,⟨v⟩⟩ := foldPrice.has H s
    exact HasFold.bound ⟨_,inferInstance,by rw [Fintype.card_sum,ha,hb],⟨joinFold u v⟩⟩
  obtain ⟨A,i,hn,⟨u⟩⟩ := foldPrice.has (link G H) s
  obtain ⟨S,w,he,_⟩ := split u
  have hg : HasFold G s S.card := ⟨S,inferInstance,Fintype.card_coe _,⟨w⟩⟩
  have := hg.bound
  have := he.bound
  have := card_le_univ S
  omega

theorem Price.add (hf : Price f) (hg : Price g) : Price (fun s => f s + g s) := by
  obtain ⟨V,i,G,h⟩ := hf
  obtain ⟨W,j,H,k⟩ := hg
  exact ⟨_,inferInstance,link G H,fun s => by rw [link_price,h,k]⟩

theorem Price.zero : Price (fun _ => 0) :=
  ⟨Empty,inferInstance,⊥,fun s => Nat.eq_zero_of_le_zero (by simpa using
    (HasFold.each (⊥ : SimpleGraph Empty) s).bound)⟩

theorem Price.sum {I : Type} (T : Finset I) (w : I → ℕ → ℕ) (h : ∀ i ∈ T, Price (w i)) :
    Price (fun s => ∑ i ∈ T, w i s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Price.zero
  | @insert a T ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h _ (mem_insert_of_mem hi)))

theorem Cost.add (h : Cost F) (hg : Price g) : Cost (fun s z => F s z + g s) := by
  classical
  obtain ⟨V,i,G,x,y,hc,hd,h⟩ := h
  obtain ⟨W,j,H,hg⟩ := hg
  refine ⟨_,inferInstance,link G H,.inl x,.inl y,linked hc H,fun e => hd (Sum.inl.inj e),?_⟩
  intro s z n
  constructor
  · rintro ⟨A,l,d,u,hn,hu⟩
    obtain ⟨S,v,he,hw⟩ := split u
    have ha := (h s z S.card).mp
      ⟨_,inferInstance,inferInstance,v,Fintype.card_coe _,fun _ => (hw x y).trans (hu ())⟩
    have hb := he.bound
    rw [hg] at hb
    have := card_le_univ S
    exact ⟨ha.1,by change F s z + g s ≤ n; have := ha.2; omega⟩
  rintro ⟨hz,hz'⟩
  obtain ⟨A,l,d,u,ha,hu⟩ := (h s z (F s z)).mpr ⟨hz,le_rfl⟩
  obtain ⟨B,k,hb,⟨v⟩⟩ := foldPrice.has H s
  exact pairCount.pad ⟨_,inferInstance,inferInstance,joinFold u v,
    by rw [Fintype.card_sum,ha,hb,hg],fun _ => (join_count u v x y).trans (hu ())⟩ hz'

end FracDenom.Swing
