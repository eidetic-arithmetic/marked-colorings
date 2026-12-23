/-
Place any derivation in a free triangular face. Before adding a
constraint or using the three children, replace all three corners
by fresh copies. No original corner is used more than four times.
-/
import FracDenom.BalancePlace

noncomputable section
namespace FracDenom.Balance

variable {scl : ℕ}
open Excess Halves Finset

variable {P Q R : Rule} {i j k a b c n l : ℕ} {t : Test}

theorem Place.grow (h : Place scl P n i j k) (hl : n ≤ l) (ha : i ≤ a)
    (hb : j ≤ b) (hc : k ≤ c) : Place scl P l a b c := by
  constructor
  intro B x y z f ho
  obtain ⟨C,E,d,e,m,g⟩ := h.run ho
  refine ⟨C,E,d.grow hl,e,⟨?_,m.new⟩,g⟩
  intro p hp
  have mono (x : Point) {i j} (h : i ≤ j) : fee p x i ≤ fee p x j := by
    by_cases e : p = x <;> simp [fee,e,h]
  exact (m.old p hp).trans (Nat.add_le_add (Nat.add_le_add (mono x ha) (mono y hb)) (mono z hc))

theorem Place.nil : Place scl idle 0 0 0 0 := by
  constructor
  intro B x y z f ho
  refine ⟨B,[],⟨Board.Inc.refl B,⟨by simp⟩,by omega,by simp,
    fun _ _ h _ => .inl h⟩,fun _ h => .inl h,⟨?_,?_⟩,?_,?_⟩
  · exact fun _ _ => Nat.zero_le _
  · exact fun _ _ => Nat.zero_le _
  · intros; trivial
  intro Ω _ _ k m hn hk F h
  exact ⟨F,by simp [Reads],fun _ _ => rfl⟩

theorem Place.swap (h : Place scl P n i j k) : Place scl P.swap n j i k := by
  constructor
  intro B x y z f ho
  obtain ⟨C,E,d,e,m,g⟩ := h.run ho.swap
  exact ⟨_,_,d,fun _ t => (e t).imp_right f.swap_inner.mp,m.swap,g.read,g.fill⟩

theorem Place.turn (h : Place scl P n i j k) : Place scl P.turn n i k j := by
  constructor
  intro B x y z f ho
  obtain ⟨C,E,d,e,m,g⟩ := h.run ho.turn
  exact ⟨_,_,d,fun _ t => (e t).imp_right f.turn_inner.mp,m.turn,g.read,g.fill⟩

theorem Place.edit (h : Place scl P n i j k) (e : OnScale scl P Q) : Place scl Q n i j k := by
  constructor
  intro B x y z f ho
  obtain ⟨C,E,d,g,m,p⟩ := h.run ho
  exact ⟨_,_,d,g,m,fun hn hk F t => (e hn hk _ _ _).1 (p.read hn hk F t),
    fun hn hk F t => p.fill hn hk F ((e hn hk _ _ _).2 t)⟩

theorem Place.side (h : Place scl P n i j k) (ht : t.cost ≤ (3*scl)) :
    Place scl (require t P) (n+1) (i+1) (j+1) k := by
  constructor
  intro B x y z f ho
  obtain ⟨C,E,d,g,m,p⟩ := h.run ho
  let r : Request Point := ⟨x,y,some t⟩
  refine ⟨C,r::E,⟨d.inc,⟨?_⟩,by have := d.count; omega,?_,?_⟩,g,m.side ho t,?_,?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|e
    · exact ⟨by simpa [r,Request.limit] using ht,f.ne,d.inc.keep
        (ho.holds (.inl rfl) (.inr (.inl rfl)))⟩
    exact d.fits.ok _ e
  · rw [List.length_cons]; have := d.length; omega
  · intro a b h e
    exact (d.edges h e).imp_right (fun ⟨u,hu,g⟩ => ⟨u,List.mem_cons_of_mem _ hu,g⟩)
  · intro Ω _ _ k m hn hk F h
    exact ⟨h r (List.mem_cons_self ..) t rfl,
      p.read hn hk F (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩
  intro Ω _ _ k m hn hk F h
  obtain ⟨G,hg,he⟩ := p.fill hn hk F h.2
  refine ⟨G,?_,he⟩
  intro s hs
  rcases List.mem_cons.mp hs with rfl|e
  · intro u hu
    obtain rfl := Option.some.inj hu
    change Test.check _ true m (G x) (G y)
    rw [he x ho.left,he y ho.mid]
    exact h.1
  exact hg _ e

theorem same {Ω : Type} [DecidableEq Ω] {k : ℕ} {A B : State Ω k}
    (h : k ≤ meet A B) : A = B := by
  unfold meet at h
  have ha := eq_of_subset_of_card_le (inter_subset_left (s₁ := A.val) (s₂ := B.val))
    (A.property.trans_le h)
  have hb := eq_of_subset_of_card_le (inter_subset_right (s₁ := A.val) (s₂ := B.val))
    (B.property.trans_le h)
  exact Subtype.ext (ha.symm.trans hb)

theorem Place.copy (h : Place scl P n i j k) (hi : i+4 ≤ 15) : Place scl P (n+2) 2 (j+1) (k+1) := by
  have h₁ := ((Place.nil (scl := scl)).turn.side (t := .low (3*scl)) le_rfl).turn
  have h₂ := h.swap.turn
  have g := h₁.node Place.nil h₂ (by omega)
  rw [show n+2 = 1+1+0+n by omega,add_comm j 1,add_comm k 1]
  refine g.edit ?_
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,⟨he,_⟩,_,q⟩
    have eq : X = W := same (hk.trans_le he)
    subst W; exact q
  intro t
  exact ⟨X,⟨show (3*scl)*m = meet X X by simp [meet,X.property,hk],trivial⟩,trivial,t⟩

theorem Place.refresh (h : Place scl P n 9 9 9) : Place scl P (n+6) 4 4 4 := by
  have hx := h.copy (by decide)
  have hy := (hx.swap.copy (by decide)).swap
  have hz := (hy.turn.swap.copy (by decide)).swap.turn
  exact hz.grow (by omega) (by decide) (by decide) (by decide)

theorem Scheme.place (h : Scheme scl P n) : Place scl P (7*n) 4 4 4 := by
  induction h with
  | nil => exact Place.nil.grow (by decide) (by decide) (by decide) (by decide)
  | swap _ ih => exact ih.swap
  | turn _ ih => exact ih.turn
  | grow h _ ih => exact ih.grow (by omega) le_rfl le_rfl le_rfl
  | edit h _ ih => exact ih.edit h
  | side ht _ ih =>
    have g := ih.side ht
    exact ((g.grow le_rfl (by decide) (by decide) (by decide)).refresh).grow
      (by omega) le_rfl le_rfl le_rfl
  | node _ _ _ a b c =>
    exact ((a.node b c (by decide)).refresh).grow (by omega) le_rfl le_rfl le_rfl

theorem Draw.place (h : Draw P n) : Place 32 P (7*n) 4 4 4 := h.on_scale.place

end FracDenom.Balance
