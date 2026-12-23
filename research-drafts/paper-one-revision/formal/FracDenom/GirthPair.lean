/-
Installing a two-label link. Its degree budget is charged only to
the two base endpoints.
-/
import FracDenom.GirthAmbient

open Finset SimpleGraph
namespace FracDenom.Girth

variable {P : Type} {p n d : ℕ} {R S : SimpleGraph P} {H K : SimpleGraph (Point P n)}
    {i j : P}

def pair (e : i ≠ j) : Bool ↪ P :=
  ⟨fun u => if u then i else j,by
    intro a b
    cases a <;> cases b <;> simp [e,e.symm]⟩

def both (n : ℕ) (e : i ≠ j) : Point Bool n ↪ Point P n :=
  ⟨fun x => (pair e x.1,x.2),by
    intro x y he
    exact Prod.ext ((pair e).injective (congrArg Prod.fst he)) (congrArg (Prod.snd : Point P n → Fin n) he)⟩

theorem Links.union (a : Links R p H) (b : Links S p K) : Links (R ⊔ S) p (H ⊔ K) where
  projects e := e.imp (fun h => a.projects h) (fun h => b.projects h)
  hit := by
    intro v w e A B h₁ h₂ h₃
    rcases e with e|e
    · obtain ⟨x,hx,y,hy,he⟩ := a.hit e A B h₁ h₂ h₃
      exact ⟨x,hx,y,hy,Or.inl he⟩
    · obtain ⟨x,hx,y,hy,he⟩ := b.hit e A B h₁ h₂ h₃
      exact ⟨x,hx,y,hy,Or.inr he⟩

theorem Links.install {J : SimpleGraph (Point Bool n)} (h : Links ⊤ p J)
    (e : i ≠ j) : Links (edge i j) p (J.map (both n e)) := by
  refine ⟨?_,?_⟩
  · intro x y he
    obtain ⟨⟨a,u⟩,⟨b,v⟩,hab,rfl,rfl⟩ := (map_adj (both n e) J x y).mp he
    have hn : a ≠ b := (h.projects hab).ne
    cases a <;> cases b
    · exact (hn rfl).elim
    · exact (edge_adj i j j i).mpr ⟨Or.inr ⟨rfl,rfl⟩,e.symm⟩
    · exact (edge_adj i j i j).mpr ⟨Or.inl ⟨rfl,rfl⟩,e⟩
    · exact (hn rfl).elim
  · intro x y he A B ha hb hc
    rcases ((edge_adj ..).mp he).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨a,h₁,b,h₂,hab⟩ := h.hit (show (⊤ : SimpleGraph Bool).Adj true false from
        by simp) A B ha hb hc
      exact ⟨a,h₁,b,h₂,(map_adj (both n e) J _ _).mpr ⟨_,_,hab,rfl,rfl⟩⟩
    · obtain ⟨a,h₁,b,h₂,hab⟩ := h.hit (show (⊤ : SimpleGraph Bool).Adj false true from
        by simp) A B ha hb hc
      exact ⟨a,h₁,b,h₂,(map_adj (both n e) J _ _).mpr ⟨_,_,hab,rfl,rfl⟩⟩

variable [Fintype P]

def Charges (R : SimpleGraph P) (H : SimpleGraph (Point P n)) (d : ℕ) :=
  ∀ x, (nbr H x).card ≤ (nbr R x.1).card * d

theorem Charges.bound (h : Charges R H d) {D : ℕ} (hd : DegLE R D) : DegLE H (D*d) := by
  intro x
  rw [← card_nbr]
  exact (h x).trans (Nat.mul_le_mul_right _ ((card_nbr R x.1).trans_le (hd _)))

theorem Charges.add (h : Charges R H d) (e : i ≠ j) (he : ¬ R.Adj i j)
    {J : SimpleGraph (Point Bool n)} (hj : DegLE J d) :
    Charges (R ⊔ edge i j) (H ⊔ J.map (both n e)) d := by
  classical
  intro x
  let K := J.map (both n e)
  let T := R ⊔ edge i j
  have h₁ : nbr (H ⊔ K) x = nbr H x ∪ nbr K x := by
    ext; simp
  rw [h₁]
  refine (card_union_le ..).trans ?_
  apply le_trans (Nat.add_le_add_right (h x) _)
  have hsub : nbr R x.1 ⊆ nbr T x.1 :=
    fun _ ht => mem_nbr.mpr (Or.inl (mem_nbr.mp ht))
  by_cases hK : (nbr K x).Nonempty
  · have h₂ : (nbr R x.1).card + 1 ≤ (nbr T x.1).card := by
      obtain ⟨y,hy⟩ := hK
      obtain ⟨⟨a,u⟩,w,_,hx,_⟩ := (map_adj (both n e) J x y).mp (mem_nbr.mp hy)
      apply card_lt_card
      refine ⟨hsub,fun hn => ?_⟩
      subst x
      cases a
      · apply he
        exact (mem_nbr.mp (hn (mem_nbr.mpr (Or.inr
          ((edge_adj i j j i).mpr ⟨Or.inr ⟨rfl,rfl⟩,e.symm⟩))))).symm
      · exact he (mem_nbr.mp (hn (mem_nbr.mpr (Or.inr
          ((edge_adj i j i j).mpr ⟨Or.inl ⟨rfl,rfl⟩,e⟩)))))
    have h₃ := Nat.mul_le_mul_right d h₂
    rw [Nat.succ_mul] at h₃
    exact le_trans (Nat.add_le_add_left ((card_nbr K x).trans_le (DegLE.map _ hj x)) _) h₃
  · rw [not_nonempty_iff_eq_empty.mp hK,card_empty,add_zero]
    exact Nat.mul_le_mul_right _ (card_le_card hsub)

end FracDenom.Girth
