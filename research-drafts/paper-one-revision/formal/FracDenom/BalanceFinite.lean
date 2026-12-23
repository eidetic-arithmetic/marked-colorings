/-
A list of requests on the drawing becomes a list on the sites.
The auxiliary projection fixes every point used in a request.
-/
import FracDenom.BalanceFrame

noncomputable section
open SimpleGraph
namespace FracDenom.Balance

variable {scl : ℕ}

structure Complete (scl : ℕ) (B : Board) (E : Tasks) : Prop where
  fits : Fits scl B E
  full : ∀ ⦃p q⦄, B.D.Holds p q → p ≠ q → Connects E p q
  load : ∀ p, Balance.load E p ≤ 15

variable {B : Board} {E : Tasks} {x y : Site B}

def requests (a : Site B) (E : Tasks) := E.map (Request.map (project a))

theorem Fits.proper (h : Fits scl B E) (a : Site B) : Proper scl (requests a E) := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  obtain ⟨u,v⟩ := h.mem r hr
  refine ⟨(h.ok r hr).1,fun e => (h.ok r hr).2.1 ?_⟩
  exact (project_val a u).symm.trans ((congrArg Subtype.val e).trans (project_val a v))

theorem Fits.joins (h : Fits scl B E) (a : Site B) :
    Connects (requests a E) x y ↔ Connects E x.val y.val := by
  have hh (r) (hr : r ∈ E) :
      (Request.map (project a) r).joins x y ↔ r.joins x.val y.val := by
    obtain ⟨u,v⟩ := h.mem r hr
    simp only [Request.joins,Request.map,← Subtype.val_inj,project_val a u,project_val a v]
  constructor
  · rintro ⟨t,ht,g⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact ⟨r,hr,(hh r hr).mp g⟩
  rintro ⟨r,hr,g⟩
  exact ⟨_,List.mem_map_of_mem hr,(hh r hr).mpr g⟩

theorem Complete.base (h : Complete scl B E) (a : Site B) {S : SimpleGraph (Site B)}
    (hs : S ≤ frame B) : pending (requests a E) S = frame B := by
  ext x y
  rw [pending_iff,h.fits.joins]
  constructor
  · rintro (e|⟨hne,r,hr,hj⟩)
    · exact hs e
    have hh := (h.fits.ok r hr).2.2
    refine ⟨hne,?_⟩
    rcases hj with ⟨p,q⟩|⟨p,q⟩
    · rwa [← p,← q]
    rw [← p,← q]
    obtain ⟨i,u,v⟩ := hh
    exact ⟨i,v,u⟩
  intro e
  exact .inr ⟨e.1,h.full e.2 (Subtype.val_injective.ne e.1)⟩

theorem Complete.light (h : Complete scl B E) (a b : Site B) : Balance.load (requests a E) b ≤ 15 := by
  have e : Balance.load (requests a E) b = Balance.load E b.val := by
    apply load_at
    intro r hr
    obtain ⟨u,v⟩ := h.fits.mem r hr
    exact ⟨proj_eq a b u,proj_eq a b v⟩
  rw [e]; exact h.load _

variable {W : Type} [Fintype W] {G : SimpleGraph W} {f : Site B ↪ W}

theorem Complete.layout (h : Complete scl B E) (a : Site B)
    (t : Batch scl ⊥ (requests a E) G f) (e : (frame B).Adj x y) :
    Theta.Survives G ∧ PlanarEmbed.IsPlanar (G ⊔ edge (f x) (f y)) ∧
    TreewidthLE (G ⊔ edge (f x) (f y)) 3 := by
  have hb : edge x y ≤ frame B := by
    intro i j g
    rcases ((edge_adj ..).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact e.symm
  have hh := t.layout ⊥
  rw [h.base _ bot_le,bot_sup_eq,Dyad.map_empty,sup_bot_eq] at hh
  have hg := t.layout (edge x y)
  rw [h.base _ hb,bot_sup_eq,Dyad.map_line _ e.ne] at hg
  exact ⟨hh.strong (frame_survives _),hg.plane (frame_plane _),hg.width (frame_width _)⟩

theorem Complete.degree (h : Complete scl B E) (a : Site B)
    (t : Batch scl ⊥ (requests a E) G f) : DegLE G 75 := by
  intro w
  by_cases e : ∃ i, f i = w
  · obtain ⟨i,rfl⟩ := e
    have g := t.old i
    have q : Dyad.deg ⊥ i = 0 := by simp [Dyad.deg]
    rw [q,zero_add] at g
    exact g.trans (Nat.mul_le_mul_left _ (h.light a i))
  exact (t.new w (not_exists.mp e)).trans (by decide)

end FracDenom.Balance
