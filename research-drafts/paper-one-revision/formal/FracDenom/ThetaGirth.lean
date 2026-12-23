/-
A detour around a single external edge needs at least eight steps.
Assign the two endpoint blocks heights 1 and 7, and every other
block height 4. Only the incident ports deviate by one.
-/
import FracDenom.ThetaCycle

open SimpleGraph
namespace FracDenom.Theta

variable {V : Type} {G : SimpleGraph V} {t : Slots V} {a b u v : V}

open Classical in
noncomputable def center (a b u : V) := if u = a then 1 else if u = b then 7 else (4 : ℕ)

open Classical in
noncomputable def height (a b u v : V) :=
  if u = a then if v = b then 0 else 2
  else if u = b then if v = a then 8 else 6
  else if v = a then 3 else if v = b then 5 else (4 : ℕ)

theorem near_center (a b u v : V) :
    height a b u v ≤ center a b u + 1 ∧ center a b u ≤ height a b u v + 1 := by
  unfold height center
  split_ifs <;> omega

theorem cross_height (hn : ¬(u = a ∧ v = b)) :
    height a b v u ≤ height a b u v + 1 := by
  unfold height
  split_ifs <;> first | decide | solve_by_elim

def Hits (G : SimpleGraph V) (t : Slots V) (x : Site V) (v : V) :=
  G.Adj x.1 v ∧ x.2 = pin (t x.1 v)

open Classical in
noncomputable def level (G : SimpleGraph V) (t : Slots V) (a b : V) (x : Site V) :=
  if h : ∃ v, Hits G t x v then height a b x.1 h.choose else center a b x.1

theorem level_edge (ht : Assigned G t) (a b : V) {x : Site V} (h : Hits G t x v) :
    level G t a b x = height a b x.1 v := by
  unfold level
  have he : ∃ v, Hits G t x v := ⟨_,h⟩
  rw [dite_eq_left he,ht x.1 _ _ he.choose_spec.1 h.1 (pin_inj (he.choose_spec.2.symm.trans h.2))]

theorem level_local (a b : V) {x y : Site V} (e : Distant.pieces V block |>.Adj x y)
    (G : SimpleGraph V) (t : Slots V) :
    level G t a b y ≤ level G t a b x + 1 := by
  classical
  obtain ⟨h,he⟩ := e
  unfold level
  split_ifs with h₁ h₂ h₃
  · obtain ⟨v,_,hv⟩ := h₁
    obtain ⟨u,_,hu⟩ := h₂
    rw [hv,hu] at he
    exact (pin_free _ _ he).elim
  · rw [h]
    exact (near_center ..).1
  · rw [← h]
    exact (near_center ..).2
  · rw [h]; omega

theorem level_step (ht : Assigned G t) (a b : V) (x y : Site V) (h : (net G t).Adj x y)
    (hn : s(point t a b,point t b a) ≠ s(x,y)) :
    level G t a b y ≤ level G t a b x + 1 := by
  rcases h with h|⟨h,hx,hy⟩
  · exact level_local a b h G t
  rw [level_edge ht a b (show Hits G t y x.1 from ⟨h.symm,hy⟩),
      level_edge ht a b (show Hits G t x y.1 from ⟨h,hx⟩)]
  apply cross_height
  rintro ⟨rfl,rfl⟩
  exact hn (by rw [show point t x.1 y.1 = x from Prod.ext rfl hx.symm,
      show point t y.1 x.1 = y from Prod.ext rfl hy.symm])

theorem external (ht : Assigned G t) (e : G.Adj a b)
    (w : (net G t).Walk (point t a b) (point t b a))
    (hw : s(point t a b,point t b a) ∉ w.edges) : 8 ≤ w.length := by
  have h := distance_bound (level_step ht a b) w hw
  rw [level_edge ht a b (show Hits G t (point t b a) a from ⟨e.symm,rfl⟩),
      level_edge ht a b (show Hits G t (point t a b) b from ⟨e,rfl⟩)] at h
  simpa [point,height,e.ne.symm] using h

theorem girth (ht : Assigned G t) : 8 ≤ (net G t).egirth := by
  have hb : ((8:ℕ) : ℕ∞) ≤ (Distant.pieces V block).egirth :=
    Distant.pieces_wide (g := 8) V (by simpa using block_girth)
  suffices ((8:ℕ) : ℕ∞) ≤ (net G t).egirth by simpa using this
  apply Girth.protect hb
  rintro ⟨x,i⟩ ⟨y,j⟩ e hn w hw
  obtain ⟨e,hi,hj⟩ := (show _ ∨ _ from e).resolve_left hn
  change i = pin (t x y) at hi
  change j = pin (t y x) at hj
  subst i j
  exact external ht e w hw

end FracDenom.Theta
