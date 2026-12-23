/-
Attaching a path preserves the entire family of outputs on all
settings, including the common list in every tight coloring.
-/
import FracDenom.TrayDevice

open SimpleGraph
namespace FracDenom.Tray.Rack
open Branch Girth ColoringTransport

variable {J V : Type} {P : Rack J V} {A : Set J} {d g Q s r : ℕ} {z : J → ℕ}
    {S : Table J}

def pad (P : Rack J V) (a : V) (m : ℕ) : Rack J (Long V m) :=
  ⟨fun A => tail (P.graph A) a m,old V m ∘ P.x,old V m ∘ P.y⟩

theorem gives.more (h : P.gives A s r z) (hr : 2*s ≤ r) (a : V) (m : ℕ) :
    (P.pad a m).gives A s r z := by
  obtain ⟨Ω,i,j,f,rfl,he,rfl⟩ := h
  obtain ⟨u,hu⟩ := add_lists a m hr f
  refine ⟨Ω,i,j,u,rfl,?_,?_⟩
  · intro k l
    simp only [pad,Function.comp_apply,hu,he k l]
  · funext k
    simp only [pad,Function.comp_apply,values,Fold.joint,hu]

theorem keep_tight {G : SimpleGraph V} {v : V} (h : NoSlack G 3 v) (a : V) (m : ℕ) :
    NoSlack (tail G a m) 3 (old V m v) := by
  intro s hs C hc hd
  exact h s hs (C ∘ old V m) (fun _ => hc _) (fun _ _ e => hd (Or.inl (map_adj_apply.mpr e)))

variable [Fintype V] [DecidableEq V]

theorem Works.more (h : P.Works S Q d g) (a : V) (m : ℕ) :
    (P.pad a m).Works S Q (d+2) g := by
  have he := (old V m).injective
  refine ⟨fun A => Series.connected _ _ _ _ (h.connected A) (connected_pathGraph_add_one _),
    ?_,fun A => wedge a 0 (h.wide A) (path_wide (m+1) g),?_,?_,?_,
    fun i j => he.ne (h.separate i j),he.comp h.first,he.comp h.second,
    fun A j => ⟨keep_tight (h.tight A j).1 a m,keep_tight (h.tight A j).2 a m⟩,?_,
    fun hs hz => (h.complete hs hz).more (by omega) _ _,
    fun hs hu hz ha => (h.spare hs hu hz ha).more (by omega) _ _⟩
  · intro A
    exact Series.degree (DegLE.of_le (by omega) (h.degree A))
      (DegLE.of_le (by omega) (path_degree _)) (Nat.add_le_add (h.degree A a) (path_degree _ _))
  · intro A
    apply le_fracChromaticNumber
    intro f
    let r := Series.one (P.graph A) (pathGraph (m+1)) a 0
    exact (h.lower A).trans ((fracChromaticNumber_le (pullFrac r (fun e => r.map_adj e) f)).trans_eq
      (pullFrac_weight _ _ _))
  · intro A j
    change tail _ _ _ = tail _ _ _ ⊔ _
    rw [h.toggle,tail,tail,Series.graph,Series.graph,map_sup_edge _ _ (h.separate j j),sup_right_comm]
    rfl
  · intro A j
    exact ⟨fun e => (h.marked A j).mp (left_adj e),fun hj =>
      Or.inl (map_adj_apply.mpr ((h.marked A j).mpr hj))⟩
  · intro A Ω _ _ s hn f
    exact h.sound hn (A := A) (f.pull (old V m) (fun _ _ e => Or.inl (map_adj_apply.mpr e)))

theorem Works.shorten (h : P.Works S Q d g) {L : ℕ} (e : L ≤ Q) : P.Works S L d g :=
  ⟨h.connected,h.degree,h.wide,h.lower,h.toggle,h.marked,h.separate,h.first,h.second,h.tight,h.sound,
    h.complete,fun hs hu => h.spare hs (hu.trans e)⟩

end FracDenom.Tray.Rack
