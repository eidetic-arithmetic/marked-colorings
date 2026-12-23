/-
A connected graph with all bit switches available at prescribed girth.
Every assignment and every switch setting are read on the same vertices.
-/
import FracDenom.BranchPanel

open Finset SimpleGraph
namespace FracDenom.Branch.Book
open Canopy

variable {W Ω : Type} [DecidableEq W] {s d g : ℕ} {A : Set W}
    (K : Book W) {B : K.Site → Slot K.Site} (J : Blocks B)

def panel : Panel W (Hub B) where
  graph A := net B J (K.stage A)
  root := home B K.head
  left w := pin B K.head (K.mark w)
  right w := pin B (K.mark w) K.head

theorem open_sample [Fintype Ω] [DecidableEq Ω] {σ : Fin s → W → Bool} (h : Silent A σ)
    (f : Fold K.graph Ω s) (he : ∀ w, f.joint K.head (K.mark w) =
      (univ.filter fun i => σ i w = true).card) :
    ∃ u : Fold (K.stage A) Ω s, u.colors = f.colors := by
  refine ⟨⟨f.colors,f.size,?_⟩,rfl⟩
  intro x y e
  rcases K.only A e with a|⟨w,hw,ew⟩
  · exact f.separate a
  have hd : Disjoint (f.colors K.head) (f.colors (K.mark w)) := by
    rw [← Fold.joint_zero,he]
    simp [h w hw]
  rcases ((edge_adj ..).mp ew).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hd
  · exact hd.symm

variable [Fintype W] {J} (h : Machine K.full K.forest.core 3 1 (d+6) g B J)

include h

theorem show_sample [Fintype Ω] [DecidableEq Ω] (hn : Fintype.card Ω = 3*s)
    {σ : Fin s → W → Bool} {f : Fold K.graph Ω s} (hf : Sample (Wood.restrict f) σ)
    (u : Fold ((K.panel J).graph A) Ω s) (he : ∀ v, f.colors v = u.colors (home B v)) :
    (K.panel J).Shows u σ := by
  have ht := h.port (F := K.stage A) (by rw [hn,one_mul]) u
  obtain ⟨e,hp,hb⟩ := hf
  refine ⟨fun w => ht K.head (K.mark w),e,hp.trans (he K.head),?_⟩
  intro i w
  change e i ∈ u.colors (pin B (K.mark w) K.head) ↔ _
  rw [ht,← he]
  exact hb i w true

theorem sound : (K.panel J).Sound (fun _ => K.Good) := by
  intro Ω _ _ s A hn u
  obtain ⟨q,hq⟩ := h.back (K.stage A) (by rw [hn,one_mul]) u
  let f : Fold K.graph Ω s := q.pull id (fun _ _ a => K.subset A a)
  obtain ⟨σ,hs,hf,hm⟩ := K.inspect hn f
  refine ⟨σ,hs,?_,K.show_sample h hn hf u (fun v => (hq v).symm)⟩
  intro w hw i
  have ht : Disjoint (f.colors K.head) (f.colors (K.mark w)) :=
    q.separate ((K.contact A w).mpr hw)
  have hz := f.joint_zero.mpr ht
  rw [hm] at hz
  cases hi : σ i w
  · rfl
  · exact (notMem_empty i (card_eq_zero.mp hz ▸
      (show i ∈ univ.filter (fun j => σ j w = true) from mem_filter.mpr ⟨mem_univ _,hi⟩))).elim

theorem complete : (K.panel J).Complete (fun _ => K.Good) := by
  intro s A σ hs ht
  obtain ⟨f,hf,hm⟩ := K.write hs
  obtain ⟨q,hq⟩ := K.open_sample ht f hm
  have hn : Fintype.card (Fin s × Fin 3) = 3*s := by simp [mul_comm]
  obtain ⟨u,hu⟩ := h.extend (K.stage A) (by rw [hn,one_mul]) q
  exact ⟨u,K.show_sample h hn hf u (fun v => (congrFun hq.symm v).trans (hu v))⟩

theorem spec : (K.panel J).Realizes (fun _ => K.Good) (degree 3 (d+6)) g := by
  refine ⟨fun A => h.connected (K.connected.mono (K.subset A)),
    fun A => (h.setting (K.mono A)).1,fun A => (h.setting (K.mono A)).2,
    ?_,?_,?_,?_,?_,?_,?_,K.sound h,K.complete h⟩
  · intro A
    have he : K.forest.core.Nonempty := ⟨K.head,K.forest.inside _⟩
    simpa [panel] using h.lower (K.stage A) he
  · intro A w
    exact (congrArg (net B J) (K.change_one A w)).trans (net_edge J ..)
  · exact fun A w => (read_edge J _ _ _).trans (K.contact A w)
  · intro w e
    have he : K.head = K.mark w := congrArg Sigma.fst e
    exact nomatch he
  · intro w v e
    have he : K.head = K.mark v := congrArg Sigma.fst e
    exact nomatch he
  · intro w v e
    have he : K.mark w = K.mark v := congrArg Sigma.fst e
    simpa [mark,flag] using he
  · intro w v e
    have ha (w : W) : K.full.Adj K.head (K.mark w) :=
      (K.contact _ _).mpr (Set.mem_univ _)
    have he := h.layout.separate K.head (K.forest.inside _) _ (ha w) _ (ha v)
      ((attach B K.head).injective e)
    simpa [mark,flag] using he

end FracDenom.Branch.Book
