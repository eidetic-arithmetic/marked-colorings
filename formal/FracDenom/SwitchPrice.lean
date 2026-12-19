/-
Prices of the probe edge. Tight trials on the input buy extra order
for the long route. Two copies with extra unused symbols buy the
short route in the reverse direction.
-/
import FracDenom.SwitchFold
import FracDenom.Synchrony

open SimpleGraph
namespace FracDenom.Switch
variable {V : Type} {G : SimpleGraph V} {a y : V} {s d : ℕ} {on : Bool}

abbrev probe (G : SimpleGraph V) (a y : V) (on : Bool) :=
  graph G y on ⊔ edge (.inl a) mark

lemma terminal (h : Synchrony G a y) : Synchrony (graph G y on) (.inl a) mark := by
  obtain ⟨p,q,h1,h2,h3⟩ := h.left
  obtain ⟨r,t,e1,e2,e3⟩ := tile_triangle on out
  let i := old G y on
  let j := localMap G y on
  exact ⟨by simp [mark],⟨_,_,i.map_adj h1,i.map_adj h2,i.map_adj h3⟩,
    ⟨_,_,j.map_adj e1,j.map_adj e2,j.map_adj e3⟩,
    fun s z => tight_iff.trans (h.tight s z)⟩

variable [Fintype V] [DecidableEq V]

theorem same_face (G : SimpleGraph V) (y : V) :
    PreservesFace (graph G y false) (graph G y true) 3 ∧
    PreservesFace (graph G y true) (graph G y false) 3 := by
  refine ⟨fixed_face_iff.mpr ?_,by rw [update]; exact PreservesFace.mono le_sup_left 3⟩
  intro k _ _ f x z e
  rw [update] at e
  rcases e with e|e
  · exact f.separate e
  · rcases (edge_adj ..).mp e with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
    · exact tight_disjoint (Fintype.card_fin _) f
    · exact (tight_disjoint (Fintype.card_fin _) f).symm

theorem probe_iff :
    HasFold (probe G a y on) s (3*s+d) ↔
      ∃ w ≤ width on*d, pairCount G a y s (3*s+d) w :=
  (pairCount.join_iff (show (.inl a : Vertex V) ≠ mark by simp [mark])).symm.trans separate_iff

theorem extra_order (h : Synchrony G a y) (f : HasFold (probe G a y true) s (3*s+d)) :
    HasFold (probe G a y false) (s+d) (3*(s+d)+d) := by
  obtain ⟨w,hw,hg⟩ := probe_iff.mp f
  have hf := hg.add ((h.tight d d).mpr rfl)
  rw [show 3*s+d+3*d = 3*(s+d)+d by omega] at hf
  exact probe_iff.mpr ⟨w+d,by simp [width] at hw ⊢; omega,hf⟩

theorem extra_symbols (f : HasFold (probe G a y false) s (3*s+d)) :
    HasFold (probe G a y true) (2*s) (3*(2*s)+3*d) := by
  obtain ⟨w,hw,hg⟩ := probe_iff.mp f
  have hf := hg.add hg
  rw [← two_mul] at hf
  exact probe_iff.mpr ⟨w+w,by simp [width] at hw ⊢; omega,hf.pad (by omega)⟩

noncomputable def rise (G : SimpleGraph V) (a y : V) (on : Bool) :=
  fracChromaticNumber (probe G a y on) - 3

theorem mul_le (f : HasFold (probe G a y on) s (3*s+d)) (hs : 0 < s) :
    rise G a y on * s ≤ (d : ℝ) := by
  have h := (le_div_iff₀ (by positivity : 0 < (s : ℝ))).mp (f.ratio hs)
  unfold rise
  push_cast at h
  linarith

theorem attained (h : Synchrony G a y) (on : Bool) :
    ∃ s : ℕ, 0 < s ∧ ∃ d : ℕ, 0 < d ∧ HasFold (probe G a y on) s (3*s+d) ∧
      rise G a y on * s = (d : ℝ) := by
  have hp : 3 < fracChromaticNumber (probe G a y on) := (terminal h).positive
  obtain ⟨s,hs,⟨n,hn,he⟩,-⟩ := small_tight_fold (probe G a y on)
  have ht : 3*s < n := by
    have hl : 3*(s : ℝ) < n := he.symm ▸ mul_lt_mul_of_pos_right hp (by positivity)
    exact_mod_cast hl
  let d := n-3*s
  have eq : n = 3*s+d := by omega
  refine ⟨s,hs,d,by omega,eq ▸ hn,?_⟩
  rw [eq] at he
  unfold rise
  push_cast at he
  linarith

theorem rates (h : Synchrony G a y) :
    0 < rise G a y true ∧
    2 * rise G a y true ≤ 3 * rise G a y false ∧
    rise G a y false ≤ rise G a y true / (1 + rise G a y true) ∧
    rise G a y false < rise G a y true := by
  have hp : 0 < rise G a y true := sub_pos.mpr (terminal h).positive
  have h1 : 2 * rise G a y true ≤ 3 * rise G a y false := by
    obtain ⟨t,ht,d,_,f,he⟩ := attained h false
    have hu := mul_le (extra_symbols f) (by omega)
    push_cast at hu
    apply le_of_mul_le_mul_right _ (show 0 < (t : ℝ) by positivity)
    linarith
  have h2 : rise G a y false ≤ rise G a y true / (1 + rise G a y true) := by
    obtain ⟨t,ht,d,_,f,he⟩ := attained h true
    have hu := mul_le (extra_order h f) (by omega)
    push_cast at hu
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (t : ℝ) by positivity)
    nlinarith [congrArg (fun x => rise G a y false * x) he]
  exact ⟨hp,h1,h2,h2.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))⟩

end FracDenom.Switch
