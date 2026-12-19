/-
Delete and suppress down to a system with at most linearly many
vertices and links in the cycle rank and number of marks.
-/
import FracDenom.ExcessMove

open SimpleGraph Finset
namespace FracDenom.Excess

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {P S : Finset V}
    {E : Finset (Link V)} {v w : V} {r : ℕ}

theorem handshake (h : Within S E) : ∑ v ∈ S, load v E = 2*E.card := by
  have hs (v : V) (l : Link V) :
      (if hits v l then 1 else 0) + (if loopAt v l then 1 else 0) =
      (if v = l.x then 1 else 0) + (if v = l.y then 1 else 0) := by
    simp only [(eq_comm : v = l.x ↔ _),(eq_comm : v = l.y ↔ _)]
    by_cases a : l.x = v <;> by_cases b : l.y = v <;>
      simp [hits,loopAt,a,b]
  simp only [load,atV,card_filter,← sum_add_distrib,hs]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ E, 2 := by
      refine sum_congr rfl fun l hl => ?_
      obtain ⟨hx,hy⟩ := h _ hl
      simp [sum_add_distrib,hx,hy]
    _ = _ := by simp [mul_comm]

theorem Represents.exists_link (h : Represents G S E) (hg : G.Connected)
    (hv : v ∈ S) (hw : w ∈ S) (hn : v ≠ w) : ∃ l ∈ atV v E, ¬ loopAt v l := by
  obtain ⟨l,hl,he⟩ := h.cross hg hv hw hn
  refine ⟨l,mem_filter.mpr ⟨hl,?_⟩,?_⟩
  · unfold hits; tauto
  unfold loopAt; tauto

theorem Represents.reduce (h : Represents G S E) (hw : Within S E) (hg : G.Connected)
    (hv : v ∈ S) (hu : w ∈ S) (hn : v ≠ w) (ht : load v E ≤ 2) :
    ∃ F, Within (S.erase v) F ∧ Represents G (S.erase v) F ∧ F.card + 1 ≤ E.card := by
  have he := partition v E
  obtain ⟨l,hl,hnl⟩ := h.exists_link hg hv hu hn
  have hp : 0 < (atV v E).card := card_pos.mpr ⟨l,hl⟩
  unfold load at ht
  by_cases ha : (atV v E).card = 1
  · have hh := eq_of_subset_of_card_le (singleton_subset_iff.mpr hl) (by simp [ha])
    exact ⟨_,hw.away v,h.leaf hw hh.symm hnl,by omega⟩
  have h₂ : (atV v E).card = 2 := by omega
  have hh : ∀ i ∈ atV v E, ¬loopAt v i := by
    intro i hi hi'
    have hp' : 0 < (E.filter (loopAt v)).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,hi'⟩⟩
    omega
  obtain ⟨i,j,_,he'⟩ := card_eq_two.mp h₂
  have hi : i ∈ atV v E := by simp [he']
  have hj : j ∈ atV v E := by simp [he']
  refine ⟨_,?_,h.join hw he' (hh i hi) (hh j hj),?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl|h'
    · exact ⟨hw.other hi (hh i hi),hw.other hj (hh j hj)⟩
    exact hw.away v _ h'
  have := card_insert_le (pair v i j) (away v E)
  omega

theorem density (hw : Within S E) (hp : P ⊆ S)
    (h₁ : ∀ v ∈ S, 1 ≤ load v E)
    (h₂ : ∀ v ∈ S, v ∉ P → 3 ≤ load v E) :
    3*S.card ≤ 2*E.card + 2*P.card := by
  calc
    _ = ∑ _ ∈ S, (3 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ v ∈ S, (load v E + if v ∈ P then 2 else 0) := by
      refine sum_le_sum fun v hv => ?_
      by_cases h : v ∈ P
      · rw [ite_eq_left h]; have := h₁ v hv; omega
      rw [ite_eq_right h,add_zero]
      exact h₂ v hv h
    _ = _ := by rw [sum_add_distrib,handshake hw,sum_ite_mem,inter_eq_right.mpr hp]; simp [mul_comm]

structure Core (G : SimpleGraph V) (P : Finset V) (r : ℕ) where
  sites : Finset V
  links : Finset (Link V)
  keep : P ⊆ sites
  inside : Within sites links
  represents : Represents G sites links
  size : sites.card+1 ≤ 2*r+2*P.card
  count : links.card+2 ≤ 3*r+2*P.card

theorem compress (hg : G.Connected) (h : Represents G S E) (hw : Within S E)
    (hp : P ⊆ S) (hr : E.card+1 ≤ S.card+r) (p : V) (h₀ : p ∈ P) :
    Nonempty (Core G P r) := by
  generalize hx : S.card = t
  induction t using Nat.strong_induction_on generalizing S E with
  | ind t ih =>
    by_cases hm : ∀ v ∈ S, v ∉ P → 3 ≤ load v E
    · have hs : S.card+1 ≤ 2*r+2*P.card := by
        have hp₀ : 0 < P.card := card_pos.mpr ⟨p,h₀⟩
        by_cases hn : S.card ≤ 1
        · omega
        have hd : ∀ v ∈ S, 1 ≤ load v E := by
          intro v hv
          obtain ⟨w,hw'⟩ := card_pos.mp (show 0 < (S.erase v).card by
            rw [card_erase_of_mem hv]; omega)
          obtain ⟨hne,hs⟩ := mem_erase.mp hw'
          obtain ⟨l,hl,_⟩ := h.exists_link hg hv hs (Ne.symm hne)
          have := card_pos.mpr (show (atV v E).Nonempty from ⟨l,hl⟩)
          unfold load; omega
        have := density hw hp hd hm
        omega
      exact ⟨⟨S,E,hp,hw,h,hs,by omega⟩⟩
    push Not at hm
    obtain ⟨v,hv,hvp,hk⟩ := hm
    obtain ⟨F,hF,hR,hc⟩ := h.reduce hw hg hv (hp h₀) (fun e => hvp (e.symm ▸ h₀)) (by omega)
    have her : P ⊆ S.erase v :=
      fun w hw => mem_erase.mpr ⟨fun e => hvp (e ▸ hw),hp hw⟩
    have ht : (S.erase v).card < S.card := card_erase_lt_of_mem hv
    rw [card_erase_of_mem hv] at ht
    exact ih _ (by rw [← hx,card_erase_of_mem hv]; exact ht) hR hF her
      (by rw [card_erase_of_mem hv]; omega) rfl

omit [DecidableEq V] in
theorem small [Fintype V] [Fintype G.edgeSet] (hg : G.Connected)
    (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r) (hp : P.Nonempty) :
    Nonempty (Core G P r) := by
  classical
  obtain ⟨p,hp⟩ := hp
  obtain ⟨E,hw,h,he⟩ := start G
  exact compress hg h hw (subset_univ P) (by rw [card_univ]; omega) p hp

end FracDenom.Excess
