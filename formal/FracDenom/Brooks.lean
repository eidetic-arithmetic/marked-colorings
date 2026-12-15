/-
Brooks' theorem, and the gap it leaves in fractional chromatic numbers.

**Brooks' theorem** (`brooks`).  Let `d ≥ 3`.  A finite graph of maximum degree at most `d`
without a clique on `d + 1` vertices is `d`-colourable.

The proof is Lovász's, written with edge boundaries instead of paths and blocks.  A vertex set
`S` is *connected* (`Conn`) if every nonempty proper part of `S` has an edge to the rest of
`S`.  By strong induction on `|S|`, every `S` is `d`-colourable:

1. a vertex of degree `< d` in `S` is coloured last (`extend`);
2. if `S` is not connected, colour the parts separately (`glue`);
3. if `S - v` is not connected, colour both sides with `v` and permute colours so that they
   agree at `v`;
4. otherwise `S` is `d`-regular and `2`-connected, and not a clique.  Lovász's lemma
   (`exists_xyz`) gives `x` with non-adjacent neighbours `y, z` such that `S - y - z` is
   connected: from any induced path if `S` is `3`-connected, and otherwise from two minimal
   *ends* of `S - x` for a vertex `x` of a `2`-separator;
5. give `y` and `z` the same colour and colour `S - y - z` greedily towards `x`
   (`extend`): every vertex other than `x` has a neighbour coloured after it, and `x` sees at
   most `d - 1` colours.

**The gap** (`chi_gap`).  If `d ≥ 3` and `Δ(G) ≤ d`, then `χ_f(G) ≤ d` or `χ_f(G) ≥ d + 1`.
So a one-edge rise from `χ_f = 6` to a value in `(6, 7)` needs maximum degree at least `7`
(`rise_needs_degree`).
-/
import FracDenom.Basic
import FracDenom.Split

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Brooks

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {d : ℕ}

/-- A colouring proper on `S`. -/
def ProperOn (S : Finset V) (c : V → Fin d) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

/-- The neighbours of `v` in `S`. -/
def nb (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

/-- `S` is connected: every nonempty proper part has an edge to the rest of `S`. -/
def Conn (S : Finset V) : Prop :=
  ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ u ∈ U, ∃ w ∈ S, w ∉ U ∧ G.Adj u w

variable {G}

lemma mem_nb {S : Finset V} {v w : V} : w ∈ nb G S v ↔ w ∈ S ∧ G.Adj v w := Finset.mem_filter

lemma nb_mono {S T : Finset V} (h : S ⊆ T) (v : V) : nb G S v ⊆ nb G T v :=
  Finset.filter_subset_filter _ h

/-! ### Colouring greedily -/

/-- **Greedy extension.**  A precolouring proper on `P` extends to `P ∪ T` if every nonempty
`U ⊆ T` has a vertex with fewer than `d` neighbours in `U` and colours on `P`, together. -/
lemma extend (P : Finset V) (c0 : V → Fin d) (hc0 : ProperOn G P c0) :
    ∀ T : Finset V, Disjoint P T →
      (∀ U ⊆ T, U.Nonempty → ∃ w ∈ U, (nb G U w).card + ((nb G P w).image c0).card < d) →
      ∃ c : V → Fin d, (∀ v ∈ P, c v = c0 v) ∧ ProperOn G (P ∪ T) c := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hPT hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨c0, fun _ _ => rfl, by simpa using hc0⟩
    obtain ⟨w, hwT, hw⟩ := hT T subset_rfl hne
    obtain ⟨c, hcP, hc⟩ := ih (T.erase w) (Finset.erase_ssubset hwT)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hPT)
      (fun U hU hUne => hT U (hU.trans (Finset.erase_subset _ _)) hUne)
    have hwP : w ∉ P := fun h => Finset.disjoint_left.1 hPT h hwT
    -- the colours forbidden at `w`
    let F := ((nb G P w).image c0) ∪ ((nb G T w).image c)
    have hF : F.card < d := by
      calc F.card ≤ ((nb G P w).image c0).card + ((nb G T w).image c).card :=
            Finset.card_union_le _ _
        _ ≤ ((nb G P w).image c0).card + (nb G T w).card := by
            have := Finset.card_image_le (s := nb G T w) (f := c); omega
        _ < d := by omega
    obtain ⟨k, hk⟩ : ∃ k : Fin d, k ∉ F := by
      by_contra hall
      push Not at hall
      have : (univ : Finset (Fin d)) ⊆ F := fun k _ => hall k
      have := Finset.card_le_card this
      simp at this; omega
    refine ⟨Function.update c w k, fun v hv => ?_, ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hwP hv), hcP v hv]
    · have hPT' : P ∪ T = P ∪ T.erase w ∪ {w} := by
        ext v; by_cases hv : v = w <;> simp [hv, hwT]
      intro u hu v hv huv
      by_cases hu' : u = w
      · subst hu'
        have hvw : v ≠ u := fun h => G.irrefl (h ▸ huv)
        rw [Function.update_self, Function.update_of_ne hvw]
        intro hkv
        apply hk
        rcases Finset.mem_union.1 hv with hvP | hvT
        · exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨v, mem_nb.2 ⟨hvP, huv⟩, by rw [← hcP v hvP, hkv]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, mem_nb.2 ⟨hvT, huv⟩, hkv.symm⟩)
      by_cases hv' : v = w
      · subst hv'
        rw [Function.update_self, Function.update_of_ne hu']
        intro hku
        apply hk
        rcases Finset.mem_union.1 hu with huP | huT
        · exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨u, mem_nb.2 ⟨huP, huv.symm⟩, by rw [← hcP u huP, hku]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, mem_nb.2 ⟨huT, huv.symm⟩, hku⟩)
      rw [Function.update_of_ne hu', Function.update_of_ne hv']
      have hu2 : u ∈ P ∪ T.erase w := by
        rcases Finset.mem_union.1 hu with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hu', h⟩)
      have hv2 : v ∈ P ∪ T.erase w := by
        rcases Finset.mem_union.1 hv with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hv', h⟩)
      exact hc u hu2 v hv2 huv

/-- Gluing two colourings that agree on the overlap, with no edges between the two rests. -/
lemma glue {A B : Finset V} {c1 c2 : V → Fin d} (h1 : ProperOn G A c1) (h2 : ProperOn G B c2)
    (hagree : ∀ v ∈ A, v ∈ B → c1 v = c2 v)
    (hno : ∀ a ∈ A, ∀ b ∈ B, a ∉ B → b ∉ A → ¬ G.Adj a b) :
    ProperOn G (A ∪ B) (fun v => if v ∈ A then c1 v else c2 v) := by
  intro u hu v hv huv
  rcases Finset.mem_union.1 hu with huA | huB <;> rcases Finset.mem_union.1 hv with hvA | hvB
  · simp only [huA, hvA, ite_true]; exact h1 u huA v hvA huv
  · by_cases hvA : v ∈ A
    · simp only [huA, hvA, ite_true]; exact h1 u huA v hvA huv
    · by_cases huB : u ∈ B
      · simp only [huA, hvA, ite_true, ite_false]; rw [hagree u huA huB]; exact h2 u huB v hvB huv
      · exact absurd huv (hno u huA v hvB huB hvA)
  · by_cases huA : u ∈ A
    · simp only [huA, hvA, ite_true]; exact h1 u huA v hvA huv
    · by_cases hvB : v ∈ B
      · simp only [huA, hvA, ite_true, ite_false]; rw [hagree v hvA hvB]; exact h2 u huB v hvB huv
      · exact (hno v hvA u huB hvB huA huv.symm).elim
  · by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · simp only [huA, hvA, ite_true]; exact h1 u huA v hvA huv
      · simp only [huA, hvA, ite_true, ite_false]; rw [hagree u huA huB]; exact h2 u huB v hvB huv
    · by_cases hvA : v ∈ A
      · simp only [huA, hvA, ite_true, ite_false]; rw [hagree v hvA hvB]; exact h2 u huB v hvB huv
      · simp only [huA, hvA, ite_false]; exact h2 u huB v hvB huv

lemma proper_comp {S : Finset V} {c : V → Fin d} (h : ProperOn G S c) (e : Fin d ≃ Fin d) :
    ProperOn G S (e ∘ c) := fun u hu v hv huv hc => h u hu v hv huv (e.injective hc)


/-! ### Lovász's lemma -/

/-- An *end* of `Gp`: a nonempty part `E` whose neighbours in `Gp` lie in `E ∪ {c}`, with
something left over outside `E ∪ {c}`. -/
def IsEnd (Gp E : Finset V) (c : V) : Prop :=
  E ⊆ Gp ∧ E.Nonempty ∧ c ∈ Gp ∧ c ∉ E ∧ ((Gp \ E).erase c).Nonempty ∧
    ∀ e ∈ E, ∀ w ∈ Gp, G.Adj e w → w ∈ E ∨ w = c

lemma exists_min_end {Gp : Finset V} (Q : Finset V → Prop)
    (h : ∃ E c, IsEnd (G := G) Gp E c ∧ Q E) :
    ∃ E c, IsEnd (G := G) Gp E c ∧ Q E ∧
      ∀ E' c', IsEnd (G := G) Gp E' c' → Q E' → E.card ≤ E'.card := by
  classical
  have hex : ∃ n, ∃ E c, IsEnd (G := G) Gp E c ∧ Q E ∧ E.card = n := by
    obtain ⟨E, c, h1, h2⟩ := h; exact ⟨_, E, c, h1, h2, rfl⟩
  obtain ⟨E, c, h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨E, c, h1, h2, fun E' c' h1' h2' => ?_⟩
  rw [h3]; exact Nat.find_min' hex ⟨E', c', h1', h2', rfl⟩

/-- Inside a minimal end, removing one vertex leaves every part attached to the rest. -/
lemma end_local {Gp E : Finset V} {c : V} (hE : IsEnd (G := G) Gp E c) (Q : Finset V → Prop)
    (hQ : ∀ B, B ⊆ E → Q B)
    (hmin : ∀ E' c', IsEnd (G := G) Gp E' c' → Q E' → E.card ≤ E'.card)
    {v : V} (hv : v ∈ E) {B : Finset V} (hB : B ⊆ E.erase v) (hBne : B.Nonempty) :
    ∃ b ∈ B, ∃ w ∈ insert c E, w ∉ B ∧ w ≠ v ∧ G.Adj b w := by
  obtain ⟨hEG, -, hcG, hcE, -, hadj⟩ := hE
  by_contra hcon
  push Not at hcon
  have hBE : B ⊆ E := hB.trans (Finset.erase_subset _ _)
  have hend : IsEnd (G := G) Gp B v := by
    refine ⟨hBE.trans hEG, hBne, hEG hv, fun h => by simpa using hB h, ⟨c, ?_⟩, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨fun h => hcE (h ▸ hv), hcG, fun h => hcE (hBE h)⟩
    · intro b hb w hw hbw
      have h1 := hadj b (hBE hb) w hw hbw
      by_contra h2
      push Not at h2
      exact hcon b hb w (by rcases h1 with h1 | h1 <;> simp [h1]) h2.1 h2.2 hbw
  have := hmin B v hend (hQ B hBE)
  have := Finset.card_le_card hB
  rw [Finset.card_erase_of_mem hv] at this
  have : 0 < E.card := Finset.card_pos.2 ⟨v, hv⟩
  omega

/-- A `2`-connected graph has a neighbour of every vertex `x` inside every end of `S - x`. -/
lemma end_adj_x {S E : Finset V} {x c : V} (hx : x ∈ S)
    (hE : IsEnd (G := G) (S.erase x) E c) (h2 : Conn G (S.erase c)) : ∃ e ∈ E, G.Adj e x := by
  obtain ⟨hEG, hEne, hcG, hcE, -, hadj⟩ := hE
  have hcS : c ∈ S := Finset.mem_of_mem_erase hcG
  have hcx : c ≠ x := Finset.ne_of_mem_erase hcG
  have hES : E ⊆ S.erase c := fun e he => Finset.mem_erase.2
    ⟨fun h => hcE (h ▸ he), Finset.mem_of_mem_erase (hEG he)⟩
  have hxE : x ∉ E := fun h => by simpa using hEG h
  obtain ⟨e, he, w, hw, hwE, hew⟩ := h2 E hES hEne (fun h => hxE (h ▸ Finset.mem_erase.2 ⟨hcx.symm, hx⟩))
  refine ⟨e, he, ?_⟩
  by_cases hwx : w = x
  · exact hwx ▸ hew
  · have hwG : w ∈ S.erase x := Finset.mem_erase.2 ⟨hwx, Finset.mem_of_mem_erase hw⟩
    rcases hadj e he w hwG hew with h | h
    · exact absurd h hwE
    · exact absurd h (Finset.ne_of_mem_erase hw)

/-- **Lovász's lemma.** -/
lemma exists_xyz {S : Finset V} (hd : 3 ≤ d) (hreg : ∀ v ∈ S, d ≤ (nb G S v).card)
    (hconn : Conn G S) (h2 : ∀ v ∈ S, Conn G (S.erase v))
    (hnc : ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ¬ G.Adj u w) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ ¬ G.Adj y z ∧
      Conn G ((S.erase y).erase z) := by
  by_cases h3 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Conn G ((S.erase a).erase b)
  · -- `3`-connected: any induced path `y - x - z`
    obtain ⟨u, hu, w, hw, huw, hnuw⟩ := hnc
    let N := insert u (nb G S u)
    have hNS : N ⊆ S := Finset.insert_subset hu (Finset.filter_subset _ _)
    have hwN : w ∉ N := by
      simp only [N, Finset.mem_insert, mem_nb]; push Not; exact ⟨huw.symm, fun _ => hnuw⟩
    obtain ⟨a, ha, b, hb, hbN, hab⟩ := hconn N hNS ⟨u, Finset.mem_insert_self _ _⟩
      (fun h => hwN (h ▸ hw))
    have hau : a ≠ u := by
      rintro rfl; exact hbN (Finset.mem_insert_of_mem (mem_nb.2 ⟨hb, hab⟩))
    have haS : a ∈ S := hNS ha
    have hua : G.Adj u a := by
      rcases Finset.mem_insert.1 ha with h | h
      · exact absurd h hau
      · exact (mem_nb.1 h).2
    have hub : u ≠ b := fun h => hbN (h ▸ Finset.mem_insert_self _ _)
    have hnub : ¬ G.Adj u b := fun h => hbN (Finset.mem_insert_of_mem (mem_nb.2 ⟨hb, h⟩))
    exact ⟨a, haS, u, hu, b, hb, hua.symm, hab, hub, hnub, h3 u hu b hb hub⟩
  -- a `2`-separator `{x, b}`
  push Not at h3
  obtain ⟨x, hx, b0, hb0, hxb0, hnc0⟩ := h3
  unfold Conn at hnc0
  push Not at hnc0
  obtain ⟨U0, hU0, hU0ne, hU0ne', hno0⟩ := hnc0
  set Gp := S.erase x with hGp
  have hGpS : Gp ⊆ S := Finset.erase_subset _ _
  have hxGp : x ∉ Gp := by simp [hGp]
  have hend0 : IsEnd (G := G) Gp U0 b0 := by
    refine ⟨hU0.trans (Finset.erase_subset _ _), hU0ne, Finset.mem_erase.2 ⟨hxb0.symm, hb0⟩,
      fun h => by simpa using hU0 h, ?_, ?_⟩
    · obtain ⟨t, ht⟩ : ∃ t, t ∈ (S.erase x).erase b0 ∧ t ∉ U0 := by
        by_contra hc; push Not at hc
        exact hU0ne' (Finset.Subset.antisymm hU0 hc)
      exact ⟨t, Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase ht.1,
        Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase ht.1, ht.2⟩⟩⟩
    · intro e he w hw hew
      by_cases hwb : w = b0
      · exact Or.inr hwb
      · by_contra hwU
        push Not at hwU
        exact hno0 e he w (Finset.mem_erase.2 ⟨hwb, hw⟩) hwU.1 hew
  -- the first minimal end
  obtain ⟨E1, c1, hE1, -, hmin1⟩ := exists_min_end (G := G) (Gp := Gp) (fun _ => True)
    ⟨U0, b0, hend0, trivial⟩
  set R := (Gp \ E1).erase c1 with hR
  have hendR : IsEnd (G := G) Gp R c1 := by
    obtain ⟨hEG, hEne, hcG, hcE, hrest, hadj⟩ := hE1
    refine ⟨fun r hr => (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hr)).1, hrest, hcG,
      fun h => by simp [hR] at h, ?_, ?_⟩
    · obtain ⟨e, he⟩ := hEne
      exact ⟨e, by simp only [Finset.mem_erase, Finset.mem_sdiff, hR]; refine ⟨fun h => hcE (h ▸ he), hEG he, ?_⟩; tauto⟩
    · intro r hr w hw hrw
      by_cases hwc : w = c1
      · exact Or.inr hwc
      · left
        have hrR := hr
        simp only [hR, Finset.mem_erase, Finset.mem_sdiff] at hr ⊢
        refine ⟨hwc, hw, fun hwE => ?_⟩
        rcases hadj w hwE r hr.2.1 hrw.symm with h | h
        · exact hr.2.2 h
        · exact hr.1 h
  obtain ⟨E2, c2, hE2, hE2R, hmin2⟩ := exists_min_end (G := G) (Gp := Gp) (fun E => E ⊆ R)
    ⟨R, c1, hendR, subset_rfl⟩
  -- neighbours of `x` in the two ends
  obtain ⟨y, hyE1, hyx⟩ := end_adj_x hx hE1 (h2 c1 (hGpS hE1.2.2.1))
  obtain ⟨z, hzE2, hzx⟩ := end_adj_x hx hE2 (h2 c2 (hGpS hE2.2.2.1))
  have hzR := hE2R hzE2
  have hzE1 : z ∉ E1 := fun h => by simp [hR] at hzR; exact hzR.2.2 h
  have hzc1 : z ≠ c1 := fun h => by simp [hR] at hzR; exact hzR.1 h
  have hyS : y ∈ S := hGpS (hE1.1 hyE1)
  have hzS : z ∈ S := hGpS (hE2.1 hzE2)
  have hyz : y ≠ z := fun h => hzE1 (h ▸ hyE1)
  have hnyz : ¬ G.Adj y z := by
    intro h
    rcases hE1.2.2.2.2.2 y hyE1 z (hE2.1 hzE2) h with h' | h'
    · exact hzE1 h'
    · exact hzc1 h'
  refine ⟨x, hx, y, hyS, z, hzS, hyx.symm, hzx.symm, hyz, hnyz, ?_⟩
  -- `S - y - z` is connected
  set T := (S.erase y).erase z with hT
  have hxT : x ∈ T := by
    simp only [hT, Finset.mem_erase]
    exact ⟨fun h => G.irrefl (h ▸ hzx), fun h => G.irrefl (h ▸ hyx), hx⟩
  have hTS : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hc1S : c1 ∈ Gp := hE1.2.2.1
  have hc2S : c2 ∈ Gp := hE2.2.2.1
  -- the relevant facts about `E1 ∪ {c1}` and `E2 ∪ {c2}`
  have hyE1c : ∀ w ∈ insert c1 E1, w ∈ Gp := fun w hw => by
    rcases Finset.mem_insert.1 hw with h | h
    · exact h ▸ hc1S
    · exact hE1.1 h
  have hzE2c : ∀ w ∈ insert c2 E2, w ∈ Gp := fun w hw => by
    rcases Finset.mem_insert.1 hw with h | h
    · exact h ▸ hc2S
    · exact hE2.1 h
  have hz_notin1 : z ∉ insert c1 E1 := by simp [hzE1, hzc1]
  have hGpconn : Conn G Gp := h2 x hx
  have hc2y : c2 ≠ y := by
    intro hc2
    obtain ⟨hEG, ⟨e0, he0⟩, -, hcE, -, hadj⟩ := hE2
    have hne : E2 ≠ Gp := fun h => hcE (h ▸ hc2S)
    obtain ⟨e, he, w, hw, hwE, hew⟩ := hGpconn E2 hEG ⟨e0, he0⟩ hne
    rcases hadj e he w hw hew with h | h
    · exact hwE h
    · subst h; rw [hc2] at hew
      have heR := hE2R he
      simp only [hR, Finset.mem_erase, Finset.mem_sdiff] at heR
      rcases hE1.2.2.2.2.2 y hyE1 e heR.2.1 hew.symm with h' | h'
      · exact heR.2.2 h'
      · exact heR.1 h'
  have hyE2 : y ∉ E2 := fun h => by
    have := hE2R h; simp only [hR, Finset.mem_erase, Finset.mem_sdiff] at this
    exact this.2.2 hyE1
  have hy_notin2 : y ∉ insert c2 E2 := by
    simp only [Finset.mem_insert]; push Not; exact ⟨fun h => hc2y h.symm, hyE2⟩
  have memT : ∀ w, w ∈ T ↔ w ≠ z ∧ w ≠ y ∧ w ∈ S := fun w => by
    simp only [hT, Finset.mem_erase]
  have mem_of_Gp : ∀ w ∈ Gp, w ≠ y → w ≠ z → w ∈ T := fun w hw h1 h2' =>
    (memT w).2 ⟨h2', h1, hGpS hw⟩
  -- the core: no closed part of `T` avoids `x`
  have key : ∀ B ⊆ T, B.Nonempty → x ∉ B →
      (∀ b ∈ B, ∀ w ∈ T, w ∉ B → ¬ G.Adj b w) → False := by
    intro B hBT hBne hxB hcl
    have hBGp : B ⊆ Gp := fun b hb => Finset.mem_erase.2
      ⟨fun h => hxB (h ▸ hb), hTS (hBT hb)⟩
    -- `y` and `z` have neighbours in `B`
    have nbr : ∀ (p q : V), q ∈ S → p ∉ T → q ∉ T → (∀ w, w ∈ S → w ≠ p → w ≠ q → w ∈ T) →
        Conn G (S.erase q) → x ≠ q → ∃ b ∈ B, G.Adj b p := by
      intro p q hqS hpT hqT hrest hc hxq
      have hBsub : B ⊆ S.erase q := fun b hb => Finset.mem_erase.2
        ⟨fun h => hqT (h ▸ hBT hb), hTS (hBT hb)⟩
      obtain ⟨b, hb, w, hw, hwB, hbw⟩ := hc B hBsub hBne
        (fun h => hxB (h ▸ Finset.mem_erase.2 ⟨hxq, hx⟩))
      by_cases hwp : w = p
      · exact ⟨b, hb, hwp ▸ hbw⟩
      · exact absurd hbw (hcl b hb w (hrest w (Finset.mem_of_mem_erase hw) hwp
          (Finset.ne_of_mem_erase hw)) hwB)
    have hyT : y ∉ T := fun h => ((memT y).1 h).2.1 rfl
    have hzT : z ∉ T := fun h => ((memT z).1 h).1 rfl
    have hrest1 : ∀ w, w ∈ S → w ≠ y → w ≠ z → w ∈ T := fun w h1 h2' h3' =>
      (memT w).2 ⟨h3', h2', h1⟩
    obtain ⟨by', hby, hbyy⟩ := nbr y z hzS hyT hzT hrest1 (h2 z hzS)
      (fun h => G.irrefl (h ▸ hzx))
    obtain ⟨bz, hbz, hbzz⟩ := nbr z y hyS hzT hyT (fun w h1 h2' h3' => hrest1 w h1 h3' h2')
      (h2 y hyS) (fun h => G.irrefl (h ▸ hyx))
    -- so `c1, c2 ∈ B`
    have cin : ∀ (Ei : Finset V) (ci v : V) (Q : Finset V → Prop),
        IsEnd (G := G) Gp Ei ci → (∀ B', B' ⊆ Ei → Q B') →
        (∀ E' c', IsEnd (G := G) Gp E' c' → Q E' → Ei.card ≤ E'.card) →
        v ∈ Ei → v ∉ T → (∀ w ∈ insert ci Ei, w ≠ v → w ∈ T) →
        ∀ b ∈ B, G.Adj b v → ci ∈ B := by
      intro Ei ci v Q hEi hQ hmin hvE hvT hwT b hb hbv
      rcases hEi.2.2.2.2.2 v hvE b (hBGp hb) hbv.symm with h | h
      · obtain ⟨b', hb', w, hw, hwB1, hwv, hbw⟩ := end_local hEi Q hQ hmin hvE
          (B := B.filter (· ∈ Ei))
          (fun t ht => Finset.mem_erase.2 ⟨fun h' => hvT (h' ▸ hBT (Finset.mem_filter.1 ht).1),
            (Finset.mem_filter.1 ht).2⟩) ⟨b, Finset.mem_filter.2 ⟨hb, h⟩⟩
        have hb'B := (Finset.mem_filter.1 hb').1
        by_cases hwB : w ∈ B
        · rcases Finset.mem_insert.1 hw with h' | h'
          · exact h' ▸ hwB
          · exact absurd (Finset.mem_filter.2 ⟨hwB, h'⟩) hwB1
        · exact absurd hbw (hcl b' hb'B w (hwT w hw hwv) hwB)
      · exact h ▸ hb
    have hwT1 : ∀ w ∈ insert c1 E1, w ≠ y → w ∈ T := fun w hw hwy =>
      mem_of_Gp w (hyE1c w hw) hwy (fun h => hz_notin1 (h ▸ hw))
    have hwT2 : ∀ w ∈ insert c2 E2, w ≠ z → w ∈ T := fun w hw hwz =>
      mem_of_Gp w (hzE2c w hw) (fun h => hy_notin2 (h ▸ hw)) hwz
    have hc1B : c1 ∈ B := cin E1 c1 y (fun _ => True) hE1 (fun _ _ => trivial) hmin1 hyE1 hyT
      hwT1 by' hby hbyy
    have hc2B : c2 ∈ B := cin E2 c2 z (fun E => E ⊆ R) hE2 (fun B' hB' => hB'.trans hE2R) hmin2
      hzE2 hzT hwT2 bz hbz hbzz
    -- a third neighbour of `x`
    obtain ⟨w0, hw0⟩ : (((nb G S x).erase y).erase z).Nonempty := by
      rw [← Finset.card_pos]
      have h0 := hreg x hx
      have h1 := Finset.pred_card_le_card_erase (s := nb G S x) (a := y)
      have h2' := Finset.pred_card_le_card_erase (s := (nb G S x).erase y) (a := z)
      omega
    simp only [Finset.mem_erase, mem_nb] at hw0
    obtain ⟨hw0z, hw0y, hw0S, hxw0⟩ := hw0
    have hw0T : w0 ∈ T := (memT w0).2 ⟨hw0z, hw0y, hw0S⟩
    have hw0B : w0 ∉ B := fun h => hcl w0 h x hxT hxB hxw0.symm
    set A' := (T \ B).erase x with hA'
    have hA'T : A' ⊆ T := fun a ha => (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase ha)).1
    have hA'B : ∀ a ∈ A', a ∉ B := fun a ha => (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase ha)).2
    have hw0A : w0 ∈ A' := Finset.mem_erase.2 ⟨fun h => G.irrefl (h ▸ hxw0),
      Finset.mem_sdiff.2 ⟨hw0T, hw0B⟩⟩
    -- `A'` avoids both ends
    have notin : ∀ (Ei : Finset V) (ci v : V) (Q : Finset V → Prop),
        IsEnd (G := G) Gp Ei ci → (∀ B', B' ⊆ Ei → Q B') →
        (∀ E' c', IsEnd (G := G) Gp E' c' → Q E' → Ei.card ≤ E'.card) →
        v ∈ Ei → v ∉ T → (∀ w ∈ insert ci Ei, w ≠ v → w ∈ T) → ci ∈ B →
        ∀ a ∈ A', a ∉ Ei := by
      intro Ei ci v Q hEi hQ hmin hvE hvT hwT hciB a ha haE
      obtain ⟨a', ha', w, hw, hwB1, hwv, haw⟩ := end_local hEi Q hQ hmin hvE
        (B := A'.filter (· ∈ Ei))
        (fun t ht => Finset.mem_erase.2 ⟨fun h' => hvT (h' ▸ hA'T (Finset.mem_filter.1 ht).1),
          (Finset.mem_filter.1 ht).2⟩) ⟨a, Finset.mem_filter.2 ⟨ha, haE⟩⟩
      have ha'A := (Finset.mem_filter.1 ha').1
      have hwT' := hwT w hw hwv
      by_cases hwB : w ∈ B
      · exact hcl w hwB a' (hA'T ha'A) (hA'B a' ha'A) haw.symm
      · have hwx : w ≠ x := fun h => hxGp (h ▸ (by
          rcases Finset.mem_insert.1 hw with h' | h'
          · exact h' ▸ hEi.2.2.1
          · exact hEi.1 h'))
        have hwA : w ∈ A' := Finset.mem_erase.2 ⟨hwx, Finset.mem_sdiff.2 ⟨hwT', hwB⟩⟩
        rcases Finset.mem_insert.1 hw with h' | h'
        · exact hwB (h' ▸ hciB)
        · exact hwB1 (Finset.mem_filter.2 ⟨hwA, h'⟩)
    have hA1 := notin E1 c1 y (fun _ => True) hE1 (fun _ _ => trivial) hmin1 hyE1 hyT hwT1 hc1B
    have hA2 := notin E2 c2 z (fun E => E ⊆ R) hE2 (fun B' hB' => hB'.trans hE2R) hmin2 hzE2 hzT
      hwT2 hc2B
    have hA'Gp : A' ⊆ Gp := fun a ha => Finset.mem_erase.2
      ⟨Finset.ne_of_mem_erase ha, hTS (hA'T ha)⟩
    obtain ⟨a, ha, w, hw, hwA, haw⟩ := hGpconn A' hA'Gp ⟨w0, hw0A⟩
      (fun h => hA'B c1 (h ▸ hc1S) hc1B)
    by_cases hwy : w = y
    · subst hwy
      rcases hE1.2.2.2.2.2 w hyE1 a (hA'Gp ha) haw.symm with h | h
      · exact hA1 a ha h
      · exact hA'B a ha (h ▸ hc1B)
    by_cases hwz : w = z
    · subst hwz
      rcases hE2.2.2.2.2.2 w hzE2 a (hA'Gp ha) haw.symm with h | h
      · exact hA2 a ha h
      · exact hA'B a ha (h ▸ hc2B)
    have hwT' : w ∈ T := mem_of_Gp w hw hwy hwz
    have hwB : w ∈ B := by
      by_contra hwB
      exact hwA (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hw, Finset.mem_sdiff.2 ⟨hwT', hwB⟩⟩)
    exact hcl w hwB a (hA'T ha) (hA'B a ha) haw.symm
  intro U hUT hUne hUneT
  by_contra hcon
  push Not at hcon
  by_cases hxU : x ∈ U
  · obtain ⟨t, htT, htU⟩ : ∃ t ∈ T, t ∉ U := by
      by_contra h; push Not at h; exact hUneT (Finset.Subset.antisymm hUT h)
    refine key (T \ U) Finset.sdiff_subset ⟨t, Finset.mem_sdiff.2 ⟨htT, htU⟩⟩
      (fun h => (Finset.mem_sdiff.1 h).2 hxU) ?_
    intro b hb w hw hwB hbw
    have hwU : w ∈ U := by
      by_contra h; exact hwB (Finset.mem_sdiff.2 ⟨hw, h⟩)
    exact hcon w hwU b (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2 hbw.symm
  · exact key U hUT hUne hxU hcon

/-! ### Brooks' theorem -/

/-- **Brooks' theorem.**  If `d ≥ 3`, every vertex has at most `d` neighbours and there is no
clique on `d + 1` vertices, every vertex set is `d`-colourable. -/
theorem brooks (hd : 3 ≤ d) (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ d)
    (hcf : G.CliqueFree (d + 1)) (S : Finset V) : ∃ c : V → Fin d, ProperOn G S c := by
  have hnbd : ∀ S v, (nb G S v).card ≤ d := fun S v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans (hdeg v)
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨fun _ => ⟨0, by omega⟩, by simp [ProperOn]⟩
  -- 1. a vertex of small degree
  by_cases hlow : ∃ v ∈ S, (nb G S v).card < d
  · obtain ⟨v, hv, hlt⟩ := hlow
    obtain ⟨c0, hc0⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
    obtain ⟨c, -, hc⟩ := extend (S.erase v) c0 hc0 {v} (by simp) (by
      intro U hU hUne
      obtain ⟨w, hw⟩ := hUne
      have hwv : w = v := Finset.mem_singleton.1 (hU hw)
      subst hwv
      refine ⟨w, hw, ?_⟩
      have h0 : nb G U w = ∅ := by
        ext t; simp only [mem_nb, Finset.notMem_empty, iff_false, not_and]
        intro ht hwt; have := Finset.mem_singleton.1 (hU ht); subst this; exact G.irrefl hwt
      rw [h0, Finset.card_empty, zero_add]
      exact lt_of_le_of_lt (Finset.card_image_le.trans
        (Finset.card_le_card (nb_mono (Finset.erase_subset _ _) w))) hlt)
    refine ⟨c, ?_⟩
    have : S.erase v ∪ {v} = S := by
      ext t; by_cases h : t = v <;> simp [h, hv]
    rwa [this] at hc
  push Not at hlow
  -- 2. a disconnected set
  by_cases hconn : Conn G S
  swap
  · unfold Conn at hconn
    push Not at hconn
    obtain ⟨U, hUS, hUne, hUS', hno⟩ := hconn
    obtain ⟨c1, hc1⟩ := ih U (Finset.ssubset_iff_subset_ne.2 ⟨hUS, hUS'⟩)
    obtain ⟨c2, hc2⟩ := ih (S \ U) (Finset.sdiff_ssubset hUS hUne)
    have hg := glue hc1 hc2 (fun v hv hv' => absurd hv (Finset.mem_sdiff.1 hv').2)
      (fun a ha b hb _ _ => hno a ha b (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2)
    rw [Finset.union_sdiff_of_subset hUS] at hg
    exact ⟨_, hg⟩
  -- 3. a cut vertex
  by_cases hcut : ∃ v ∈ S, ¬ Conn G (S.erase v)
  · obtain ⟨v, hv, hc⟩ := hcut
    unfold Conn at hc
    push Not at hc
    obtain ⟨U, hU, hUne, hUne', hno⟩ := hc
    set W := S.erase v \ U with hW
    obtain ⟨t, htW⟩ : W.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hUne' (Finset.Subset.antisymm hU h)
    obtain ⟨u, hu⟩ := hUne
    have hvU : v ∉ U := fun h => by simpa using hU h
    have hAS : insert v U ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.insert_subset hv
        (hU.trans (Finset.erase_subset _ _)), fun h => ?_⟩
      have ht : t ∈ insert v U := h ▸ Finset.mem_of_mem_erase (Finset.mem_sdiff.1 htW).1
      rcases Finset.mem_insert.1 ht with h' | h'
      · exact Finset.ne_of_mem_erase (Finset.mem_sdiff.1 htW).1 h'
      · exact (Finset.mem_sdiff.1 htW).2 h'
    have hBS : insert v W ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.insert_subset hv
        (fun w hw => Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hw).1), fun h => ?_⟩
      have hu' : u ∈ insert v W := h ▸ Finset.mem_of_mem_erase (hU hu)
      rcases Finset.mem_insert.1 hu' with h' | h'
      · exact hvU (h' ▸ hu)
      · exact (Finset.mem_sdiff.1 h').2 hu
    obtain ⟨c1, hc1⟩ := ih _ hAS
    obtain ⟨c2, hc2⟩ := ih _ hBS
    let e := Equiv.swap (c2 v) (c1 v)
    have hc2' := proper_comp hc2 e
    have hg := glue hc1 hc2' (fun w hw hw' => by
        rcases Finset.mem_insert.1 hw with h | h
        · subst h; simp [e, Equiv.swap_apply_left]
        · rcases Finset.mem_insert.1 hw' with h' | h'
          · subst h'; simp [e, Equiv.swap_apply_left]
          · exact absurd h (Finset.mem_sdiff.1 h').2)
      (fun a ha b hb haB hbA => by
        have ha' : a ∈ U := by
          rcases Finset.mem_insert.1 ha with h | h
          · exact absurd (h ▸ Finset.mem_insert_self v W) haB
          · exact h
        have hb' : b ∈ W := by
          rcases Finset.mem_insert.1 hb with h | h
          · exact absurd (h ▸ Finset.mem_insert_self v U) hbA
          · exact h
        exact hno a ha' b (Finset.mem_sdiff.1 hb').1 (Finset.mem_sdiff.1 hb').2)
    have hAB : insert v U ∪ insert v W = S := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, hW, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ((h | h) | (h | h))
        · exact h ▸ hv
        · exact Finset.mem_of_mem_erase (hU h)
        · exact h ▸ hv
        · exact h.1.2
      · intro hw
        by_cases hwv : w = v
        · exact Or.inl (Or.inl hwv)
        · by_cases hwU : w ∈ U
          · exact Or.inl (Or.inr hwU)
          · exact Or.inr (Or.inr ⟨⟨hwv, hw⟩, hwU⟩)
    rw [hAB] at hg
    exact ⟨_, hg⟩
  push Not at hcut
  -- 4. `S` is not a clique
  have hnc : ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ ¬ G.Adj u w := by
    by_contra hcl
    push Not at hcl
    obtain ⟨v, hv⟩ := hSne
    have hsub : nb G S v ⊆ S.erase v := fun w hw =>
      Finset.mem_erase.2 ⟨fun h => G.irrefl (h ▸ (mem_nb.1 hw).2), (mem_nb.1 hw).1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at h1
    have h2 := hlow v hv
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (s := S) (n := d + 1) (by omega)
    exact hcf t ⟨fun a ha b hb hab => hcl a (hts ha) b (hts hb) hab, htc⟩
  -- 5. Lovász's colouring
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hnyz, hT⟩ := exists_xyz hd hlow hconn hcut hnc
  set T := (S.erase y).erase z with hTdef
  let c0 : V → Fin d := fun _ => ⟨0, by omega⟩
  have hP : ProperOn G {y, z} c0 := by
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd huv (G.irrefl)
    · exact absurd huv hnyz
    · exact absurd huv.symm hnyz
    · exact absurd huv (G.irrefl)
  have hdisj : Disjoint ({y, z} : Finset V) T := by
    rw [Finset.disjoint_left]
    intro w hw hwT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [hTdef, Finset.mem_erase] at hwT
    rcases hw with rfl | rfl
    · exact hwT.2.1 rfl
    · exact hwT.1 rfl
  have hxT : x ∈ T := by
    simp only [hTdef, Finset.mem_erase]
    exact ⟨fun h => G.irrefl (h ▸ hxz), fun h => G.irrefl (h ▸ hxy), hx⟩
  have himg : ∀ w, ((nb G {y, z} w).image c0).card ≤ 1 := fun w => by
    refine (Finset.card_le_card (t := {⟨0, by omega⟩}) ?_).trans (by simp)
    intro k hk; simp only [Finset.mem_image] at hk; obtain ⟨_, _, rfl⟩ := hk; simp [c0]
  obtain ⟨c, -, hc⟩ := extend {y, z} c0 hP T hdisj (by
    intro U hU hUne
    by_cases hxU : x ∈ U
    · refine ⟨x, hxU, ?_⟩
      have hsub : nb G U x ⊆ ((nb G S x).erase y).erase z := by
        intro w hw
        have hwT := hU (mem_nb.1 hw).1
        simp only [hTdef, Finset.mem_erase] at hwT
        simp only [Finset.mem_erase, mem_nb]
        exact ⟨hwT.1, hwT.2.1, hwT.2.2, (mem_nb.1 hw).2⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem (s := (nb G S x).erase y) (a := z)
        (Finset.mem_erase.2 ⟨hyz.symm, mem_nb.2 ⟨hz, hxz⟩⟩)
      have h3 := Finset.card_erase_of_mem (s := nb G S x) (a := y) (mem_nb.2 ⟨hy, hxy⟩)
      have h4 := hnbd S x
      have h5 := himg x
      have h6 : 2 ≤ (nb G S x).card := by
        have := hlow x hx; omega
      omega
    · obtain ⟨w, hw, t, htT, htU, hwt⟩ := hT U hU hUne (fun h => hxU (h ▸ hxT))
      refine ⟨w, hw, ?_⟩
      have hwT := hU hw
      have hsub : nb G U w ∪ nb G {y, z} w ∪ {t} ⊆ nb G S w := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_singleton] at hv
        rcases hv with (hv | hv) | rfl
        · exact mem_nb.2 ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
            (hU (mem_nb.1 hv).1), (mem_nb.1 hv).2⟩
        · refine mem_nb.2 ⟨?_, (mem_nb.1 hv).2⟩
          have := (mem_nb.1 hv).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact hy
          · exact hz
        · exact mem_nb.2 ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _) htT, hwt⟩
      have hd1 : Disjoint (nb G U w) (nb G {y, z} w) := Finset.disjoint_of_subset_left
        (Finset.filter_subset _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
          (hdisj.symm.mono_left hU))
      have hd2 : Disjoint (nb G U w ∪ nb G {y, z} w) {t} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_union, mem_nb, not_or, not_and]
        exact ⟨fun h => absurd h htU, fun h => absurd htT (Finset.disjoint_left.1 hdisj h)⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton] at h1
      have h2 := hnbd S w
      have h3 : ((nb G {y, z} w).image c0).card ≤ (nb G {y, z} w).card := Finset.card_image_le
      omega)
  refine ⟨c, ?_⟩
  have hPT : ({y, z} : Finset V) ∪ T = S := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hTdef, Finset.mem_erase]
    constructor
    · rintro ((rfl | rfl) | h)
      · exact hy
      · exact hz
      · exact h.2.2
    · intro hw
      by_cases h1 : w = y
      · exact Or.inl (Or.inl h1)
      · by_cases h2' : w = z
        · exact Or.inl (Or.inr h2')
        · exact Or.inr ⟨h2', h1, hw⟩
  rwa [hPT] at hc

end FracDenom.Brooks

namespace FracDenom

open Brooks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A proper `d`-colouring is a fractional colouring of weight at most `d`. -/
lemma fracChromaticNumber_le_of_coloring (G : SimpleGraph V) {d : ℕ} (c : V → Fin d)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) : fracChromaticNumber G ≤ d := by
  classical
  let cls : Finset (Finset V) := univ.image fun k : Fin d => univ.filter fun v => c v = k
  let f : FracColoring G :=
    { w := fun I => if I ∈ cls then 1 else 0
      nonneg := fun I => by split_ifs <;> norm_num
      indep := fun I hI => by
        rw [ite_eq_right]
        rintro hIc
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hIc
        apply hI
        intro u hu v hv _ huv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        exact hc u v huv (hu.trans hv.symm)
      cover := fun v => by
        have hmem : (univ.filter fun u => c u = c v) ∈
            univ.filter (fun I : Finset V => v ∈ I) := by simp
        refine le_trans ?_ (Finset.single_le_sum (f := fun I => if I ∈ cls then (1 : ℝ) else 0)
          (fun I _ => by split_ifs <;> norm_num) hmem)
        rw [ite_eq_left (Finset.mem_image.2 ⟨c v, Finset.mem_univ _, rfl⟩)] }
  refine (fracChromaticNumber_le f).trans ?_
  have : f.weight = cls.card := by
    simp only [FracColoring.weight, f]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_one]
  rw [this]
  exact_mod_cast Finset.card_image_le.trans (by simp)

/-- **The gap left by Brooks' theorem.**  If `d ≥ 3` and every vertex has at most `d`
neighbours, then `χ_f ≤ d` or `χ_f ≥ d + 1`. -/
theorem chi_gap (G : SimpleGraph V) {d : ℕ} (hd : 3 ≤ d) (hΔ : DegLE G d) :
    fracChromaticNumber G ≤ d ∨ (d + 1 : ℝ) ≤ fracChromaticNumber G := by
  classical
  by_cases hcf : G.CliqueFree (d + 1)
  · left
    have hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ d := fun v => by
      have := hΔ v
      rwa [show G.neighborSet v = ↑(univ.filter (G.Adj v)) by ext; simp,
        Set.ncard_coe_finset] at this
    obtain ⟨c, hc⟩ := brooks hd hdeg hcf univ
    exact fracChromaticNumber_le_of_coloring G c
      (fun u v huv => hc u (Finset.mem_univ _) v (Finset.mem_univ _) huv)
  · right
    unfold SimpleGraph.CliqueFree at hcf
    push Not at hcf
    obtain ⟨t, ht⟩ := hcf
    have := card_le_fracChromaticNumber_of_isClique ht.isClique
    rw [ht.card_eq] at this
    exact_mod_cast this

/-- **A rise from `6` into `(6, 7)` needs maximum degree at least `7`.** -/
theorem rise_needs_degree (H : SimpleGraph V) (hΔ : DegLE H 6)
    (h6 : 6 < fracChromaticNumber H) : 7 ≤ fracChromaticNumber H := by
  rcases chi_gap H (by norm_num) hΔ with h | h
  · push_cast at h; linarith
  · push_cast at h; linarith

end FracDenom
