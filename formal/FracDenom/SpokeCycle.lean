/-
An intact edge and its two spokes give an odd closed walk.
At equal half-lengths this fixes both girths exactly.
-/
import FracDenom.SpokeOpen
import FracDenom.SpokeGirth
import FracDenom.LadderOdd

open SimpleGraph
namespace FracDenom.Spokes

variable {V W : Type} {G H : SimpleGraph V} {l : H.edgeSet}
    {h r m b : ℕ} {i j : V}

theorem intact_walk (hb : 0 < b) (f : Route H) (hf : f ≠ .inr l) :
    ∃ w : (opened m b l).Walk (.inl ((roads H m b).src f)) (.inl ((roads H m b).dst f)),
      w.length = (roads H m b).len f := by
  have hh := Ladder.along ((roads H m b).pt f) (intact hb hf)
  rwa [Roads.start,Roads.finish] at hh

theorem Excludes.loop (he : Excludes G l) (e : G.Adj i j) (hh : 0 < h) :
    Two.Loop (opened h h l) (3*h) := by
  let a : H.edgeSet := ⟨s(i,j),((he i j).mp e).1⟩
  have ha : (Sum.inr a : Route H) ≠ .inr l :=
    fun hn => ((he i j).mp e).2 (congrArg Subtype.val (Sum.inr.inj hn))
  obtain ⟨w,hw⟩ := intact_walk (m := h) hh (.inr a) ha
  obtain ⟨u,hu⟩ := intact_walk (m := h) (l := l) hh (.inl (Stretch.left a)) (by simp)
  obtain ⟨v,hv⟩ := intact_walk (m := h) (l := l) hh (.inl (Stretch.right a)) (by simp)
  rw [spoke hh] at hu hv
  rw [rim] at hw
  change (opened h h l).Walk (old (Stretch.left a)) hub at u
  change (opened h h l).Walk (old (Stretch.right a)) hub at v
  change (opened h h l).Walk (old (Stretch.left a)) (old (Stretch.right a)) at w
  change u.length = 2*h at hu
  change v.length = 2*h at hv
  change w.length = 2*h+1 at hw
  exact ⟨hub,u.reverse.append (w.append v),by
    rw [Walk.length_append,Walk.length_append,Walk.length_reverse,hu,hv,hw];omega⟩

theorem walk_map {K : SimpleGraph W} (p : G →g K) (hw : Two.Loop G r) : Two.Loop K r := by
  obtain ⟨x,w,he⟩ := hw
  exact ⟨_,w.map p,by rwa [Walk.length_map]⟩

theorem exact_cycle [Fintype V] [Nonempty V] (hw : Two.Loop G r)
    (hg : ((2*r+1:ℕ):ℕ∞) ≤ G.egirth) :
    G.egirth = ↑(2*r+1:ℕ) ∧ Two.First G r := by
  obtain ⟨u,hu⟩ := (Two.alternatives G).resolve_left fun h => h _ hw
  obtain ⟨z,w,hc,h⟩ := Ladder.first_cycle hu
  have h₁ := hc.egirth_le_length
  rw [h] at h₁
  have h₂ : 2*r+1 ≤ 2*u+1 := by exact_mod_cast hg.trans h₁
  have h₃ := hu.2 r hw
  have he : r = u := by omega
  subst u
  exact ⟨le_antisymm h₁ hg,hu⟩

end FracDenom.Spokes
