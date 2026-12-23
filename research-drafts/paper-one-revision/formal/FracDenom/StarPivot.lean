/-
Slide the opposite row so that the old and new rows both
meet it only at the distinguished letter.
-/
import FracDenom.StarTravel

open Finset
namespace FracDenom.Stars
open Windows

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

theorem Little.out (e : Little X U) (m : Room n k) (u : Valid k X) (v : Valid k Y) :
    ∃ b, Away b X ∧ Away b Y ∧ Away b U := by
  have hh (i) : ∃ a : Fin (n i), ∀ z ∈ U i, z ∉ X i → z = a := by
    rcases e i with he|⟨x,y,w⟩
    · refine ⟨⟨0,by have := m i; omega⟩,fun z hz hn => (hn (he ▸ hz)).elim⟩
    exact ⟨y,fun z hz hn => ((w.entry _).mp hz).resolve_right (fun h => hn h.2)⟩
  choose a ha using hh
  obtain ⟨b,hb,hy,he⟩ := spare m u v a
  exact ⟨b,hb,hy,fun i h => he i (ha i _ h (hb i))⟩

theorem Little.drop (e : Little X U) (a : Letter n) (ha : In a Y) (hx : Away a X) :
    ∃ b, In b Y ∧ Away b X ∧
      ∀ i z, z ∈ U i → z ∈ Y i → z ∉ X i → z = b i := by
  have hh (i) : ∃ b, b ∈ Y i ∧ b ∉ X i ∧
      ∀ z, z ∈ U i → z ∈ Y i → z ∉ X i → z = b := by
    rcases e i with he|⟨x,y,w⟩
    · exact ⟨a i,ha i,hx i,fun z hz _ hn => (hn (he ▸ hz)).elim⟩
    by_cases h : y ∈ Y i
    · exact ⟨y,h,w.fresh,fun z hz _ hn =>
        ((w.entry _).mp hz).resolve_right (fun he => hn he.2)⟩
    refine ⟨a i,ha i,hx i,fun z hz hy hn => ?_⟩
    have he := ((w.entry _).mp hz).resolve_right (fun he => hn he.2)
    exact (h (he ▸ hy)).elim
  choose b hb hf he using hh
  exact ⟨b,hb,hf,he⟩

theorem pivot (m : Room n k) (u : Valid k X) (v : Valid k Y)
    (h : Single q X Y) (e : Little X U) (hq : Has q U) :
    ∃ Z, Valid k Z ∧ Single q X Z ∧ Single q U Z ∧ Windows.Near Y Z := by
  obtain ⟨a,ha,hx⟩ := h.flip.outside m v
  obtain ⟨b,hb,hf,he⟩ := e.drop a ha hx
  obtain ⟨y,hy,hy',hy''⟩ := e.out m u v
  obtain ⟨Z,w⟩ := move hb hy'
  have hh := (h.flip.step w hf hy).flip
  refine ⟨Z,valid w v,hh,⟨hq,hh.2.1,?_⟩,w.near⟩
  intro r hr hz
  obtain ⟨hr',hn⟩ := removing w hy'' hz hr
  exact h.2.2 r (by_contra (fun hu => hn (he _ _ hr hr' hu))) hr'

end FracDenom.Stars
