/-
Forget the stage number. In a private occurrence, one more bit
recovers whether its addition is in the present or previous stage.
-/
import FracDenom.MeterLevel

set_option synthInstance.maxSize 10000
set_option maxHeartbeats 800000
namespace FracDenom.Meter
open SectorProg

variable {h u v : ℕ}

abbrev WCode := Reg ⊕ Unit ⊕ (Fin 10 × Fin 3 × Bool)
abbrev CCode := Fin 10 ⊕ Unit ⊕ Fin 1 ⊕ Fin 4
abbrev TCode := Unit ⊕ (WCode × Bool) ⊕ CCode
abbrev Alphabet := TCode × Fin 3

def wcode : Wire h u v → WCode
  | .inl a => .inl a.2
  | .inr (.inl _) => .inr (.inl ())
  | .inr (.inr (k,i)) => .inr (.inr ((slot k).2,i,decide (site k = (arg k i).1.castSucc)))

def ccode : Test h u v → CCode
  | .inl k => .inl (slot k).2
  | .inr t => .inr t

def tcode : Direct.T (Wire h u v) (Test h u v) → TCode
  | .inl _ => .inl ()
  | .inr (.inl (.inl w,b)) => .inr (.inl (wcode w,b))
  | .inr (.inl (.inr e,_)) => e.elim
  | .inr (.inr t) => .inr (.inr (ccode t))

def letter (x : Node h u v) : Alphabet := (tcode x.1,x.2)

lemma distinguish {k l : Gate h u v} (i : Fin 3)
    (hx : (arg k i).1.castSucc = (arg l i).1.castSucc) (hs : (slot k).2 = (slot l).2)
    (he : (site k = (arg k i).1.castSucc) ↔ (site l = (arg l i).1.castSucc)) : k = l := by
  have hk := between k i
  have hl := between l i
  have ht : site k = site l := by
    unfold Within at hk hl
    by_cases h1 : site k = (arg k i).1.castSucc
    · rw [h1,he.mp h1,hx]
    · have h2 := mt he.mpr h1
      have hx1 := mt Fin.ext h1
      have hx2 := mt Fin.ext h2
      have hx3 := congrArg Fin.val hx
      apply Fin.ext
      omega
  exact slot_inj (Prod.ext (Fin.castSucc_injective (h+1) ht) hs)

lemma w_inj (x y : Wire h u v) (hx : wire x = wire y) (he : wcode x = wcode y) :
    x = y := by
  rcases x with a|⟨⟩|⟨k,i⟩ <;> rcases y with b|⟨⟩|⟨l,j⟩ <;>
    simp [wcode] at he ⊢
  · exact Prod.ext (Fin.castSucc_injective (h+1) hx) he
  · obtain ⟨hs,rfl,hb⟩ := he
    exact ⟨distinguish i hx hs hb,rfl⟩

lemma c_inj (x y : Test h u v) (hx : check x = check y) (he : ccode x = ccode y) :
    x = y := by
  rcases x with a|a <;> rcases y with b|b <;> simp [ccode] at he ⊢
  · exact slot_inj (Prod.ext (Fin.castSucc_injective (h+1) hx) he)
  · exact Sum.inr.inj he

lemma t_inj (x y : Direct.T (Wire h u v) (Test h u v)) (hx : table x = table y)
    (he : tcode x = tcode y) : x = y := by
  rcases x with ⟨⟩ | ⟨w,p⟩ | t <;> rcases y with ⟨⟩ | ⟨z,q⟩ | r <;>
    try first | rcases w with w|⟨⟩
  all_goals try rcases z with z|⟨⟩
  all_goals try contradiction
  all_goals simp [tcode] at he ⊢
  · exact ⟨w_inj w z hx he.1,he.2⟩
  · exact c_inj t r hx he

theorem inject (x y : Node h u v) (hx : stage x = stage y) (he : letter x = letter y) :
    x = y :=
  Prod.ext (t_inj _ _ hx (congrArg Prod.fst he)) (congrArg (fun z : Alphabet => z.2) he)

end FracDenom.Meter
