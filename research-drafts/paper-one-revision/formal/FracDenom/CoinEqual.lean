/-
Three equal distances with arbitrary named boundary lists.
Only the helper introduced inside the triangle is constrained
to have the special intersection pattern used for duplication.
-/
import FracDenom.TwinCopy
import FracDenom.WidePath

namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange

def regular : Rule :=
  ⟨@fun _ _ k b _ A B C => gap A B = gap A C ∧ gap A B = gap B C ∧
    (b = true → 2*gap A B ≤ k)⟩

theorem regular_rule : Sketch regular 103 := by
  refine Scheme.edit ?_ (Twin.duplicate_rule.turn.node Twin.equal_rule Twin.equal_rule)
  intro Ω _ _ k m hn hk A B C
  constructor
  · rintro ⟨H,d,e,f⟩
    obtain ⟨a,b⟩ := Twin.duplicate_le hn hk d
    have u := Twin.equal_le hn hk e
    have v := Twin.equal_le hn hk f

    exact ⟨a.symm.trans u.symm,a.symm.trans (b.trans v.symm),by simp⟩
  rintro ⟨a,b,o⟩
  obtain ⟨H,d,p,q⟩ := Twin.duplicate_fill hn hk A B (o rfl)
  have l := o rfl
  exact ⟨H,d,Twin.equal_fill hn hk (a.symm.trans p.symm) (by omega),
    Twin.equal_fill hn hk (b.symm.trans q.symm) (by omega)⟩

end FracDenom.Coins
