import ConLecheX86.F2.Prove.Lvl.ZwwCode
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.Zww

/-- The blocks are the text's. -/
theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.lvl_zero_where_zero := by rfl

theorem code_at {k : Nat} [XHost] (hk : XInfixAt ConLecheX86.Text.Version30.fn.lvl_zero_where_zero k) :
    XInfixAt (zwwCode ++ (allCode ++ (goCode ++ hasCode))) k := by
  have h : XInfixAt code k := code_eq_text ▸ hk
  exact h

end ConLecheX86.F2.Prove.Lvl.Zww
