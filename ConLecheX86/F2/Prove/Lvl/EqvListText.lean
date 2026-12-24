import ConLecheX86.F2.Prove.Lvl.EqvList
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL hi32 cSlack LArg ocode)
open ConLecheX86.Prove.Lvl.EquivN (SlotRel LeqvRel TCells)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.EquivN ConLecheX86.F2.Prove.Lvl.EquivRun
open ConLecheX86.F2.Prove.Lvl.Equiv (any_of close4 split48 split8 zext_eq)
set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.Lvl.EqvList

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.lvl_equiv_list := by rfl

variable [XHost]

theorem lvl_equiv_list_meets {k : Nat} {V : Tables2}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.lvl_equiv_list k)
    (heqv : (equivNC V).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (equivListNC V).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") :=
  meets_code (code_eq_text ▸ hk) heqv

end ConLecheX86.F2.Prove.Lvl.EqvList
