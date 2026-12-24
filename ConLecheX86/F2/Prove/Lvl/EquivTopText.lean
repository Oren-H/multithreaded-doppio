import ConLecheX86.F2.Prove.Lvl.EquivTop
import ConLecheX86.F2.Prove.Lvl.EquivText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC hiding LsRel lput LGrow LKeep LArgs LCells LPost lvC
open ConLecheX86.Prove.Lvl.EquivN
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.EquivN ConLecheX86.F2.Prove.Lvl.EquivRun
set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.Lvl.Equiv

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl
variable [XHost]

theorem lvl_equiv_meets {V : Tables2} {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version30.fn.lvl_equiv k)
    (hget : leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get"))
    (hput : leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put"))
    (hsimp : (SimpRoom.simpRC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hform : FormC.LvlFormC)
    (hsplit : (ConLecheX86.F2.Prove.Lvl.LvlC.splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split")) :
    (equivNC V).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
  eqv_meets_code (eqv_code_eq_text ▸ hk) V hget hput hsimp hform hsplit

end ConLecheX86.F2.Prove.Lvl.Equiv
