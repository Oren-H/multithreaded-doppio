import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F5.InstList
import ConLecheX86.F2.Prove.F5.InstListModel
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Walk.Inst1N
import ConLecheX86.Compose.Bridge.Room

open Kraken.X64

namespace ConLecheX86.F2.Prove.F5.InstList

open X86WP ConLecheX86.Model ConLeche

variable [XHost]

theorem inst_list_meets_text [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.inst_list k)
    (hr : XInfixAt ConLecheX86.Text.Version30.fn.inst_rev_m k') {V : ConLecheX86.Prove.Store.Tables2} {dm : Nat}
    (cal : ConLecheX86.F2.Prove.Walk.CalleesM V dm)
    (hgo : ∀ dd', (ConLecheX86.F2.Prove.Walk.goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
      (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p"))
    (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT V g) dm dd).Meets dd
      (Kraken.Labels.label! "inst_list") :=
  inst_list_meets_any hk (ConLecheX86.F2.Prove.Walk.Range.rangeM_meets_text hr cal hgo g dd)

end ConLecheX86.F2.Prove.F5.InstList
