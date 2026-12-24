import ConLecheX86.F2.Prove.Walk.WkClear
import ConLecheX86.F2.Prove.Walk.RangeText
import ConLecheX86.F2.Compose.Supply.LrSupply
import ConLecheX86.F2.Prove.Walk.GoMeets
import ConLecheX86.F2.Prove.Walk.WnGText
import ConLecheX86.F2.Prove.Walk.WnClear

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Supply.LrSupply

variable [XHost]

theorem walks_of_place [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) : Walks where
  go cal dd := ConLecheX86.F2.Prove.Walk.GoN.goRC_meets_text cal h dd
  goB cal dd := ConLecheX86.F2.Prove.Walk.GoN.goBC_meets_text cal h dd
  goWas cal dd := ConLecheX86.F2.Prove.Walk.GoN.goRCWas_meets_text cal h dd
  goBWas cal dd := ConLecheX86.F2.Prove.Walk.GoN.goBCWas_meets_text cal h dd
  clear hz hw :=
    let ⟨_, _, _, _, _, hkz⟩ := ConLecheX86.F2.Prove.Walk.wn_infix h
    let ⟨_, hw⟩ := hw
    let ⟨_, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WkCode.placed hw
    ConLecheX86.F2.Prove.Walk.Wn.turn_meets q.clear (ConLecheX86.F2.Prove.Walk.Wn.clear_meets hkz hz)
  range cal g dd := ConLecheX86.F2.Prove.Walk.Range.rangeSh_meets_text h cal g dd

end ConLecheX86.F2.Compose.Supply.LrSupply
