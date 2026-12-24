import ConLecheX86.F2.Prove.F11.Iota.BlockReads
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 (IArgs ISig ibC ibWC IGeom IbRoom IbRoomOK IbRoomAcc IAt TierI)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.F2.Prove.F11.Iota.BlockReads

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.BlockReads
variable (T : TierI) [XHost]

omit [XHost] in
/-- The code of `ib_block_reads` embedded here IS the reader's reading of the pinned text. -/
theorem code_eq_text : BlockReads.code = ConLecheX86.Text.F2.fn.ib_block_reads := by rfl

theorem ib_block_reads_meets (L : EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_block_reads k) (nd nd1 nd2 : Nat)
    (h1 : 80 + nd1 ≤ nd) (h2 : 80 + nd2 ≤ nd) (hov : OvlRead T (crecV T L))
    (hio : (iotaRecOfC T L nd1).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of"))
    (hrr : (ruleReadsC T L nd2).Meets 0 (Kraken.Labels.label! "ib_rule_reads")) :
    (blockReadsC T (crecV T L) nd).Meets 0 (Kraken.Labels.label! "ib_block_reads") :=
  block_reads_meets_code T (code_eq_text ▸ hk) L nd nd1 nd2 h1 h2 hov hio hrr

end ConLecheX86.F2.Prove.F11.Iota.BlockReads
