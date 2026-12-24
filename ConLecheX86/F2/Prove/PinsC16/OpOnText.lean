import ConLecheX86.F2.Prove.PinsC16.Op
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F1 (GiveUpAt GiveUp bytesU line LineInv rd_at)

namespace ConLecheX86.F2.Prove.PinsC16.Op

open_if_ns ConLecheX86.Prove.PinsC16.Op
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive DumpArgs DumpG DumpKeep DumpOK EntArgs Env EnvCells PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs
open_if_ns ConLecheX86.F2.Prove.Pins

set_option maxRecDepth 8192 in
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.pn_op := by rfl

variable [XHost]

/-- **`pn_op`, the pinned text.** -/
theorem pn_op_meets {k dL dS dB dI : Nat}
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hblob : pnBlobC.Meets dB (Kraken.Labels.label! "pn_blob"))
    (hid : pnIdnameC.Meets dI (Kraken.Labels.label! "pn_idname"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_op k) :
    pnOpC.Meets (48 + max dL (max dS (max dB dI))) (Kraken.Labels.label! "pn_op") :=
  pn_op_meets_code (code_eq_text2 ▸ hk) hlit hstr hblob hid

end ConLecheX86.F2.Prove.PinsC16.Op
