import ConLecheX86.F2.Prove.PinsC16.Idname
import ConLecheX86.Prove.Pins.StrC16Text
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.F1 ConLecheX86.Prove.PinsC16 ConLecheX86.Model.Pins
open_if_ns ConLecheX86.F2.Prove.PinsC16
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Idname

open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.Pins hiding DeclLive DumpArgs DumpG DumpKeep DumpOK EntArgs Env EnvCells PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs
open_if_ns ConLecheX86.F2.Prove.Pins
open ConLecheX86.F2.Prove.F10.Mk0 (mk0C)

set_option maxRecDepth 8192 in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.pn_idname := by rfl

variable [XHost]

/-- **`pn_idname`, the pinned text.** The code the reader reads from the pinned text of `pn_idname`, placed
anywhere in any host program, meets `pnIdnameC` with the reservation `48 + max (max dS dI) (max dA dN)`, given the
contracts of `pn_str` (`pnStrC`), `st_intern_str` (`internStrC`), `st_mk_nanon` (`mk0C`) and `st_mk_nstr`
(`mkNStrC`): every call either returns (System V registers kept) with M6's string `rdStr` read in the same bytes,
`nameOfStr` of it a name and M1's `encodeN` of the name (M6's `nameH`) giving the handle in `rax`, or ends at a
give-up (`GiveUpAt`). -/
theorem pn_idname_meets {k dS dI dA dN : Nat}
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str"))
    (hanon : (mk0C (.n .anonymous)).Meets dA (Kraken.Labels.label! "st_mk_nanon"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets dN (Kraken.Labels.label! "st_mk_nstr"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_idname k) :
    pnIdnameC.Meets (48 + max (max dS dI) (max dA dN)) (Kraken.Labels.label! "pn_idname") :=
  pn_idname_meets_code (code_eq_text2 ▸ hk) hstr hint hanon hnstr

end ConLecheX86.F2.Prove.PinsC16.Idname
