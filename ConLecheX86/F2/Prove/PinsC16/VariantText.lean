import ConLecheX86.F2.Prove.PinsC16.Variant
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Variant

open_if_ns ConLecheX86.Prove.PinsC16.Variant
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive DumpArgs DumpG DumpKeep DumpOK EntArgs Env EnvCells PinTabs PinTabsAcc StoreEnvOK TabDec VarArgs
open_if_ns ConLecheX86.F2.Prove.Pins
open_if_ns ConLecheX86.F2.Prove.PinsC16

set_option maxRecDepth 8192 in
theorem code_eq_text2 : ConLecheX86.F2.Prove.PinsC16.Variant.code = ConLecheX86.Text.Version26.fn.pn_variant := by rfl

variable [XHost]

/-- **`pn_variant`, the pinned text, meets `pnVariantEC`.** The code the reader reads from the pinned text of
`pn_variant`, placed anywhere in any host program whose code at `pn_dump` meets `pnDumpC` with a stack of `dD`
bytes, meets `pnVariantEC` (M6's `pnVariant`, and every node the call made has its cache words zero in the new
image) with `48 + dD` bytes below its return cell. -/
theorem pn_variant_meetsE {k : Nat} {dD : Nat} (hdump : pnDumpC.Meets dD (Kraken.Labels.label! "pn_dump"))
    (hdD : dD + 48 < 2 ^ 64) (hk : XInfixAt ConLecheX86.Text.Version26.fn.pn_variant k) :
    pnVariantEC.Meets (48 + dD) (Kraken.Labels.label! "pn_variant") :=
  pn_variant_meets_codeE (code_eq_text2 ▸ hk) hdD hdump

end ConLecheX86.F2.Prove.PinsC16.Variant
