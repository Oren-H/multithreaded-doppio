import ConLecheX86.F2.Prove.PinsC16.Blob.Cuts
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Blob

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK StoreOK TabDec WGeo
open_if_ns ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16
open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)
open ConLecheX86.F2.Compose.Bridge (FreshFrom)

set_option maxRecDepth 8192 in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text2 : code = ConLecheX86.Text.Version29.fn.pn_blob := by rfl

end ConLecheX86.F2.Prove.PinsC16.Blob
