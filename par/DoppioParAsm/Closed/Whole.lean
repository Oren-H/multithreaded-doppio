import DoppioParAsm.Closed.Front
import ConLecheX86.F2.Compose.Supply.GClosedKC

/-!
# `rg_cl_fold`, with nothing of the release left to assume

The last part of `Rest`, the contracts of the checker proper (`GClosedKC.g_closedKC`), is put in, and with it `cl_fold_claim_with` is
stated without `Rest`.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open Doppio.Par.EntryR (GivenAt Ended)

namespace Doppio.Par.Release

/-- **The three theorems of the release**, as `Rest` asks for them. -/
noncomputable def rest (h64 : System.Platform.numBits = 64) : Rest :=
  rest_of h64 (fun a => ConLecheX86.F2.Compose.Supply.GClosedKC.g_closedKC h64 a)

/-- **An exit 0 of `rg_cl_fold` is the worker's claim, with nothing of the release left to assume.** `cl_fold_claim_with` with the
three theorems put in. The hypotheses: 64-bit words (`h64`), the places of the texts (`hc`, `hr`, `h0` to `h4`), the call with the memory that
`cl_parse` leaves (`hcall`), and its arguments and accesses (`hg`). -/
theorem cl_fold_claim_closed (h64 : System.Platform.numBits = 64) {extra : Program} [H : XHost] [HostWith C extra R] {k0 k1 : Nat} (hc : Code C k0) (hr : Code R k1)
    (h0 : EntryR.code <:+: extra) (h1 : kindCode <:+: extra) (h2 : GateR.code <:+: extra) (h3 : StepR.code <:+: extra) (h4 : FoldR.codeR <:+: extra)
    {x : CallArgs} {lo hi : BitVec 64} {F : SepProp} {ra : Int64} {t : MachineData}
    (hcall : Kraken.X64.SysV.Call 0 (Satisfies (callPreFold C R k0 k1 (Between (rest h64) k0 k1) x ∗ F)) ra t) (hg : GivenAt C R k0 k1 x lo hi t) :
    Runs (Kraken.Labels.label! "rg_cl_fold") t (Ended (RangeClaim preB x.b x.pb lo.toNat hi.toNat) F ra t) :=
  cl_fold_claim_with (rest h64) hc hr h0 h1 h2 h3 h4 hcall hg

end Doppio.Par.Release

#print axioms Doppio.Par.Release.cl_fold_claim_closed
