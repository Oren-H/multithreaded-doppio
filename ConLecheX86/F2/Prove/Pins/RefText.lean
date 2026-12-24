import ConLecheX86.F2.Prove.Pins.Ref
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.F1 ConLecheX86.Prove.Pins ConLecheX86.Model.Pins
open_if_ns ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.Pins
open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Pins.Ref

open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)
open ConLecheX86.F2.Prove.F10.Mk0 (mk0C)
open ConLecheX86.Prove.Pins.Ref (getRef)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pn_ref := by rfl

variable [XHost]

/-- **`pn_ref`, the pinned text.** The code the reader reads from the pinned text of `pn_ref`, placed anywhere in any host program, meets `pnRefC` with the reservation
`16 + max dN (max dA dZ)` (the saved `rbx`, a call's return slot, the largest callee's reservation), given the
contracts of `ps_nat` (`psNatC`), `st_mk_nanon` and `st_mk_lzero` (`mk0C`): every call either returns (System V
registers kept, the store unchanged, its images grown) with M6's reference `rdRef` read in the same bytes and
M6's lookup at the slot's sort giving the handle in `rax`, or ends at a give-up (`GiveUpAt`). -/
theorem pn_ref_meets {k dN dA dZ : Nat}
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hanon : (mk0C (.n .anonymous)).Meets dA (Kraken.Labels.label! "st_mk_nanon"))
    (hlz : (mk0C (.l .zero)).Meets dZ (Kraken.Labels.label! "st_mk_lzero"))
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pn_ref k) :
    pnRefC.Meets (16 + max dN (max dA dZ)) (Kraken.Labels.label! "pn_ref") :=
  pn_ref_meets_code (code_eq_text ▸ hk) hnat hanon hlz

end ConLecheX86.F2.Prove.Pins.Ref
