import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.DmGuardsIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

/-! ## `dm_cert_guard` -/

def sigDC [XHost] (T : Tables2) : QSig T ConLecheX86.Prove.F9.PinsC.DCArgs where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.sp ∧ t.regs.rsi.toBitVec = a.Q ∧ a.hy.length = 2 ∧ a.nh ≤ 2 ∧
    ConLecheX86.Prove.F9.PinsC.ExprNode x.st a.sp ∧ (∀ h ∈ ConLecheX86.Prove.F9.PinsC.dcHyps a, ConLecheX86.Prove.F9.PinsC.ExprNode x.st h) ∧ ConLecheX86.Prove.F9.PinsC.ExprNode x.st a.eq.toNat
  xcells a := ConLecheX86.Prove.F9.PinsC.DCCells a
  xacc a := RdOK a.Q 16
  need := 64

/-- `consts_resolve` on each handle in order: the first `none` (a give-up) is `none`, the first `false` is
`false`, else `true` (M4a's `allResolveH` with the model's give-ups). -/
def crAllM {T : Tables2} (x : QX T) : List Handle → Option Bool
  | [] => some true
  | h :: hs =>
    match crM x h with
    | none => none
    | some false => some false
    | some true => crAllM x hs

/-- **`dm_cert_guard`'s model** (the code's order; M4a's `divModCertGuardH` with the model's give-ups). -/
def dmCertGuardM {T : Tables2} (x : QX T) (a : ConLecheX86.Prove.F9.PinsC.DCArgs) : Option Bool :=
  match termGuardM x a.sp with
  | none => none
  | some false => some false
  | some true =>
    match crAllM x (ConLecheX86.Prove.F9.PinsC.dcHyps a) with
    | none => none
    | some false => some false
    | some true => crM x a.eq.toNat

variable [XHost] in
/-- **`dm_cert_guard`** (callees: `pin_term_guard` meets `termGuardC T`, `consts_resolve` meets `crC T`). -/
def dmCertGuardC (T : Tables2) : Contract (QArgs T ConLecheX86.Prove.F9.PinsC.DCArgs) := qC (sigDC T) dmCertGuardM

/-! ## `dm_tp_guard` -/

/-- `dm_tp_guard(rdi = A)`: the count word is a 64-bit number; when it is at most `OP_TP_MAX = 4` the block's pin
words are `ps` (at most 4 of them in any case); each pin's name is a name node and its type an expression node.
Extra cells: the count word and the pin words (read-only). Stack: 32 bytes of its own, 32 of its callees'. -/
def sigDT [XHost] (T : Tables2) : QSig T ConLecheX86.Prove.F9.PinsC.DTArgs where
  regs x a t := t.regs.rdi.toBitVec = a.A ∧ a.m < 2 ^ 64 ∧ (a.m ≤ 4 → a.ps.length = a.m) ∧ a.ps.length ≤ 4 ∧
    ∀ w ∈ a.ps, ConLecheX86.Prove.F9.PinsC.NameNode x.st (ConLecheX86.Prove.F9.PinsC.pinN w) ∧ ConLecheX86.Prove.F9.PinsC.ExprNode x.st (ConLecheX86.Prove.F9.PinsC.pinT w)
  xcells a := ConLecheX86.Prove.F9.PinsC.DTCells a
  xacc a := RdOK (a.A + 16#64) 8 ∧ RdOK (a.A + 96#64) (8 * a.ps.length)
  need := 64

/-- The per-pin tests in order (M4a's `typePinsGuardH`, with the model's give-ups). -/
def tpGoM {T : Tables2} (x : QX T) : List (Handle × Handle) → Option Bool
  | [] => some true
  | (hn, ht) :: rest =>
    match x.V.findV x.st hn with
    | none => some false
    | some ciF2 =>
      if x.st.hasFV ciF2.cv.type = true then some false
      else if x.st.lbr ht = satLbr then none
      else if x.st.lbr ht = 0 then
        if x.st.hasFV ht = true then some false
        else
          match crM x ht with
          | none => none
          | some false => some false
          | some true => tpGoM x rest
      else some false

/-- **`dm_tp_guard`'s model**: a give-up of ours above `OP_TP_MAX = 4` pins, else the per-pin tests. -/
def dmTpGuardM {T : Tables2} (x : QX T) (a : ConLecheX86.Prove.F9.PinsC.DTArgs) : Option Bool :=
  if 4 < a.m then none else tpGoM x (ConLecheX86.Prove.F9.PinsC.dtPins a)

variable [XHost] in
/-- **`dm_tp_guard`** (callees: `env_find` meets `envFindC`, `consts_resolve` meets `crC T`). -/
def dmTpGuardC (T : Tables2) : Contract (QArgs T ConLecheX86.Prove.F9.PinsC.DTArgs) := qC (sigDT T) dmTpGuardM

end ConLecheX86.F2.Prove.F9.PinsC
