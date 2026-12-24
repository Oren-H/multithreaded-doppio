import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.F9.Words32RO

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F9.PinsC

/-- `h` is an expression node of the store. -/
def ExprNode (st : Store) (h : Handle) : Prop := ∃ v, st.node? h = some (.e v)

/-- `h` is a name node of the store. -/
def NameNode (st : Store) (h : Handle) : Prop := ∃ v, st.node? h = some (.n v)

/-! ## `dm_cert_guard` -/

structure DCArgs where
  sp : Handle
  Q : BitVec 64
  nh : Nat
  hy : List (BitVec 32)
  eq : BitVec 32

def DCCells (a : DCArgs) : SepProp :=
  (a.Q ↦₃₂ᵣ BitVec.ofNat 32 a.nh) ∗ ((a.Q + 4#64) ↦₃₂ᵣ* a.hy) ∗ ((a.Q + 12#64) ↦₃₂ᵣ a.eq)

/-- The hypotheses the code reads: the first `nh` slots, as handles. -/
def dcHyps (a : DCArgs) : List Handle := (a.hy.take a.nh).map BitVec.toNat

def sigDC [XHost] (T : Tables) : QSig T DCArgs where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.sp ∧ t.regs.rsi.toBitVec = a.Q ∧ a.hy.length = 2 ∧ a.nh ≤ 2 ∧
    ExprNode x.st a.sp ∧ (∀ h ∈ dcHyps a, ExprNode x.st h) ∧ ExprNode x.st a.eq.toNat
  xcells a := DCCells a
  xacc a := RdOK a.Q 16
  need := 64

/-- `consts_resolve` on each handle in order: the first `none` (a give-up) is `none`, the first `false` is
`false`, else `true` (M4a's `allResolveH` with the model's give-ups). -/
def crAllM {T : Tables} (x : QX T) : List Handle → Option Bool
  | [] => some true
  | h :: hs =>
    match crM x h with
    | none => none
    | some false => some false
    | some true => crAllM x hs

/-- **`dm_cert_guard`'s model** (the code's order; M4a's `divModCertGuardH` with the model's give-ups). -/
def dmCertGuardM {T : Tables} (x : QX T) (a : DCArgs) : Option Bool :=
  match termGuardM x a.sp with
  | none => none
  | some false => some false
  | some true =>
    match crAllM x (dcHyps a) with
    | none => none
    | some false => some false
    | some true => crM x a.eq.toNat

variable [XHost] in
/-- **`dm_cert_guard`** (callees: `pin_term_guard` meets `termGuardC T`, `consts_resolve` meets `crC T`). -/
def dmCertGuardC (T : Tables) : Contract (QArgs T DCArgs) := qC (sigDC T) dmCertGuardM

/-! ## `dm_tp_guard` -/

/-- The name handle of a type-pin word (bits 0..31: `movl %r13d, %edi`). -/
def pinN (w : BitVec 64) : Handle := (w.setWidth 32).toNat

/-- The type handle of a type-pin word (bits 32..63: `shrq $32, %rdi`). -/
def pinT (w : BitVec 64) : Handle := (w >>> 32).toNat

/-- `dm_tp_guard`'s ghost: the op block's address `A` (`rdi`), its count word `m` (`[A + 16]`, u64), the pin words
`ps` it reads (`[A + 96 + 8j]`, `j < m` when `m ≤ 4`). -/
structure DTArgs where
  A : BitVec 64
  m : Nat
  ps : List (BitVec 64)

/-- The op block's cells the code reads, lent read-only: the count word and the pin words. -/
def DTCells (a : DTArgs) : SepProp :=
  ((a.A + 16#64) ↦₆₄ᵣ BitVec.ofNat 64 a.m) ∗ ((a.A + 96#64) ↦₆₄ᵣ* a.ps)

/-- The type pins `(hn, ht)` of the block, in order. -/
def dtPins (a : DTArgs) : List (Handle × Handle) := a.ps.map (fun w => (pinN w, pinT w))

end ConLecheX86.Prove.F9.PinsC
