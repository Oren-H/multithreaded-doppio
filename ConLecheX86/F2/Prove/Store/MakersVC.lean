import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.InternC2
import ConLecheX86.Prove.Store.MakersVC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Store

variable [XHost]

/-- `st_mk_bvar(i)`: any 64-bit `i`. -/
def mkBVarVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun _ _ _ => True) (fun st t => st.mkBVar2 t.regs.rdi.toBitVec.toNat) [2]

/-- `st_mk_let(ty, v, b)`. -/
def mkLetVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (fun st t => st.mkLetE2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat) [2]

/-- `st_mk_proj(sn, i, e)`: any 64-bit `i`; the names' declaration words (`DeclWordOK`). -/
def mkProjVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st img t => DeclWordOK2 st img.us ∧ (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (fun st t => st.mkProj2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat) [2]

/-- `st_mk_lsucc(u)`. -/
def mkLSuccVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkLSucc2 t.regs.rdi.toBitVec.toNat) [2]

/-- `st_mk_lmax(u, v)`. -/
def mkLMaxVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkLMax2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_limax(u, v)`. -/
def mkLIMaxVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkLIMax2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_lparam(n)`. -/
def mkLParamVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeN t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkLParam2 t.regs.rdi.toBitVec.toNat) [2]

/-- `st_mk_nstr(p, s)`. -/
def mkNStrVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeS t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkNStr2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_nnum(p, k)`: any 64-bit `k`. -/
def mkNNumVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeN t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkNNum2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_llist(p, n)` for the caller's `n` level handles `hs` (u32 each) at `p`: they are read, not changed. -/
def mkLListVC (V : Tables2) (hs : List (BitVec 32)) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (∀ h ∈ hs, (st.decodeL h.toNat).isSome) ∧ t.regs.rsi.toBitVec.toNat = hs.length)
    (fun st _ => st.internLsC2 (hs.map (·.toNat))) []
    (fun t => ConLecheX86.Prove.Store.pointsToWords32 t.regs.rdi.toBitVec hs) (fun t => RdOK t.regs.rdi.toBitVec (4 * hs.length))

end ConLecheX86.F2.Prove.Store
