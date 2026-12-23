import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.FixMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

variable [XHost]

/-- `st_mk_bvar(i)`: any 64-bit `i`. -/
def mkBVarVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun _ _ _ => True) (fun st t => st.mkBVar t.regs.rdi.toBitVec.toNat) [2]

/-- `st_mk_let(ty, v, b)`. -/
def mkLetVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (fun st t => st.mkLetE t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat) [2]

/-- `st_mk_proj(sn, i, e)`: any 64-bit `i`; the names' declaration words (`DeclWordOK`). -/
def mkProjVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st img t => DeclWordOK st img.ws ∧ (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (fun st t => st.mkProj t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat) [2]

/-- `st_mk_lsucc(u)`. -/
def mkLSuccVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkLSucc t.regs.rdi.toBitVec.toNat) [2]

/-- `st_mk_lmax(u, v)`. -/
def mkLMaxVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkLMax t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_limax(u, v)`. -/
def mkLIMaxVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkLIMax t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_lparam(n)`. -/
def mkLParamVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st _ t => (st.decodeN t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkLParam t.regs.rdi.toBitVec.toNat) [2]

/-- `st_mk_nstr(p, s)`. -/
def mkNStrVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st _ t => (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧ (st.decodeS t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkNStr t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_nnum(p, k)`: any 64-bit `k`. -/
def mkNNumVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st _ t => (st.decodeN t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkNNum t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_llist(p, n)` for the caller's `n` level handles `hs` (u32 each) at `p`: they are read, not changed. -/
def mkLListVC (V : Tables) (hs : List (BitVec 32)) : Contract (MkArgs V) :=
  mkVC V (fun st _ t => (∀ h ∈ hs, (st.decodeL h.toNat).isSome) ∧ t.regs.rsi.toBitVec.toNat = hs.length)
    (fun st _ => st.internLs (hs.map (·.toNat))) []
    (fun t => t.regs.rdi.toBitVec ↦₃₂* hs) (fun t => RdOK t.regs.rdi.toBitVec (4 * hs.length))

end ConLecheX86.Prove.Store
