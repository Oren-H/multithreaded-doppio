import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

variable [XHost]

/-- `st_mk_sort(u)`. -/
def mkSortVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkSort2 t.regs.rdi.toBitVec.toNat) [2]

/-- `st_mk_const(n, us)`: the names' declaration words (`DeclWordOK2`, read in the unit image). -/
def mkConstVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st img t => DeclWordOK2 st img.us ∧ (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeLs t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkConst2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2, 3]

/-- `st_mk_fvar(idx, ty)`: any 64-bit `idx` (`idx ≥ 2^29`, a name's number, gives up). -/
def mkFVarVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkFVar2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_fvar_n(idx, ty)`: any `idx` that fits its field, a name's included. -/
def mkFVarNVC (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkFVarN2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]

/-- `st_mk_natlit(v)` with the literal-resolution word `lr` at `S_LIT_RES`. -/
def mkNatLitVC (V : Tables2) (lr : BitVec 64) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ _ => LitResOK st lr) (fun st t => st.mkNatLitC2 t.regs.rdi.toBitVec.toNat) [2]
    (fun t => LitCell t.regs.r14.toBitVec lr)

/-- `st_mk_strlit(s)` with the literal-resolution word `lr` at `S_LIT_RES`. -/
def mkStrLitVC (V : Tables2) (lr : BitVec 64) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => LitResOK st lr ∧ (st.decodeS t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkStrLit2 t.regs.rdi.toBitVec.toNat) [2]
    (fun t => LitCell t.regs.r14.toBitVec lr)

/-- `st_mk_bignat(limbs, k)` with the literal-resolution word `lr` and the limbs `ls` at `rdi` (read-only),
`rsi = |ls|`. The model is the chunk alias `mkNatLitC2`. -/
def mkBigNatVC (V : Tables2) (lr : BitVec 64) (ls : List (BitVec 64)) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => LitResOK st lr ∧ t.regs.rsi.toBitVec.toNat = ls.length)
    (fun st _ => st.mkNatLitC2 (limbVal ls)) [2]
    (fun t => LitCell t.regs.r14.toBitVec lr ∗ (t.regs.rdi.toBitVec ↦₆₄ᵣ* ls))
    (fun t => RdOK t.regs.rdi.toBitVec (8 * ls.length))

/-- `st_intern_str(bytes, len)` for the string `x` whose UTF-8 bytes are at `rdi` (read-only), `rsi = len`. The
model is `internSC2`. -/
def internStrVC (V : Tables2) (x : String) : Contract (MkArgs2 V) :=
  mkVC2 V (fun _ _ t => t.regs.rsi.toBitVec.toNat = ((utf8Bytes x).map UInt8.toBitVec).length)
    (fun st _ => st.internSC2 x) []
    (fun t => t.regs.rdi.toBitVec ↦ᵣ ((utf8Bytes x).map UInt8.toBitVec))
    (fun t => RdOK t.regs.rdi.toBitVec ((utf8Bytes x).map UInt8.toBitVec).length)

end ConLecheX86.F2.Prove.Store
