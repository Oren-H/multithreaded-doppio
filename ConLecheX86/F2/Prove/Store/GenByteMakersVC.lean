import ConLecheX86.F2.Prove.Store.GenMakersVC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

variable [XHost]

/-- `st_intern_str(bytes, len)` for the byte string `b` at `rdi` (read-only), `rsi = |b|`: the model is `internBC2`. -/
def internBytesVC (V : Tables2) (b : ByteArray) : Contract (MkArgs2 V) :=
  mkVC2 V (fun _ _ t => t.regs.rsi.toBitVec.toNat = (b.data.toList.map UInt8.toBitVec).length)
    (fun st _ => st.internBC2 b) []
    (fun t => t.regs.rdi.toBitVec ↦ᵣ (b.data.toList.map UInt8.toBitVec))
    (fun t => RdOK t.regs.rdi.toBitVec (b.data.toList.map UInt8.toBitVec).length)

/-- `st_mk_bytelit(s)` with the literal-resolution word `lr` at `S_LIT_RES`: the model is `mkByteLit2`. -/
def mkByteLitVC (V : Tables2) (lr : BitVec 64) : Contract (MkArgs2 V) :=
  mkVC2 V (fun st _ t => LitResOK st lr ∧ (st.decodeB t.regs.rdi.toBitVec.toNat).isSome)
    (fun st t => st.mkByteLit2 t.regs.rdi.toBitVec.toNat) [2]
    (fun t => LitCell t.regs.r14.toBitVec lr)

end ConLecheX86.F2.Prove.Store
