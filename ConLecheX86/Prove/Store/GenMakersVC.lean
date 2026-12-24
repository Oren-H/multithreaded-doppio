import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.GenMakers

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

variable [XHost]

/-- `st_mk_const(n, us)`: the names' declaration words (`DeclWordOK`). -/
def mkConstVC (V : Tables) : Contract (MkArgs V) :=
  mkVC V (fun st img t => DeclWordOK st img.ws ∧ (st.decodeN t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeLs t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkConst t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2, 3]

end ConLecheX86.Prove.Store
