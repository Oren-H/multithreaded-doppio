import ConLecheX86.F2.Prove.Walk.GoC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

variable [XHost]

/-- **The contract of `inst_rev_go_e`** at the reservation `dd`, the makers' reservation `dm`: `goMC` of the memo walk
with the depth `satLbr` in `rbp`. -/
def goEC (V : Tables2) (dm : Nat) (dd : Nat) : Contract (GoMArgs V) :=
  { goMC V dm true dd with
    args := fun x t => StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧
      x.k ≤ x.vs.length ∧ KOK x.vs.length x.k ∧ x.c48 = kd48 x.k satLbr ∧
      4 * x.vs.length ≤ x.top.toNat ∧
      t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
      t.regs.rbp.toBitVec.toNat = satLbr ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat satLbr = false ∧
      x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
      x.mi = true ∧ MemoInv x.q x.args x.vs.length x.st x.gen x.ws ∧
      StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
      (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
      t.regs.r13.toBitVec = BitVec.setWidth 64 x.gen ∧ RestOK x.q true x.st x.E x.args }

/-- The walk at `satLbr` at every reservation below `dd` (the induction hypothesis of its proof, and what the walks above
the saturation's edge ask of it). -/
def GoEBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (goEC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_e")

end ConLecheX86.F2.Prove.Walk
