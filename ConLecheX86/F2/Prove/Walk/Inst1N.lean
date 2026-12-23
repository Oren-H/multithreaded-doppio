import ConLecheX86.Prove.Walk.RangeM
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.M3a.Inst1
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Inst1N
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.Inst1N
open ConLecheX86.F2.Prove.Walk

variable [XHost]

/-- **The contract of the non-memo `inst1`**: `Inst1M.inst1C` with `32 ≤ dd` and `32 ≤ rsp` in place of `16 ≤ dd`
and `16 ≤ rsp` (the callee `inst_rev_range` sits 16 bytes below and asks 16 of each). -/
def inst1NC (V : Tables2) (dm dd : Nat) : Contract (Inst1M.Args V) :=
  { Inst1M.inst1C V dm dd with
    args := fun x t => StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
      t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
      t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧
      x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
      48 + dm ≤ x.lim.toNat ∧ 32 ≤ dd ∧ 32 ≤ t.regs.rsp.toBitVec.toNat ∧
      t.regs.r14.toBitVec.toNat + 468 < 2 ^ 64 ∧
      (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) }

/-- `inst1NC`'s arguments give `inst1C`'s (the clauses raised only). -/
theorem inst1NC_args_inst1C {V : Tables2} {dm dd : Nat} {x : Inst1M.Args V} {t : MachineData}
    (h : (inst1NC V dm dd).args x t) : (Inst1M.inst1C V dm dd).args x t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, by omega, by omega, a13, a14⟩

/-! ## The cut table -/

/-! ## The call of `inst_rev_range` -/

/-! ## The contract is met -/

end ConLecheX86.F2.Prove.Walk.Inst1N
