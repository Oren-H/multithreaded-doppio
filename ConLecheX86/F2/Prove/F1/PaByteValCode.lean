import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.GenByteMakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.Prove.F1.PaBVar
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc any_absorb drop3)

namespace ConLecheX86.F2.Prove.F1.PaByteVal

def regs : ExprRec → MachineData → Prop
  | .byteArrayVal b, t => t.regs.rdx.toBitVec.toNat = (b.data.toList.map UInt8.toBitVec).length
  | _, _ => False

/-- A handle with bytes is below `2 ^ 32`. -/
theorem lt32_of_decodeB {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeB h).isSome) : h < 2 ^ 32 := by
  cases hn : st.node? h with
  | none => simp [Store.decodeB, Store.viewB?, hn] at hd
  | some v => exact lt32_of_node hok hn

theorem litResOK_intern2 {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.intern2 v = some (h, st')) : LitResOK st' lr := by
  have e : st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
    rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  unfold LitResOK at hl ⊢
  rw [e.1, e.2]; exact hl

theorem litResOK_internC2 {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.internC2 v = some (h, st')) : LitResOK st' lr := by
  have e : st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
    rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ <;>
      exact ⟨rfl, rfl⟩
  unfold LitResOK at hl ⊢
  rw [e.1, e.2]; exact hl

variable [XHost]

/-- The caller's cells: the bytes at `rsi` and the word `S_LIT_RES`. -/
def buf (lr : BitVec 64) : ExprRec → MachineData → SepProp
  | .byteArrayVal b, t => (t.regs.rsi.toBitVec ↦ᵣ (b.data.toList.map UInt8.toBitVec)) ∗ LitCell t.regs.r14.toBitVec lr
  | _, _ => emp

/-- The bytes are readable. -/
def bufAcc : ExprRec → MachineData → Prop
  | .byteArrayVal b, t => RdOK t.regs.rsi.toBitVec (b.data.toList.map UInt8.toBitVec).length
  | _, _ => True

variable {V : Tables2} {entry : PState → Nat → ExprRec → Except Exit PState} {lr : BitVec 64}

end ConLecheX86.F2.Prove.F1.PaByteVal
