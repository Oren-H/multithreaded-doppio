import ConLecheX86.Prove.F1.Apply
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.Tables
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.PaApp

def regs : ExprRec → MachineData → Prop
  | .app f a, t => t.regs.rsi.toBitVec.toNat = f ∧ t.regs.rdx.toBitVec.toNat = a
  | _, _ => False

variable [XHost]

/-- The applier's grant of `dg + 16` bytes below its entry `rsp` `r`: the pad word, the call's return slot, the
callee's grant. -/
theorem grant_pad_call (r : BitVec 64) (dg : Nat) (hd : dg + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg) := by
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 16 - 8 = dg + 8 by lia]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by lia) (by lia), show dg + 8 - 8 = dg by lia]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

omit [XHost] in
theorem regs_app {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ f a, r = .app f a := by
  cases r <;> simp only [regs] at h
  exact ⟨_, _, rfl⟩

end ConLecheX86.Prove.F1.PaApp
