import ConLecheX86.F2.Prove.F5.InstLiftBGoECuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLiftB.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- The key as the text makes it. -/
theorem key_eq {t : MachineData} (h : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    (281470681743360#64 ||| t.regs.rdi.toBitVec) = eKey t := by
  rw [show (281470681743360#64 : BitVec 64) = 65535#64 <<< 32 by decide, LiftGo.key_or h (by decide)]
  rfl

theorem eKey_eq (t : MachineData) : eKey t = liftKey (hOf t) satLbr := by
  unfold eKey keyOf
  rw [atSat_rsi]
  rfl

/-- The text's slot address is `eSlot`. -/
theorem eSlot_eq {V : Tables2} (x : GoArgs V) (t : MachineData) (hw : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    x.wbase + ((11400714819323198485#64 * eKey t) >>> 44 &&& 18446744073709551600#64) = eSlot x t :=
  il_slot_eq x (atSat t) hw

theorem eSlot_toNat {V : Tables2} (x : GoArgs V) (t : MachineData) (hw : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    (eSlot x t).toNat + 4194304 = x.wbase.toNat + 16 * eIx t := il_slot_toNat x (atSat t) hw

theorem eIx_lt (t : MachineData) : 2 * eIx t + 1 < aWords := il_slot_lt (atSat t)

/-- **A hit of the edge walk's probe**: the slot's result is the walk's value at the depth `satLbr`. -/
theorem e_hit {V : Tables2} {x : GoArgs V} {t : MachineData} (hmo : MemoOK (ILiftP x.vs x.st) ilKind x.gen.own x.ws)
    (hdi : hOf t < 2 ^ 32) (hk : x.ws.getD (2 * eIx t) 0#64 = eKey t)
    (hg : BitVec.setWidth 32 (x.ws.getD (2 * eIx t + 1) 0#64) = x.gen.own) :
    IStable x.vs x.st (hOf t) satLbr (wRes x.ws (eIx t)).toNat :=
  memo_hit hmo (slotOf_lt (eKey t)) (k := ilKind) (key := eKey t) hk hg _ _ hdi (by decide) (eKey_eq t)

end ConLecheX86.F2.Prove.F5.InstLiftB.Go.E
