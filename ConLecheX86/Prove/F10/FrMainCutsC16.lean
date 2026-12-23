import ConLecheX86.Prove.F10.FrMainPureC16
import ConLecheX86.Prove.F10.PrepCuts
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16 ConLecheX86.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (BiTabs biInitC BiCells HCells RoCells HRel NameW2 boolW)
open ConLecheX86.Prove.F10.ResetIds (frResetC IdsRoom)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderImg OrderCells OrderAcc ofOrder nflag KeyFlags)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMain (b0 b1 b1f b2 b3 code code_eq_text)

variable [XHost]

/-- The frame at an inner cut (`r` = its `rsp` = the entry's `rsp - 8`): the return cell, the pad, the callee's
return slot and the reservation `D`, then `Bd`. -/
def fr (ra : Int64) (r : BitVec 64) (D : Nat) (Bd : SepProp) : SepProp :=
  ((r + 8#64) ↦₆₄ ra.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
    memRegion (r - 8#64 - BitVec.ofNat 64 D) D ∗ Bd

end ConLecheX86.Prove.F10.FrMainC16
