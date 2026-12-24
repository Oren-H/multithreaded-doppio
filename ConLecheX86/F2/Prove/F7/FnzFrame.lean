import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.Env.View
import X86WP.Heap.Field
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.FnzFrame

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open_if_ns ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FnzFrame
open_if_ns ConLecheX86.Prove.F7.FnzFrame
open_if_ns ConLecheX86.Prove

/-- The frame with a word `w` in its lowest place (the depth). -/
def FrameCellsD (ra : Int64) (t : MachineData) (w : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w)

/-- The same frame relative to the body's stack pointer `b` (`b = t.rsp - 40`). -/
def FrameSD (ra : Int64) (t : MachineData) (w b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ w)

theorem frame_rel40D {ra : Int64} {t : MachineData} {w b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 40#64) : FrameCellsD ra t w = FrameSD ra t w b := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameCellsD, FrameSD, hb, e1, e2, e3, e4, e5]

/-- **The handles lie at that place**: `ListAt` of the area's word list gives `KLoc.Holds` for every prefix.
`hb` and `hws` are the caller's facts about the area (`KLoc.Holds` asks for `hb` in exactly that shape). -/
theorem lps_holds {ws : List (BitVec 64)} {lim q0 n : Nat} {L : List Handle}
    {img : ConLecheX86.Prove.Store.StoreImg2} {e : EnvImg} {base : BitVec 64}
    (hb : base = e.eb ∨ base = e.rb) (hws : areaWs e base = ws) (hlim : lim ≤ ws.length)
    (hL : ListAt ws lim q0 L) (hn : n ≤ L.length) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e n L (KLoc.env base (2 * q0 + 1)) := by
  obtain ⟨hcap, -, hcell⟩ := hL
  refine ⟨hb, ?_, ?_⟩
  · rw [hws]
    unfold listWords at hcap
    lia
  · intro i hi
    have hiL : i < L.length := Nat.lt_of_lt_of_le hi hn
    rw [hws, u32W_eq_u32At, hcell i hiL, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiL, Option.getD_some]

end ConLecheX86.F2.Prove.F7.FnzFrame
