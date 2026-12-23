import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.PassMonoPL
import ConLecheX86.Prove.F11.ExtKeep.NestLiveC
import ConLecheX86.Prove.F11.ExtKeep.PosWalk
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
import ConLecheX86.Prove.F11.ExtKeep.ClassLiveRun

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode
open ConLecheX86.Prove.F11.Drv.PassShape (HdrCopy)

variable [XHost]

namespace R4

omit [XHost] in
theorem roPlain_w32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem roPlain_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_w32 _ _)

theorem roPlain_lps (L : BitVec 64) (l : List Handle) : ROPlain (LpsRO L l) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_w32 _ _)

theorem roAcc_mem {R : RO} {c : BitVec 64 × List (BitVec 64)} (hR : ROAcc R) (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    simp only [ROAcc] at hR
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hR.1
    · exact ih hR.2 hc

theorem roAcc_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  exact (roAcc_mem hR hc).sub (8 * o) (8 * rec.length) (by omega)

/-- A machine state with the call's argument registers (the witness of `CbA.regs`' entry state). -/
def wit (s : MachineData) (si dx : BitVec 64) : MachineData :=
  { s with regs := { s.regs with rdi := s.regs.rbx, rsi := UInt64.ofBitVec si, rdx := UInt64.ofBitVec dx } }

theorem cbcOutE_noMem (E : ConLecheX86.Prove.Env.EnvImg) (x : G4.P4.CbA) (v : ClassRead × List TargetMajor)
    (s : MachineData) (rt rt' : BitVec 64) :
    G4.P4.cbcOutE E x v s.noMem rt rt' = G4.P4.cbcOutE E x v s rt rt' := rfl

/-- `NctxFix`'s records other than its words and its parameters. -/
def Jk (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗ Nest.NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

end R4

variable (T : TierI)
variable {L : Leaf.EnvLink T.V}

end ConLecheX86.Prove.F11.Drv.Pass
