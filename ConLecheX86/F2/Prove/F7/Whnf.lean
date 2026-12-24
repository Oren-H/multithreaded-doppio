import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Whnf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

/-- `kr_x_get` in the knot form at `fuelTop`: the whnf slot's probe `probeW fe e h`. -/
def getC (probeW : EnvV → Bool → Handle → RM (Option Handle)) (ng : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := ConLecheX86.Prove.F7.Whnf.getRegs, res := ConLecheX86.Prove.F7.resOH, need := ng } (fun h fe e => probeW fe e h) fuelTop

/-- `kr_x_put` in the knot form at `fuelTop`: the whnf slot's put `putW fe e h v`. -/
def putC (putW : EnvV → Bool → Handle → Handle → RM Unit) (np : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.Whnf.HV) :=
  rmC V { regs := ConLecheX86.Prove.F7.Whnf.putRegs, res := fun _ _ _ => True, need := np } (fun p fe e => putW fe e p.h p.v) fuelTop

structure HVC where
  h : Handle
  v : Handle
  c : BitVec 64

def putWRegs (σ : RState) (p : HVC) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = p.h ∧ t.regs.rdx.toBitVec.toNat = p.v ∧ t.regs.r11.toBitVec = p.c ∧ LiveE σ.store p.h ∧ LiveE σ.store p.v

def putWC (putW : EnvV → Bool → BitVec 64 → Handle → Handle → RM Unit) (np : Nat) : Contract (KArgs V HVC) :=
  rmC V { regs := putWRegs, res := fun _ _ _ => True, need := np } (fun p fe e => putW fe e p.c p.h p.v) fuelTop

def rnC (nr f : Nat) : Contract (KArgs V HD) :=
  rmC V { regs := ConLecheX86.Prove.F7.HD.regs, res := ConLecheX86.Prove.F7.resOH, need := nr } (fun x fe e => M3c.reduceNatHMkF2 (K fe f e) fe x.d x.i) f

/-- `unfold_def` at `fuelTop`: M3c's `unfoldDefinitionH`. -/
def udC (nu : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := ConLecheX86.Prove.F7.Whnf.eRegs, res := ConLecheX86.Prove.F7.resOH, need := nu } (fun h fe _ => M3c.unfoldDefinitionHF2 fe h) fuelTop

end ConLecheX86.F2.Prove.F7.Whnf
