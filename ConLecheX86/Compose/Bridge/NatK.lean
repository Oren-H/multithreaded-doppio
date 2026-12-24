import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Compose.Bridge.MakerKFacts
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.ReduceNatC
import ConLecheX86.Prove.Nat.NatEntries

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Nat (Node.LimbCells Node.BoolCells Node.opIdx Node.opValue Node.maxNat)

namespace ConLecheX86.Compose.Bridge.NatK

/-! ## The models' runs -/

theorem maxNatSizeH_run (σ : RState) : maxNatSizeH σ = .ok (σ.maxNatSize, σ) := rfl

/-- A natural literal is a T_GEN node (fixed below `2^64`, variable from there). -/
theorem inGen_natLit (n : Nat) : inGen (.e (.natLit n)) = true := by
  simp only [inGen, genFixed, genVar, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- `NatBinOp`'s code in the native contract is its constructor index. -/
theorem opIdx_eq (op : ConLeche.Cached.NatBinOp) : Node.opIdx op = op.ctorIdx := by
  cases op <;> rfl

variable [XHost]

variable {V : KView}

end ConLecheX86.Compose.Bridge.NatK
