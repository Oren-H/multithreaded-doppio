import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.M3a.Iota
import ConLecheX86.M3a.IotaOps
import ConLecheX86.M3a.Spine
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.IotaB

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB
noncomputable section
open_if_ns ConLecheX86.Prove.F7.IotaB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## Buffers of u32 handles -/

/-! ## The arguments -/

/-! ## The signatures -/

section Sigs

variable [XHost]

end Sigs

/-! ## The models -/

/-- `pi_residual`'s model: `Red.piResidualH e args`. -/
def piResidualM (x : ConLecheX86.Prove.F7.IotaB.EB) (_ : EnvV) (_ : Bool) : RM (Option Handle) := Red.piResidualHF2 x.e (ConLecheX86.Prove.F7.IotaB.hs x.vs)

/-- `inst_spine`'s model: `Red.instSpineH args t e`. -/
def instSpineM (x : ConLecheX86.Prove.F7.IotaB.EB) (_ : EnvV) (_ : Bool) : RM Handle := Red.instSpineHF2 (ConLecheX86.Prove.F7.IotaB.hs x.vs) x.t x.e

/-- `iota_certs_full`'s model at rank `n`. -/
def certsM (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : ConLecheX86.Prove.F7.IotaB.TBD) (fe : EnvV) (e : Bool) : RM Bool :=
  iotaCertsFullHF2 fe e (K fe n e) x.d x.ty (ConLecheX86.Prove.F7.IotaB.hs x.vs)

/-- `iota_index_ok`'s model at rank `n`. -/
def indexM (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : ConLecheX86.Prove.F7.IotaB.IdxA) (fe : EnvV) (e : Bool) : RM Bool :=
  iotaIndexOkHF2 fe e (K fe n e) x.d x.mI x.rP x.cnP x.ty (ConLecheX86.Prove.F7.IotaB.hs x.ms) (ConLecheX86.Prove.F7.IotaB.hs x.is)

/-- `iota_case_at`'s model at rank `n`. -/
def caseM (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : ConLecheX86.Prove.F7.IotaB.CaseA) (fe : EnvV) (e : Bool) : RM Bool :=
  iotaCase3HF2 fe e (K fe n e) x.isK x.induct (ConLecheX86.Prove.F7.IotaB.hs x.vs)

/-! ## The contracts -/

section Contracts

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- **`pi_residual`**: `Red.piResidualH e args`, `rax` = the residual or 0. -/
def piResidualK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.IotaB.EB) := rmC V (ConLecheX86.Prove.F7.IotaB.piResidualSig nd) piResidualM fuelTop

/-- **`inst_spine`**: `Red.instSpineH args t e`. -/
def instSpineK (nd : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.IotaB.EB) := rmC V (ConLecheX86.Prove.F7.IotaB.instSpineSig nd) instSpineM fuelTop

/-- **`iota_certs_full`** at rank `n`. -/
def iotaCertsFullK (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.IotaB.TBD) := rmC V ConLecheX86.Prove.F7.IotaB.certsSig (certsM K n) n

/-- **`iota_index_ok`** at rank `n`. -/
def iotaIndexOkK (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.IotaB.IdxA) := rmC V ConLecheX86.Prove.F7.IotaB.indexSig (indexM K n) n

/-- **`iota_case_at`** at rank `n`. -/
def iotaCaseAtK (n : Nat) : Contract (KArgs V ConLecheX86.Prove.F7.IotaB.CaseA) := rmC V ConLecheX86.Prove.F7.IotaB.caseSig (caseM K n) n

/-- **`leaf_guard`**: con-leche's `Expr.leafGuard`. -/
def leafGuardK (nd : Nat) : Contract (KArgs V HH) := rmC V (ConLecheX86.Prove.F7.IotaB.leafSig nd) ConLecheX86.Prove.F7.IotaB.leafM fuelTop

theorem piResidualK_eq (nd : Nat) : piResidualK V nd = rmC V (ConLecheX86.Prove.F7.IotaB.piResidualSig nd) piResidualM fuelTop := rfl
theorem instSpineK_eq (nd : Nat) : instSpineK V nd = rmC V (ConLecheX86.Prove.F7.IotaB.instSpineSig nd) instSpineM fuelTop := rfl
theorem iotaCertsFullK_eq (n : Nat) : iotaCertsFullK V K n = rmC V ConLecheX86.Prove.F7.IotaB.certsSig (certsM K n) n := rfl
theorem iotaIndexOkK_eq (n : Nat) : iotaIndexOkK V K n = rmC V ConLecheX86.Prove.F7.IotaB.indexSig (indexM K n) n := rfl
theorem iotaCaseAtK_eq (n : Nat) : iotaCaseAtK V K n = rmC V ConLecheX86.Prove.F7.IotaB.caseSig (caseM K n) n := rfl
theorem leafGuardK_eq (nd : Nat) : leafGuardK V nd = rmC V (ConLecheX86.Prove.F7.IotaB.leafSig nd) ConLecheX86.Prove.F7.IotaB.leafM fuelTop := rfl

end Contracts

/-! ## The fields by `rfl` (for callers) -/

section Fields

variable [XHost]

end Fields

/-- The model of `iota_index_ok` at `mI ≠ rP` is the else-branch of `iotaIndexOkH` (what the text computes). -/
theorem indexM_eq (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : ConLecheX86.Prove.F7.IotaB.IdxA) (fe : EnvV) (e : Bool)
    (h : x.mI ≠ x.rP) :
    indexM K n x fe e = (do
      match ← Red.piResidualHF2 x.ty (ConLecheX86.Prove.F7.IotaB.hs x.ms) with
      | some residual => do
        let resArgs ← Red.appArgs residual
        defEqListH fe e (K fe n e) x.d (resArgs.drop x.cnP) (ConLecheX86.Prove.F7.IotaB.hs x.is)
      | none => pure false) := by
  simp only [indexM, iotaIndexOkHF2, h, ite_false]; rfl

end
end ConLecheX86.F2.Prove.F7.IotaB
