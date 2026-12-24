import ConLecheX86.F2.Prove.Kept.RuleBodyAtEntry
import ConLecheX86.F2.Prove.Kept.RuleBodyAtScan
import ConLecheX86.F2.Prove.Kept.RuleBodyAtPut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK ListAt u32At RuleAt KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC FindArgs)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells)

namespace ConLecheX86.F2.Prove.Kept.RBA.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.RBA

open ConLecheX86.Prove.Kept (DImg DOK DCells ruleRead ruleHash keyW RArgs ruleGetC)
open ConLecheX86.F2.Prove.Kept (PArgs rulePutC)
open ConLecheX86.F2.Prove.Kept.RBA.Facts
open_if_ns ConLecheX86.F2.Prove.Kept.RBA

variable [XHost]

theorem _root_.ConLecheX86.F2.Prove.Kept.RBA.rule_body_at_meets_code_of {V : Tables2} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RBACode.code k) (cal : RbaCallees V) (hbnd : ILPBnd) :
    (rbaC V).Meets 0 (Kraken.Labels.label! "rule_body_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V x R ra t).runs_label (fun
    | .entry => r_entry hk cal x R ra t
    | .scan f ovl o i => r_scan hk x R ra t f ovl o i
    | .lam f ovl o n h => r_lam hk x R ra t f ovl o n h
    | .walked f ovl o b => r_walked hk x R ra t f ovl o b
    | .m f ovl o b => r_m_of hk cal hbnd x R ra t f ovl o b) .entry rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.Kept.RBA.Proof
