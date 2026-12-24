import ConLecheX86.F2.Prove.F11.Leaf.CtorResid
import ConLecheX86.F2.Prove.F11.Leaf.CtorResidCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KView KImg KCells KRep KGeom KAcc KArgs KAt rmC wpS_callK Geom
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.CtorResid

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.F11.Leaf.CtorResid (take_eq_iff getAppFn_back getAppArgs_back args_step)
open ConLecheX86.F2.Prove.F11.Leaf.CtorResid.H
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
variable [XHost] (T : TierI)

/-- **`ib_struct_ctor_resid`, the pinned text**, placed anywhere in any host program: the
statement of `ConLecheX86.Prove.F11.Leaf.Stated.ib_struct_ctor_resid_meets`. -/
theorem ib_struct_ctor_resid_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_struct_ctor_resid k)
    (c nd : Nat) (hnd : 64 + c ≤ nd)
    (hpl : (paramLevelsG T c).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hmc : (mkConstK T c).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hmb : (mkBVarK T c).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hsl : (spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len")) :
    (ctorResidG T nd).Meets 0 (Kraken.Labels.label! "ib_struct_ctor_resid") :=
  ctorResid_meets_code T (ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode.code_eq_text ▸ hk) c nd hnd hpl hmc hmb hsl

end ConLecheX86.F2.Prove.F11.Leaf.CtorResid
