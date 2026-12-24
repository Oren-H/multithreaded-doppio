import ConLecheX86.Hand.Prove.Lpu2.Top
import ConLecheX86.Hand.Prove.Lpu2.TopCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs wpS_callLp)
open ConLecheX86.Hand.Lp (usedN usedN_spec allLP_of_usedN LpInvU DictOK Claim Claim2 LpInv2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells UArgsOK UPost lpuSetC tOff tWords wpS_callU)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)

namespace ConLecheX86.Hand.Prove.Lpu2.Top

variable [XHost]

/-- **`all_lparams_defined` meets `allLPU2`** at every placement `k` of the reader's text of its file, given the
same callee contracts. -/
theorem allLPU2_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.all_lparams_defined k)
    (hfirst : firstC.Meets 0 (Kraken.Labels.label! "names_first"))
    (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hlp : ∀ ans, (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go"))
    (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset"))
    (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (hsub2 : Sub.lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset")) :
    allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined") := by
  rw [TopCode.code_eq_text] at hk
  exact allLPU2_meets_code hk.append_left.append_left.append_left hfirst hw hlp hset hsub hgo2 hsub2

end ConLecheX86.Hand.Prove.Lpu2.Top
