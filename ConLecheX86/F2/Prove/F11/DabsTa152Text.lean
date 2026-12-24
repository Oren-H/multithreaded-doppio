import ConLecheX86.F2.Prove.F11.DabsTa152
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Heap.Lend X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.TargetAbs

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

namespace Ta152

open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
variable [XHost]

theorem ib_target_abs_meets_of_go {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hgo : (goC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go")) :
    (taC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs") :=
  ta_meets_code (code_eq_text ▸ hk) hwrap hgo

end Ta152

end ConLecheX86.F2.Prove.F11.TargetAbs
