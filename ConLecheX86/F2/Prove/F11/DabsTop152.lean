import ConLecheX86.F2.Prove.F11.DabsGo152
import ConLecheX86.F2.Prove.F11.DabsMemoGo152
import ConLecheX86.F2.Prove.F11.DabsMissGo152
import ConLecheX86.F2.Prove.F11.DabsTa152
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.DabsTa152Text
import ConLecheX86.F2.Prove.F11.DabsGo152Text

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.TargetAbs.Top152
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs
open ConLecheX86.F2.Prove.F11.TargetAbs.Go152
open ConLecheX86.F2.Prove.F11.TargetAbs.Ta152
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code code_eq_text)

variable [XHost]

/-- **`ib_target_abs_go` meets `goC V dm`**: every region of the walk's cut table is proved. -/
theorem ib_target_abs_go_meets' {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)

    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj")) :
    (goC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go") :=
  ib_target_abs_go_meets_em hk V dm hkeep hdecl happ hlam hpi hlet hproj
    (MemoGo152.hmemo_of (code_eq_text ▸ hk) V dm)
    (MissGo152.hmiss_of (code_eq_text ▸ hk) V dm)

theorem ib_target_abs_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)

    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (taC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs") :=
  ib_target_abs_meets_of_go hk V dm hkeep hdecl happ hlam hpi hlet hproj hwrap
    (ib_target_abs_go_meets' hk V dm hkeep hdecl happ hlam hpi hlet hproj)

end ConLecheX86.F2.Prove.F11.TargetAbs.Top152
