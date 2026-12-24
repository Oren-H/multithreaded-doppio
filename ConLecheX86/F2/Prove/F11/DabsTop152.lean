import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.DabsGo152
import ConLecheX86.F2.Prove.F11.DabsMemoGo152
import ConLecheX86.F2.Prove.F11.DabsMissGo152
import ConLecheX86.F2.Prove.F11.DabsTa152
import ConLecheX86.F2.Prove.F11.DabsTwo
import ConLecheX86.F2.Prove.Walk.TwoWaysAt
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
open ConLecheX86.F2.Prove.F11.TargetAbs.Both (taBothC ta_two)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again)
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code code_eq_text)

variable [XHost]

theorem ib_target_abs_door {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns)
    (hclr : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) :
    MeetsW (taC V dm) (Again (taC V dm) 0 Later (Kraken.Labels.label! "ib_target_abs_b")) 0 (Kraken.Labels.label! "ib_target_abs__door") := by
  obtain ⟨kl, hleaf⟩ := look.2
  exact ib_target_abs_door_of_go hk hleaf V dm hclr (ib_target_abs_go_meetsW hk V dm hkeep hdecl happ hlam hpi hlet hproj look)

theorem ib_target_abs_two {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns)
    (hclr : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hB : (TargetAbsB.taC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_b")) : (taBothC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs") :=
  ta_two (ConLecheX86.F2.Prove.Walk.test_infix rfl (code_eq_text ▸ hk : XInfixAt code k)) (ib_target_abs_door hk V dm hkeep hdecl happ hlam hpi hlet hproj look hclr) hB

end ConLecheX86.F2.Prove.F11.TargetAbs.Top152
