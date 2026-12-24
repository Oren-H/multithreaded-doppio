import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.DabsKnot152
import ConLecheX86.F2.Prove.F11.DabsTop152
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.Prove.Walk.WrapText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.TargetAbs.Knot152
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs

variable [XHost]

/-- The walk's callees at the lift's view, from their placements. -/
theorem callees [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {kap kla kpi kbv kle kpr kwr : Nat} (vi0 : StoreTImg) (st0 : Store)
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    ConLecheX86.F2.Prove.Walk.Callees (taV vi0 st0) 0 :=
  ConLecheX86.F2.Compose.Bridge.walkCallees_wk vi0 st0 (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hap)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hla) (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hpi)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hbv)
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hle) (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hpr)
    (ConLecheX86.Prove.Walk.Wrap.walk_wrap_meets_fn hwr) (Nat.two_pow_pos 32)

end ConLecheX86.F2.Prove.F11.TargetAbs.Knot152
