import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.F11.DabsBTop152
import ConLecheX86.F2.Prove.F11.DabsTop152
import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.DabsKnot152M
import ConLecheX86.F2.Prove.F11.DabsKnot152Text
import ConLecheX86.F2.Compose.Supply.BlockWalks

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg FreshFrom)

namespace ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs
open ConLecheX86.F2.Prove.F11.TargetAbs.Knot152
open_if_ns ConLecheX86.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap
variable [XHost]

/-- **`ib_target_abs` in the knot form, from the text**: on every host that holds `ib_target_abs` at `k` and the
seven callees of its walk at their own places, at every tier `T` whose view is the whole view,
`ib_target_abs` meets `TargetAbs.targetAbsK T` at the reservation 0 — the form
`ib_target_params_defeq` and the PART match ask for. -/
theorem targetAbsK_of_codeM [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) (T : TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_target_abs k)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    (targetAbsK T).Meets 0 (Kraken.Labels.label! "ib_target_abs") := by
  obtain ⟨_, hb⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.walksB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hb
  exact targetAbsK_of_nativeM M L T hV
    (fun st0 vi0 =>
      have cal := callees vi0 st0 hap hla hpi hbv hle hpr hwr
      Top152.ib_target_abs_two hk (taV vi0 st0) 0 cal.keep cal.decl cal.app cal.lam cal.pi cal.letE cal.proj ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok
        ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok
        (TargetAbsB.Top152.ib_target_abs_meets q.targetAbs (taV vi0 st0) 0 cal.keep cal.decl cal.app cal.lam cal.pi cal.letE cal.proj cal.wrap))
    (by simp only [cStackSlack]; lia)

end ConLecheX86.F2.Prove.F11.TargetAbs.Knot152M
