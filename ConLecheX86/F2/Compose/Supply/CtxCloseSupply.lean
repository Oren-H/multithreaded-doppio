import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.CtxKnotM
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Walk.CtxClose
import ConLecheX86.F2.Prove.Walk.CtxGnEach
import ConLecheX86.F2.Prove.Walk.CtxGoMeets
import ConLecheX86.F2.Prove.Walk.CtxCodeText
import ConLecheX86.F2.Prove.F7.CtxK

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.CtxCloseSupply

abbrev C3 : Program := ConLecheX86.Text.Version37.code
abbrev RO : Program := ConLecheX86.Text.Version37.rodata

/-- The knot's view over the map. -/
abbrev KVm [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)

structure GnCal [XHost] : Prop where
  clear : ConLecheX86.F2.Prove.Walk.Wn.clearC.Meets 16 (Kraken.Labels.label! "wk_clear")
  place : ConLecheX86.F2.Prove.Ctx.ctxPlaceP.Meets (Kraken.Labels.label! "ctx_place")
  gn : ∀ (vi0 : StoreTImg) (st0 : Store), ConLecheX86.F2.Prove.Walk.Callees (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0) 32 →
    (∀ dd, (ConLecheX86.F2.Prove.Walk.ctxGoC (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0) 32 dd).Meets dd (Kraken.Labels.label! "ctx_go")) →
    ∀ dd, (ConLecheX86.F2.Prove.Walk.gnRunC (ConLecheX86.Hand.Kept.WkTab.doorR (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0)) 32 dd).Meets dd (Kraken.Labels.label! "ctx_gn_run")

variable {V : ConLecheX86.F2.Compose.Views}

/-- **`ctx_close`'s native contract at the bridge's view**, from the placements. -/
theorem ctxClose_native [XHost] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] (G : GnCal) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ctx k)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) (st0 : Store) (vi0 : StoreTImg) (dd : Nat) (hdd : 32 ≤ dd) :
    (ConLecheX86.F2.Prove.Walk.ctxCloseC (ConLecheX86.Hand.Kept.WkTab.doorR (ConLecheX86.F2.Compose.Bridge.AbsKnot.viewA vi0 st0)) 32 dd).Meets
      (dd + 16) (Kraken.Labels.label! "ctx_close") :=
  have hk2 : XInfixAt (ConLecheX86.F2.Prove.Walk.CtxCode.code ++ ConLecheX86.F2.Prove.Ctx.PlaceCode.code) k := by
    rw [ConLecheX86.F2.Prove.Walk.CtxCode.code_eq_text]; exact hk
  have hk' : XInfixAt ConLecheX86.F2.Prove.Walk.CtxCode.code k := hk2.append_left
  have cal := ConLecheX86.F2.Compose.Bridge.walkCallees_wk vi0 st0 (dm := 32)
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hap)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hla)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hpi)
    (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hbv)
    (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hle)
    (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hpr)
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hwr) (by decide)
  ConLecheX86.F2.Prove.Walk.CtxClose.ctxClose_meets hk' hdd
    (G.gn vi0 st0 cal (ConLecheX86.F2.Prove.Walk.CtxGo.ctxGo_meets hk' _ 32 cal.keep cal.decl cal.app cal.lam cal.pi cal.bvar cal.letE cal.proj G.place (by decide)) dd) G.clear

theorem dm32_slack48 : 48 + 32 ≤ ConLecheX86.Prove.F7.cStackSlack := by
  unfold ConLecheX86.Prove.F7.cStackSlack; lia

/-- **`ctx_close` at the map's knot view**, with any stack need from 48 bytes on. -/
theorem ctxClose_c3G [XHost] [HostOf C3 RO] (G : GnCal) {nd : Nat} (hnd : 48 ≤ nd) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    (ConLecheX86.F2.Prove.F7.ctxCloseC (KVm M L) nd).Meets 0 (Kraken.Labels.label! "ctx_close") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_ctx
  obtain ⟨_, hap⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hla⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hpi⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hbv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hle⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hpr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hwr⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.CtxKnotM.ctxCloseK_of_native M L (dm := 32) hnd dm32_slack48 (Nat.le_refl 32)
    (fun st0 vi0 dd hdd => ctxClose_native G hk hap hla hpi hbv hle hpr hwr st0 vi0 dd hdd)

end ConLecheX86.F2.Compose.Supply.CtxCloseSupply
