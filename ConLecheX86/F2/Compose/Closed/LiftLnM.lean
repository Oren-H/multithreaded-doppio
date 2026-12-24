import ConLecheX86.F2.Compose.Bridge.B20CMDis
import ConLecheX86.F2.Compose.Bridge.B20CN
import ConLecheX86.F2.Compose.Bridge.B20M
import ConLecheX86.F2.Compose.Bridge.B20N
import ConLecheX86.F2.Compose.Bridge.LiftTwo
import ConLecheX86.F2.Prove.Walk.TwoWaysAt
import ConLecheX86.F2.Compose.Closed.LiftLooseM
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Supply.BlockWalksText
import ConLecheX86.F2.Prove.Walk.LnCodeText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Walk
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.LiftLnM

theorem callees_wTg {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) :
    ConLecheX86.F2.Prove.Walk.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) 32 := by
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hla⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hpi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hbv⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hle⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hpr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hwr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Compose.Bridge.Walk.Callees.dw
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hap)
    (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hla)
    (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hpi)
    (ConLecheX86.F2.Compose.Bridge.wTg_keep vi0)
    (ConLecheX86.F2.Compose.Bridge.B11.mkBVarVC_of_native (ConLecheX86.F2.Compose.Bridge.bvarPartG vi0)
      (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hbv))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
      (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hle))
    (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
      (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hpr))
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hwr) (by decide)

theorem lift_ln_c3M {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) (hnd : 80 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_ln") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lift_keep
  rw [← ConLecheX86.F2.Prove.Walk.LnCode.code_eq_text] at hkl
  obtain ⟨_, hko⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3l_Walk_LiftCode_code
  refine ConLecheX86.F2.Compose.Bridge.LiftTwo.liftLooseCK_two M V.WL T hV (ConLecheX86.F2.Prove.Walk.test_infix rfl hkl) ?_ ?_
  · exact ConLecheX86.F2.Compose.Bridge.B20CN.liftLooseCK_meets_wholeM M V.WL T hV (mk := 32) hnd (by decide) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) hkl hko (fun vi0 => callees_wTg (ro := ro) vi0)
      ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok
  · exact ConLecheX86.F2.Compose.Bridge.B20CMDis.liftLooseCK_meetsM M V.WL T hV (mk := 0) (by lia) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL) (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) hko
      (fun vi0 => ConLecheX86.F2.Compose.Closed.LiftLooseM.callees_wTg (ro := ro) vi0)

theorem lift_ln_zeroM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (M : LMap) (V : Views) (T : TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) (nd : Nat) (hnd : 80 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.liftLooseK T nd).Meets 0 (Kraken.Labels.label! "lift_ln") := by
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lift_keep
  rw [← ConLecheX86.F2.Prove.Walk.LnCode.code_eq_text] at hkl
  obtain ⟨_, hko⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3l_Walk_LiftCode_code
  refine ConLecheX86.F2.Compose.Bridge.LiftTwo.liftLooseK_two M V.WL T hV (ConLecheX86.F2.Prove.Walk.test_infix rfl hkl) ?_ ?_
  · exact ConLecheX86.F2.Compose.Bridge.B20N.liftLooseK_meets_wholeM M V.WL T hV (mk := 32) hnd (by decide) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) hkl hko (fun vi0 => callees_wTg (ro := ro) vi0)
      ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok
  · exact ConLecheX86.F2.Compose.Bridge.B20M.liftLooseK_meets_wholeM M V.WL T hV (mk := 0) (by lia) (by simp only [ConLecheX86.Prove.F7.cStackSlack]; lia)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) hko
      (fun vi0 => ConLecheX86.F2.Compose.Closed.LiftLooseM.callees_wTg (ro := ro) vi0)

end ConLecheX86.F2.Compose.Closed.LiftLnM
