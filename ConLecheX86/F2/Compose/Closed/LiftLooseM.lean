import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.Labels12
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.LiftCode
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Walk
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Closed.LiftLooseM

theorem callees_wTg {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) :
    ConLecheX86.F2.Prove.Walk.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) 0 := by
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
    (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hwr) (Nat.two_pow_pos 32)

end ConLecheX86.F2.Compose.Closed.LiftLooseM
