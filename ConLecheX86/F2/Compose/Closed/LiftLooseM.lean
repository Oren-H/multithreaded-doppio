import ConLecheX86Text.Version26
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

theorem callees_wTg {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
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

theorem lift_loose_c3M {ro : Program}
    (liftLooseCK_meetsM : ∀ [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2),
      (∀ {k : ConLecheX86.F2.Prove.View.KeptW} {fe img σ},
        ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → k.walk.length = aWords) →
      (∀ {k : ConLecheX86.F2.Prove.View.KeptW} {fe img σ},
        ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → StampsLe k.gen k.walk) →
      (∀ {fe img} {k : ConLecheX86.F2.Prove.View.KeptW} {σ} {gen' : BitVec 32} {ws' : List (BitVec 64)},
        ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → ws'.length = aWords →
        StampsLe gen' ws' →
        ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img
          (ConLecheX86.F2.Compose.Bridge.RfvK.keptOf k gen' ws') σ) →
      ∀ (T : TierI), T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L → ∀ {mk nd : Nat},
      16 ≤ nd → 48 + mk ≤ ConLecheX86.Prove.F7.cStackSlack →
      (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64) →
      (∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
        ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us) →
      ∀ {k : Nat}, XInfixAt ConLecheX86.F2.Prove.Walk.LiftCode.code k →
      (∀ vi0, ConLecheX86.F2.Prove.Walk.Callees
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) mk) →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro] (M : LMap) (V : Views) (T : TierI),
      T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL →
      ∀ nd : Nat, 16 ≤ nd →
      (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose") := by
  intro _ _ M V T hV nd hnd
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3l_Walk_LiftCode_code
  exact liftLooseCK_meetsM M V.WL
    (fun h => ConLecheX86.F2.Compose.Bridge.RfvKM.kept_walkLenM h)
    (fun h => ConLecheX86.F2.Compose.Bridge.RfvKM.kept_stampsM h)
    (fun h hl hs => ConLecheX86.F2.Compose.Bridge.RfvKM.keptOK_walkM h hl hs)
    T hV (mk := 0) hnd (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
    (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M V.WL)
    (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) hkl
    (fun vi0 => callees_wTg (ro := ro) vi0)

end ConLecheX86.F2.Compose.Closed.LiftLooseM
