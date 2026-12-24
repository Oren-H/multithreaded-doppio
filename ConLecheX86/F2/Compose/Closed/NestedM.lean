import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Placed3.Labels6
import ConLecheX86.F2.Compose.Placed3.Labels12
import ConLecheX86.F2.Compose.Bridge.B17
import ConLecheX86.F2.Compose.Bridge.B20M
import ConLecheX86.F2.Compose.Bridge.B21
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Compose.Bridge.PartB21M
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Prove.F11.StreamNestedOk32110
import ConLecheX86.F2.Prove.F11.G4.AuxFire32Top151
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.Bridge.B21Text
import ConLecheX86.F2.Prove.F11.G0.StripText
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Compose.Closed.NestedM

open ConLecheX86.Compose (HostOf)

theorem ib_stream_nested_ok32_atM {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version26.code ro]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views)
    (hNest : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) [XHost] {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_nested_ok k) (nd nf ns nl nm nb : Nat)
      (_hF : (ConLecheX86.F2.Prove.F11.auxFireIC32 T fireFR32 nf).Meets 0 (Kraken.Labels.label! "ib_aux_rule_fire"))
      (_hS : (ConLecheX86.F2.Prove.F11.stripPisBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
      (_hL : (ConLecheX86.F2.Prove.F11.spineLenK T nl).Meets 0 (Kraken.Labels.label! "spine_len"))
      (_hLL : (ConLecheX86.F2.Prove.F11.liftLooseK T nm).Meets 0 (Kraken.Labels.label! "lift_loose"))
      (_hB : (ConLecheX86.F2.Prove.F11.mkBVarK T nb).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
      (_hnm : nm + 8 ≤ 331776) (_hnb : nb + 8 ≤ 331776)
      (_hnd : 64 + nf ≤ nd ∧ 64 + ns ≤ nd ∧ 64 + nl ≤ nd ∧ 64 + nm ≤ nd ∧ 64 + nb ≤ nd),
      (ConLecheX86.F2.Prove.F11.nestedOkIC32 T fireFR32 nd).Meets 0 (Kraken.Labels.label! "ib_stream_nested_ok"))
    (hAux : ∀ [XHost] {k : Nat} (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_aux_rule_fire k)
      (T : ConLecheX86.F2.Prove.F11.TierI) (nd dR : Nat) (_hnd : 48 + dR ≤ nd)
      (_ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
      (_hr : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T dR).Meets 0 (Kraken.Labels.label! "abs_range")),
      (ConLecheX86.F2.Prove.F11.auxFireIC32 T fireFR32 nd).Meets 0 (Kraken.Labels.label! "ib_aux_rule_fire"))
    (har : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 16).Meets 0
      (Kraken.Labels.label! "abs_range"))
    (nd : Nat) (hnd : 128 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.nestedOkIC32 (ConLecheX86.F2.Compose.TierM.tierOfMR M V) fireFR32 nd).Meets 0
      (Kraken.Labels.label! "ib_stream_nested_ok") := by
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11Stream1_ib_stream_nested_ok
  obtain ⟨_, hkf⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F11G4_1_ib_aux_rule_fire
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_strip_pis
  obtain ⟨_, hap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, hla⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, hpi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_bvar
  obtain ⟨_, hle⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, hpr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, hwr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, hks⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3l_F5_Spine_code_len
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3l_Walk_LiftCode_code
  exact hNest (ConLecheX86.F2.Compose.TierM.tierOfMR M V) hk nd 64 0 0 16 0
    (hAux hkf (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 64 16 (by omega)
      (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hka) har)
    (ConLecheX86.F2.Compose.Bridge.B17.stripPisBodyIC_of_stripPisBodyC (Nat.zero_le 0)
      (@ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_body_meets _ RState
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V).I _ hkp))
    (ConLecheX86.F2.Compose.Bridge.B22.spineLenK_of_spineLenC
      (ConLecheX86.F2.Prove.F5.Spine.spine_len_meets hks))
    (ConLecheX86.F2.Compose.Bridge.B20M.liftLooseK_meets_wholeM M V.WL
      (ConLecheX86.F2.Compose.TierM.tierOfMR M V) rfl (mk := 0) (by omega)
      (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)
      (ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M V.WL) hkl
      (fun vi0 => ConLecheX86.F2.Compose.Bridge.Walk.Callees.dw
        (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hap)
        (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hla)
        (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hpi)
        (ConLecheX86.F2.Compose.Bridge.wTg_keep vi0)
        (ConLecheX86.F2.Compose.Bridge.B11.mkBVarVC_of_native (ConLecheX86.F2.Compose.Bridge.bvarPartG vi0)
          (ConLecheX86.F2.Prove.Store.MkBVar.st_mk_bvar_meets_f2 hkb))
        (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
          (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hle))
        (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
          (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hpr))
        (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn hwr) (Nat.two_pow_pos 32)))
    (ConLecheX86.F2.Compose.Bridge.B21.st_mk_bvar_meetsK
      (ConLecheX86.F2.Compose.Bridge.B21M.bvarLawsWholeM M V.WL) hkb)
    (by omega) (by omega)
    ⟨by omega, by omega, by omega, by omega, by omega⟩

end ConLecheX86.F2.Compose.Closed.NestedM
