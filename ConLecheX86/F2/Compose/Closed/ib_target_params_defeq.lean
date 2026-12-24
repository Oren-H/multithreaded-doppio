import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Compose.Bridge.RfvCanonK
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.SatWalk
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Prove.F5.HasLooseBVar2
import ConLecheX86.F2.Compose.Closed.st_mk_const
import ConLecheX86.F2.Compose.Closed.st_mk_lam
import ConLecheX86.F2.Compose.Closed.st_mk_lzero
import ConLecheX86.F2.Compose.Closed.st_mk_pi
import ConLecheX86.F2.Compose.Closed.st_mk_sort
import ConLecheX86.F2.Compose.Closed.walk_wrap
import ConLecheX86.F2.Compose.F11Edges.Part271
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.MkAppN2
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.F5.MkAppN2Text
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed

variable [XHost]

theorem rfv_top_at_rfvV_closed {code ro : Program} [ConLecheX86.Compose.HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] [ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK]
    (rfvCallees_knot : ∀ {V : Tables2} {dm : Nat} (st0 : Store)
      (_app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
      (_lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
      (_pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
      (_keep : TablesKeep2 V)
      (_letE : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
      (_proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
      (_sort : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort"))
      (_const : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dm (Kraken.Labels.label! "st_mk_const"))
      (_fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar"))
      (_lzero : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm
        (Kraken.Labels.label! "st_mk_lzero"))
      (_appN : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC
          (ConLecheX86.F2.Compose.Bridge.RfvK.declT
            (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT V) st0) st0)).Meets dm
        (Kraken.Labels.label! "mk_app_n"))
      (_wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
      (_hdm : dm < 2 ^ 32),
      ConLecheX86.F2.Prove.F11.Rfv.RfvCallees
        (ConLecheX86.F2.Compose.Bridge.RfvK.declT
          (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT V) st0) st0) dm)
    (rfvV_keep : ∀ (vi0 : StoreTImg) (st0 : Store),
      TablesKeep2 (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0))
    (ib_replace_fvars_closed : ∀ {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
      (_P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
      {k : Nat} (_hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_replace_fvars k) (W : Tables2) (dm dd : Nat)
      (_h_app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
      (_h_lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
      (_h_pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
      (_h_keep : TablesKeep2 W)
      (_h_let : (ConLecheX86.F2.Prove.Store.mkLetVC W).Meets dm (Kraken.Labels.label! "st_mk_let"))
      (_h_proj : (ConLecheX86.F2.Prove.Store.mkProjVC W).Meets dm (Kraken.Labels.label! "st_mk_proj"))
      (_h_sort : (ConLecheX86.F2.Prove.Store.mkSortVC W).Meets dm (Kraken.Labels.label! "st_mk_sort"))
      (_h_const : (ConLecheX86.F2.Prove.Store.mkConstVC W).Meets dm (Kraken.Labels.label! "st_mk_const"))
      (_h_fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC W).Meets dm (Kraken.Labels.label! "st_mk_fvar"))
      (_h_lzero : (mkVC2 W (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm
        (Kraken.Labels.label! "st_mk_lzero"))
      (_h_appN : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC W).Meets dm (Kraken.Labels.label! "mk_app_n"))
      (_h_decl : ∀ st img vi, W.ok st img vi → DeclWordOK2 st img.us)
      (_h_dm : dm < 2 ^ 32),
      ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor W dm dd)
    (P_ib_replace_fvars : ConLecheX86.Text.Version37.fn.ib_replace_fvars <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code)
    (P_st_mk_app : ConLecheX86.Text.Version37.fn.st_mk_app <:+: code)
    (P_st_mk_lam : ConLecheX86.Text.Version37.fn.st_mk_lam <:+: code)
    (P_st_mk_pi : ConLecheX86.Text.Version37.fn.st_mk_pi <:+: code)
    (P_st_mk_let : ConLecheX86.Text.Version37.fn.st_mk_let <:+: code)
    (P_st_mk_proj : ConLecheX86.Text.Version37.fn.st_mk_proj <:+: code)
    (P_st_mk_sort : ConLecheX86.Text.Version37.fn.st_mk_sort <:+: code)
    (P_st_mk_const : ConLecheX86.Text.Version37.fn.st_mk_const <:+: code)
    (P_st_mk_fvar : ConLecheX86.Text.Version37.fn.st_mk_fvar <:+: code)
    (P_st_mk_lzero : ConLecheX86.Text.Version37.fn.st_mk_lzero <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version37.fn.st_gen_fix <:+: code)
    (P_mk_app_n : ConLecheX86.Text.Version37.fn.mk_app_n <:+: code)
    {dg : Nat} (hdm : 80 + (dg + 32) ≤ ConLecheX86.Prove.F7.cStackSlack) :
    ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) (dg + 32) dd := by
  obtain ⟨_, h_rf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_replace_fvars
  obtain ⟨_, h_ww⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  obtain ⟨_, h_app⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_app
  obtain ⟨_, h_lam⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lam
  obtain ⟨_, h_pi⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_pi
  obtain ⟨_, h_let⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_let
  obtain ⟨_, h_proj⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_proj
  obtain ⟨_, h_fvar⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_fvar
  obtain ⟨_, h_gf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_gen_fix
  obtain ⟨_, h_sort⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_sort
  obtain ⟨_, h_const⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_const
  obtain ⟨_, h_lzero⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_lzero
  obtain ⟨_, h_appn⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_mk_app_n
  have hslack : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hdm32 : dg + 32 < 2 ^ 32 := by lia
  have happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") :=
    ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 h_app
  intro vi0 st0 dd
  have C : ConLecheX86.F2.Prove.F11.Rfv.RfvCallees (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) (dg + 32) :=
    rfvCallees_knot (V := ConLecheX86.F2.Compose.Bridge.wTg vi0) st0
      happ (st_mk_lam_closed h_lam) (st_mk_pi_closed h_pi)
      (ConLecheX86.F2.Compose.Bridge.wTg_keep vi0)
      (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 h_let))
      (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h_proj))
      (ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (st_mk_sort_closed (code := code) (ro := ro) P_st_gen_fix h_sort))
      (ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (st_mk_const_closed (code := code) (ro := ro) P_st_gen_fix h_const))
      (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 h_fvar
          (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 h_gf)))
      (ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0)
        (st_mk_lzero_closed (code := code) (ro := ro) P_st_gen_fix h_lzero))
      (ConLecheX86.F2.Prove.F5.MkAppN.mk_app_n_meets h_appn (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0)
        (rfvV_keep vi0 st0) (dg := dg) (by lia)
        (ConLecheX86.Compose.Bridge.B11.meets_any happ dg))
      (walk_wrap_closed h_ww) hdm32
  exact ib_replace_fvars_closed (code := code) (ro := ro) P_walk_wrap h_rf
    (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV vi0 st0) (dg + 32) dd
    C.app C.lam C.pi C.keep C.letE C.proj C.sort C.const C.fvar C.lzero C.appN C.decl C.dm_lt

end ConLecheX86.F2.Compose.Closed
