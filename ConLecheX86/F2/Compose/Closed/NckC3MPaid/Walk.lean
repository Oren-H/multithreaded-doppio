import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Closed.NestShareM
import ConLecheX86.F2.Compose.Closed.Part292d
import ConLecheX86.F2.Compose.Supply.Abs1IK
import ConLecheX86.F2.Compose.Bridge.AbsKnot
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F11.Nest.PosStated
import ConLecheX86.Compose.HostOf
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Compose.F5WalkText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)

namespace ConLecheX86.F2.Compose.Closed.NckC3MPaid

theorem inst1IK_m_tierOfM : ∀ (M : LMap) {Lb : Nat} (_hM : M.Is Lb) {ro : Program} [XHost]
      [HostOf ConLecheX86.Text.Version37.code ro] (V : Views),
      (ConLecheX86.F2.Prove.F11.Leaf.inst1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "inst1_m") := by
  intro M Lb hM ro _ _ V
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hkle⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkpr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  exact ConLecheX86.F2.Compose.Closed.NestShareM.inst1IK_m_tierOfM M hM (ro := ro) V
    (fun st0 vi0 => ConLecheX86.F2.Compose.Closed.Part292d.calleesM_of_places vi0 st0
      hka hkl hkp hkb hkle hkpr hkw (by decide))

theorem abs1IK_tierOfM : ∀ (M : LMap) {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] (V : Views),
      (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK (ConLecheX86.F2.Compose.TierM.tierOfMR M V) 1024).Meets 0
        (Kraken.Labels.label! "abs1") := by
  intro M ro _ _ V
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, hkb⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bvar
  obtain ⟨_, hkle⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, hkpr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, hkar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_abs_range
  exact ConLecheX86.F2.Compose.Closed.NestShareM.abs1IK_tierOfM M V
    (fun st0 vi0 dd => ConLecheX86.F2.Compose.F5Walk.abs1_of_callees
      (ConLecheX86.F2.Compose.Closed.Part292d.callees_of_places vi0 st0
        hka hkl hkp hkb hkle hkpr hkw (by decide)) (Nat.le_refl 32) hkar dd)
    ConLecheX86.F2.Compose.Supply.Abs1IK.abs1IK_of_abs1I

end ConLecheX86.F2.Compose.Closed.NckC3MPaid
