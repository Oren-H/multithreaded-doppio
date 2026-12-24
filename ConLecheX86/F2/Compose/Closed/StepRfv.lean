import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Bridge.RfvDoor
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F11.RfvRow
import ConLecheX86.F2.Compose.Bridge.RfvIC
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Compose.Placed3.Tied

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Closed.StepRfv

open ConLecheX86.Compose (HostOf)

variable [XHost]

variable
  (h_rfv_cycle_callees : ∀ {k_app k_lam k_pi k_let k_proj k_sort k_const k_fvar k_lzero k_appn k_wrap k_gf : Nat},
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_app k_app →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lam k_lam →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_pi k_pi →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_let k_let →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_proj k_proj →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_sort k_sort →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_const k_const →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_fvar k_fvar →
    XInfixAt ConLecheX86.Text.Version37.fn.st_mk_lzero k_lzero →
    XInfixAt ConLecheX86.Text.Version37.fn.mk_app_n k_appn →
    XInfixAt ConLecheX86.Text.F2.fn.walk_wrap k_wrap →
    XInfixAt ConLecheX86.Text.Version37.fn.st_gen_fix k_gf →
    ∀ (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dg : Nat),
      dg + 32 < 2 ^ 64 → dg + 32 < 2 ^ 32 →
      ConLecheX86.F2.Prove.F11.Rfv.RfvCallees (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) (dg + 32))

include h_rfv_cycle_callees in
theorem rfv_callees_c3 {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dg : Nat) (h32 : dg + 32 < 2 ^ 32) :
    ConLecheX86.F2.Prove.F11.Rfv.RfvCallees (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) (dg + 32) := by
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_app
  obtain ⟨_, p_lam⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_pi
  obtain ⟨_, p_let⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_let
  obtain ⟨_, p_proj⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_st_mk_proj
  obtain ⟨_, p_sort⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_sort
  obtain ⟨_, p_const⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_const
  obtain ⟨_, p_fvar⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_mk_fvar
  obtain ⟨_, p_lzero⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_Pa1_st_mk_lzero
  obtain ⟨_, p_appn⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F5B1_mk_app_n
  obtain ⟨_, p_wrap⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_InstRev3_walk_wrap
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F2GenD10_st_gen_fix
  exact h_rfv_cycle_callees p_app p_lam p_pi p_let p_proj p_sort p_const p_fvar p_lzero p_appn p_wrap p_gf
    i0 st0 dg (by lia) h32

include h_rfv_cycle_callees in
theorem ib_replace_fvars_closed_c3 {ro : Program} [HostOf ConLecheX86.Text.Version37.code ro]
    {dm : Nat} (h32 : 32 ≤ dm) (hlt : dm < 2 ^ 32)
    (i0 : ConLecheX86.Prove.Store.StoreTImg) (st0 : Store) (dd : Nat) :
    ConLecheX86.F2.Compose.Bridge.RfvTwo.RfvDoor (ConLecheX86.F2.Compose.Bridge.RfvK.rfvV i0 st0) dm dd := by
  obtain ⟨dg, rfl⟩ : ∃ dg, dm = dg + 32 := ⟨dm - 32, by lia⟩
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Walk2_ib_replace_fvars
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  exact ConLecheX86.F2.Compose.Bridge.RfvTwo.rfvDoor_of hk _ _
    (rfv_callees_c3 h_rfv_cycle_callees (ro := ro) i0 st0 dg hlt) dd

end ConLecheX86.F2.Compose.Closed.StepRfv
