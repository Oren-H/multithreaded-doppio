import ConLecheX86Text.Version14
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.LvlSubstKStated
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Regions
import ConLecheX86.F2.Prove.F7.PropPwLsub
import ConLecheX86.F2.Compose.Bridge.PwmInM
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed.Pw

open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)

def L61 : Prop :=
  ∀ [XHost] {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {nd : Nat},
    32 ≤ nd →
    (∀ i0 : StoreTImg, (ConLecheX86.F2.Prove.F5c.lvlSubstC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "lvl_subst")) →
    (ConLecheX86.F2.Prove.F7.lvlSubstK (ConLecheX86.F2.Prove.View.wholeKView L) nd).Meets 0
      (Kraken.Labels.label! "lvl_subst")

theorem l61 : L61 := by
  unfold L61
  intro _ _ L _ hnd hn
  exact ConLecheX86.F2.Compose.Bridge.lvlSubstK_of_native L hnd hn

theorem lvl_subst_native_closed {code ro : Program}
    (h_ls : ConLecheX86.Text.Version14.fn.lvl_subst <:+: code)
    (h_su : ConLecheX86.Text.Version14.fn.st_mk_lsucc <:+: code)
    (h_mx : ConLecheX86.Text.Version14.fn.st_mk_lmax <:+: code)
    (h_im : ConLecheX86.Text.Version14.fn.st_mk_limax <:+: code)
    (h_gf : ConLecheX86.Text.Version14.fn.st_gen_fix <:+: code) :
    ∀ [XHost] [HostOf code ro] (i0 : StoreTImg),
      (ConLecheX86.F2.Prove.F5c.lvlSubstC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
        (Kraken.Labels.label! "lvl_subst") := by
  intro _ _ i0
  obtain ⟨_, hks⟩ := HostOf.placed (ro := ro) h_ls
  obtain ⟨_, hku⟩ := HostOf.placed (ro := ro) h_su
  obtain ⟨_, hkm⟩ := HostOf.placed (ro := ro) h_mx
  obtain ⟨_, hki⟩ := HostOf.placed (ro := ro) h_im
  obtain ⟨_, hkf⟩ := HostOf.placed (ro := ro) h_gf
  have G := ConLecheX86.F2.Compose.Bridge.genPartG i0
  exact ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets hks _
    (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (d := 0) G
      (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full hku hkf))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (d := 0) G
      (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets_full hkm hkf))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (d := 0) G
      (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets_full hki hkf))

theorem prop_pw_lsub_closed {code ro : Program} {V : Views}
    (h_ef : ConLecheX86.Text.F2.fn.env_find <:+: code)
    (h_ls : ConLecheX86.Text.Version14.fn.lvl_subst <:+: code)
    (h_su : ConLecheX86.Text.Version14.fn.st_mk_lsucc <:+: code)
    (h_mx : ConLecheX86.Text.Version14.fn.st_mk_lmax <:+: code)
    (h_im : ConLecheX86.Text.Version14.fn.st_mk_limax <:+: code)
    (h_gf : ConLecheX86.Text.Version14.fn.st_gen_fix <:+: code) :
    ∀ [XHost] [HostOf code ro] {k : Nat} (nd : Nat), XInfixAt ConLecheX86.Text.Version14.fn.prop_pw k → 32 ≤ nd →
      (ConLecheX86.F2.Prove.F7.PropPw.lsubC V.K7 nd).Meets 0 (Kraken.Labels.label! "prop_pw_lsub") := by
  intro _ _ k nd hk h32
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) h_ef
  rw [← ConLecheX86.F2.Prove.F7.PropPw.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.F7.PropPw.prop_pw_lsub_meets V.K7 nd (X86WP.infix_append_right hk)
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hke)
    (l61 V.WL h32 (lvl_subst_native_closed (ro := ro) h_ls h_su h_mx h_im h_gf))

example {code ro : Program} {V : Views}
    (h_ef : ConLecheX86.Text.F2.fn.env_find <:+: code)
    (h_ls : ConLecheX86.Text.Version14.fn.lvl_subst <:+: code)
    (h_su : ConLecheX86.Text.Version14.fn.st_mk_lsucc <:+: code)
    (h_mx : ConLecheX86.Text.Version14.fn.st_mk_lmax <:+: code)
    (h_im : ConLecheX86.Text.Version14.fn.st_mk_limax <:+: code)
    (h_gf : ConLecheX86.Text.Version14.fn.st_gen_fix <:+: code) :
    ∀ [XHost] [HostOf code ro] {k : Nat} (nd : Nat), XInfixAt ConLecheX86.Text.Version14.fn.prop_pw k → 32 ≤ nd →
    (ConLecheX86.F2.Prove.F7.PropPw.lsubC V.K7 nd).Meets 0 (Kraken.Labels.label! "prop_pw_lsub") :=
  prop_pw_lsub_closed (code := code) (ro := ro) (V := V) h_ef h_ls h_su h_mx h_im h_gf

end ConLecheX86.F2.Compose.Closed.Pw
