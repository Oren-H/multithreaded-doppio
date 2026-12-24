import ConLecheX86Text.Version29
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

theorem lvl_subst_native_closed {code ro : Program}
    (h_ls : ConLecheX86.Text.Version29.fn.lvl_subst <:+: code)
    (h_su : ConLecheX86.Text.Version29.fn.st_mk_lsucc <:+: code)
    (h_mx : ConLecheX86.Text.Version29.fn.st_mk_lmax <:+: code)
    (h_im : ConLecheX86.Text.Version29.fn.st_mk_limax <:+: code)
    (h_gf : ConLecheX86.Text.Version29.fn.st_gen_fix <:+: code) :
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

end ConLecheX86.F2.Compose.Closed.Pw
