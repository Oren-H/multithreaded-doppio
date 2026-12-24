import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Compose.Bridge.LitKnotM
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.Env.EnvFindProj
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.SlcLink
import ConLecheX86.F2.Prove.F7.StrLitToCtor
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Compose.F7Edges.F7Edges07StrM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.F2.Prove.F7.StrLitToCtorText
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.F7.LitOkText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed.ProjLitOutM

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

variable [XHost]

theorem strLitC_closed {code ro : Program}
    (h_app : ConLecheX86.Text.Version26.fn.st_mk_app <:+: code)
    (h_nl : ConLecheX86.Text.Version26.fn.st_mk_natlit <:+: code)
    (h_gf : ConLecheX86.Text.Version26.fn.st_gen_fix <:+: code) [HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.str_lit_to_ctor k) :
    ConLecheX86.F2.Prove.F7.Slc.strLitC.Meets 32 (Kraken.Labels.label! "str_lit_to_ctor") := by
  obtain ⟨_, hka⟩ := HostOf.placed (ro := ro) h_app
  obtain ⟨_, hkn⟩ := HostOf.placed (ro := ro) h_nl
  obtain ⟨_, hkf⟩ := HostOf.placed (ro := ro) h_gf
  exact ConLecheX86.F2.Prove.F7.Slc.strLit_meets_code hk
    (ConLecheX86.F2.Prove.Store.GenMk.st_mk_natlit_meets_d10 hkn hkf)
    (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hka)

theorem strLitK_closedM (M : LMap) {code ro : Program} [HostOf code ro] [ConLecheX86.F2.Prove.Store.MkApp.FarOK] {V : Views}
    (h_app : ConLecheX86.Text.Version26.fn.st_mk_app <:+: code)
    (h_nl : ConLecheX86.Text.Version26.fn.st_mk_natlit <:+: code)
    (h_gf : ConLecheX86.Text.Version26.fn.st_gen_fix <:+: code)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.str_lit_to_ctor k) :
    (ConLecheX86.F2.Prove.F7.strLitK (ConLecheX86.F2.Compose.TierM.tierOfMR M V).V 65536).Meets 0
      (Kraken.Labels.label! "str_lit_to_ctor") :=
  ConLecheX86.F2.Prove.F7.Slc.strLitKM_of_strLitC_tier M V (strLitC_closed (ro := ro) h_app h_nl h_gf hk) (by omega)

end ConLecheX86.F2.Compose.Closed.ProjLitOutM
