import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F1.PgMetaProof
import ConLecheX86.Prove.F1.PaLps
import ConLecheX86.Prove.F1.PaPush
import ConLecheX86.Prove.F1.PaRlist
import ConLecheX86.Prove.F1.PaDecl
import ConLecheX86.Prove.F1.PaIndRes
import ConLecheX86.Prove.F1.PaIndBuild
import ConLecheX86Text.F2
import ConLecheX86.Prove.F1.PaIndBuildText
import ConLecheX86.Prove.F1.PaDeclText
import ConLecheX86.Prove.F1.PaIndResText
import ConLecheX86.Prove.F1.PaRlistText
import ConLecheX86.Prove.F1.PaPushText
import ConLecheX86.Prove.F1.PaLpsText

open Kraken.X64

namespace ConLecheX86.F2.Compose.Values.StepF1

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1
open ConLecheX86.Compose (HostOf)

/-! ## The ties: the written text's reading of each file is the reader's (by `rfl`) -/

set_option maxRecDepth 100000 in
theorem tie_pa_push : ConLecheX86.Text.F2.fn.pa_push = ConLecheX86.Text.Pa1.fn.pa_push := rfl
set_option maxRecDepth 100000 in
theorem tie_pa_ind_build : ConLecheX86.Text.F2.fn.pa_ind_build = ConLecheX86.Text.Pa1.fn.pa_ind_build := rfl

variable {code ro : Program}

theorem f1_pa_lps_of : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.pa_lps k →
    PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps") :=
  fun hk => PaLps.pa_lps_meets hk

theorem f1_pa_push_of : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.pa_push k →
    PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push") :=
  fun hk => PaPush.pa_push_meets (tie_pa_push ▸ hk)

theorem f1_pa_decl_of (hlps : ConLecheX86.Text.Version29.fn.pa_lps <:+: code)
    (hpush : ConLecheX86.Text.F2.fn.pa_push <:+: code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.pa_decl k →
      PaDecl.declC.Meets 48 (Kraken.Labels.label! "pa_decl") := by
  intro _ _ k hk
  obtain ⟨_, hplps⟩ := HostOf.placed (ro := ro) hlps
  obtain ⟨_, hppush⟩ := HostOf.placed (ro := ro) hpush
  exact PaDecl.pa_decl_meets hk (PaLps.pa_lps_meets hplps)
    (PaPush.pa_push_meets (tie_pa_push ▸ hppush))

theorem f1_pa_ind_res_of (hrl : ConLecheX86.Text.Version29.fn.pa_rlist <:+: code) :
    ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.pa_ind_res k →
      PaIndRes.iresC.Meets 32 (Kraken.Labels.label! "pa_ind_res") := by
  intro _ _ k hk
  obtain ⟨_, hprl⟩ := HostOf.placed (ro := ro) hrl
  exact PaIndRes.pa_ind_res_meets hk (PaRlist.pa_rlist_meets hprl)

theorem f1_pa_ind_build_of : ∀ [XHost] [HostOf code ro] {k : Nat},
    XInfixAt ConLecheX86.Text.F2.fn.pa_ind_build k →
    PaLps.lpsC.Meets 0 (Kraken.Labels.label! "pa_lps") →
    PaPush.pushC.Meets 0 (Kraken.Labels.label! "pa_push") →
    PaIndBuild.buildC.Meets 48 (Kraken.Labels.label! "pa_ind_build") :=
  fun hk hlps hpush => PaIndBuild.pa_ind_build_meets (tie_pa_ind_build ▸ hk) hlps hpush

theorem f1_pg_meta_of : ∀ [XHost] [HostOf code ro] {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.pg_meta k →
    SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") →
    PgMeta.metaC.Meets 48 (Kraken.Labels.label! "pg_meta") :=
  fun hk hws => PgMeta.pg_meta_meets hk hws

end ConLecheX86.F2.Compose.Values.StepF1
