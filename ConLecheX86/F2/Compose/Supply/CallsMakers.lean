import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Compose.Bridge.MakerKFacts
import ConLecheX86.F2.Compose.Bridge.MakerKnotIntern
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MakersFull2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkBVar2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.PartCalls

theorem mkSortC_at_call {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
    (hf : ConLecheX86.Text.Version29.fn.st_mk_sort <:+: ConLecheX86.Text.Version29.code) :
    ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) hf
  obtain ⟨kf, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_d10 hk hkf

theorem mkFVarC_at_call {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
    (hf : ConLecheX86.Text.Version29.fn.st_mk_fvar <:+: ConLecheX86.Text.Version29.code) :
    ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) hf
  obtain ⟨kf, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_d10 hk hkf

theorem mkLSuccC_at_call {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
    (hf : ConLecheX86.Text.Version29.fn.st_mk_lsucc <:+: ConLecheX86.Text.Version29.code) :
    ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) hf
  obtain ⟨kf, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets_full hk hkf

theorem mkLIMaxC_at_call {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
    (hf : ConLecheX86.Text.Version29.fn.st_mk_limax <:+: ConLecheX86.Text.Version29.code) :
    ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) hf
  obtain ⟨kf, hkf⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets_full hk hkf

theorem mkPiC_at_call {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version29.code ro]
    (hf : ConLecheX86.Text.Version29.fn.st_mk_pi <:+: ConLecheX86.Text.Version29.code) :
    ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi") := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) hf
  exact ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hk

/-! ## The knot forms at `V.K7` -/

end ConLecheX86.F2.Compose.Supply.PartCalls
