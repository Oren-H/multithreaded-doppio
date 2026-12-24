import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.GenChunkMkFull2
import ConLecheX86.F2.Prove.Nat.Mul1Add
import ConLecheX86.F2.Prove.Nat.MakeMeets
import ConLecheX86.F2.Prove.Nat.FromDec
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.MkLamText
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.MkApp2Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.FnC16

/-! ## The two generic interners -/

/-! ## The five expression makers -/

theorem st_mk_app_c16 [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  haveI : ConLecheX86.F2.Prove.Store.MkApp.FarOK := ConLecheX86.F2.Prove.Store.MkApp.farOK_of ro
  obtain ⟨_k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  exact ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 hk

theorem st_mk_lam_c16 [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") := by
  obtain ⟨_k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  exact ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets hk

theorem st_mk_pi_c16 [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi") := by
  obtain ⟨_k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  exact ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets hk

theorem st_mk_let_c16 [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let") := by
  obtain ⟨_k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  exact ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 hk

theorem st_mk_proj_c16 [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version29.code ro] :
    ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") := by
  obtain ⟨_k, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  exact ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hk

/-! ## The level and literal makers over the generic interners -/

/-! ## The three arithmetic entries -/

end ConLecheX86.F2.Compose.Supply.FnC16
