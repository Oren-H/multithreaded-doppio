import ConLecheX86.F2.Prove.F9.UnTop
import ConLecheX86.F2.Prove.F9.UwCodeText
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Hand.F2.Prove.F9.UcCodeRText
import ConLecheX86.Hand.F2.Prove.F9.R2.UcGoMeets
import ConLecheX86.Hand.F2.Prove.F9.R2.UcTop

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Supply.ZeroWords (ZeroOK)

namespace ConLecheX86.F2.Compose.Supply.UnresAt

theorem class_at {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.F2.Prove.F9.Uc.ucTopC.Meets 0 (Kraken.Labels.label! "unres_class") := by
  haveI : ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_unres_class
  rw [← ConLecheX86.F2.Prove.F9.UcCodeR.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.F9.Uc.R2.unres_class_meets_of hk (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_ok_at (ro := ro) 2) ZeroOK.wrap
    fun ans => ConLecheX86.F2.Prove.F9.Uc.R2.uc_go_meets_of_six hk ans

theorem unres_at {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.F2.Prove.F9.Un.ucTopN.Meets 0 (Kraken.Labels.label! "unres_walk") := by
  haveI : ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_unres_walk
  rw [← ConLecheX86.F2.Prove.F9.UwCode.code_eq_text] at hk
  exact ConLecheX86.F2.Prove.F9.Un.unres_walk_meets hk (ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_ok_at (ro := ro) 2) ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok
    ConLecheX86.F2.Compose.Supply.ZeroWords.bw_ok (class_at (ro := ro))

end ConLecheX86.F2.Compose.Supply.UnresAt
