import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.Hand.LvlAbove
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.View.Laws.KeptStepL
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Lvl.SubstM
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.EqvList
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.Lvl.SubstMText

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.PartRuleReads

section
variable [XHost] [HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]

theorem lvl_subst_c3 (i0 : ConLecheX86.Prove.Store.StoreTImg) :
    (ConLecheX86.F2.Prove.Lvl.SubstM.lvlSubstMC (ConLecheX86.F2.Compose.Bridge.wTg i0)).Meets 0
      (Kraken.Labels.label! "lvl_subst_m") := by
  obtain ⟨_, hksu⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, hkma⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, hkim⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  obtain ⟨_, hksb⟩ := HostOf.placed (ro := ConLecheX86.Text.Version30.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst_m
  have G := ConLecheX86.F2.Compose.Bridge.genPartG i0
  exact ConLecheX86.F2.Prove.Lvl.SubstM.lvl_subst_m_meets hksb _
    (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (d := 0) G
      (ConLecheX86.F2.Compose.Values.F2C3.st_mk_lsucc_c3 (ro := ConLecheX86.Text.Version30.rodata) hksu))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (d := 0) G
      (ConLecheX86.F2.Compose.Values.F2C3.st_mk_lmax_c3 (ro := ConLecheX86.Text.Version30.rodata) hkma))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (d := 0) G
      (ConLecheX86.F2.Compose.Values.F2C3.st_mk_limax_c3 (ro := ConLecheX86.Text.Version30.rodata) hkim))

variable (V : ConLecheX86.F2.Compose.Views)

end

end ConLecheX86.F2.Compose.Closed.PartRuleReads
