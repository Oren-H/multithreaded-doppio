import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Compose.Bridge.FrontT
import ConLecheX86.F2.Compose.Bridge.FrontTM
import ConLecheX86.F2.Prove.F10.BiInit.Whole
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Compose.Supply.ResetTwin
import ConLecheX86.F2.Prove.F1.ParseTwinC16
import ConLecheX86.F2.Prove.F10.PrepTextC16
import ConLecheX86.F2.Prove.Pins.Init
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Prove.F10.HoistRoom (hoistV)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.PayCallees

theorem pay_hpp
    (hhoist : ∀ [XHost] {k : Nat}, XInfixAt ConLecheX86.Text.Version14.fn.pr_hoist k →
      (ConLecheX86.F2.Prove.F10.PrepTwinC16.hoistCK hoistV ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16).Meets 664
        (Kraken.Labels.label! "pr_hoist")) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.F2.Prove.F10.PrepTwinC16.prPrepCK hoistV ConLecheX86.F2.Prove.F10.PrepTwinC16.hiKeep16).Meets 712
        (Kraken.Labels.label! "pr_prepare") := by
  intro _ _
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pr_prepare
  obtain ⟨_, hkh⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pr_hoist
  exact ConLecheX86.F2.Prove.F10.PrepareC16.pr_prepareT_meets _ hk (dh := 664) (by decide) (hhoist hkh)

theorem pay_hpn :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      ConLecheX86.Prove.Pins.Init.initC.Meets 0 (Kraken.Labels.label! "pn_init") := by
  intro _ _
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_pn_init
  exact ConLecheX86.F2.Prove.Pins.Init.pn_init_meets hk

end ConLecheX86.F2.Compose.Supply.PayCallees
