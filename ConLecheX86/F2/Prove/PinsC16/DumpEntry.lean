import ConLecheX86.F2.Prove.PinsC16.Dump
import ConLecheX86.F2.Prove.Pins.Ref
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.Lit
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Rules.Window
import ConLecheX86.Prove.Pins.Ref
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.OpSpec
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.DumpEntry

open Kraken.X64

set_option autoImplicit false
set_option relaxedAutoImplicit false

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.PinsC16.Dump

namespace ConLecheX86.F2.Prove.PinsC16.DumpEntry
open_if_ns ConLecheX86.Prove.PinsC16.DumpEntry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive DumpAcc DumpArgs DumpCells DumpCellsV DumpG DumpKeep DumpOK EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes OpArgs OpRes PinTabs PinTabsAcc ReadsOp StoreEnvOK TabDec VarArgs VarRes dumpCells_env envOK_of_dump envOf opBlock pnBlobC pnDumpC pnEntryC pnIdnameC pnOpC pnVariantC pnVariantEC pnVariantEC_meets_pnVariantC
open_if_ns ConLecheX86.F2.Prove.Pins

variable [XHost]

/-! ## The header's fields -/

/-! ## The entry: the prologue and the header up to `"orderResidual":[` -/

set_option maxHeartbeats 32000000 in
theorem r_entry {k G dL dS dA dI : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Dump.code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hsarr : ConLecheX86.Prove.PinsC16.SArr.pnSArrC.Meets dA (Kraken.Labels.label! "pn_sarr"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str"))
    (hdL : 8 + dL ≤ G) (hdS : 8 + dS ≤ G) (hdA : 8 + dA ≤ G) (hdI : 8 + dI ≤ G)
    (x : DumpArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargsT : pnDumpC.args x t.noMem) (haccT : pnDumpC.acc x t.noMem) :
    (cuts2 G x R ra t).Region (pnDumpC.Outcome (G + 40) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hargs, hacc, hstk, hG, hrp⟩ := hpre
  have hst0 : X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 40)) (G + 40 + 8) := hstk.1
  have hsw0 : X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 40)) (G + 40 + 8) := hstk.2
  obtain ⟨hrG, hwG⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.frame_room hG hst0 hsw0
  xrun hk
  have hO : FrmOK G x t (s.regs.rsp.toBitVec - 40#64) := by
    refine ⟨by rw [← hsp]; bv_omega, by bv_omega, hG, hrG, hwG, hargsT, haccT, hrp, ?_⟩
    show StackAt (G + 40) t.regs.rsp.toBitVec
    rw [← hsp]
    exact hstk
  have hS0 : SOK x t x.st x.w x.g :=
    ⟨hargs.2.2.2.2.2.2.1, hargs.2.2.2.2.2.2.2.2.2.1, WGrow2.refl _, haccT.2.2.1,
      hargs.2.2.2.2.2.2.2.1, ⟨rfl, rfl, rfl⟩, Store.Ext.refl _, fresh_refl x.st x.w.img, ConLecheX86.F2.Prove.Pins.WGeo.refl _, id⟩
  have hrl0 : x.rws.length = 256 := hargs.2.2.2.2.2.1
  refine ConLecheX86.Prove.PinsC16.Dump.wpS_ent (P' := DMem G x R ra t (s.regs.rsp.toBitVec - 40#64) x.rws x.w x.g) ?_ ?_
  · have e1 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by bv_omega
    have e2 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e3 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e4 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
    have e5 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    have e6 : memRegion (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (G + 8)) (G + 8) =
        memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G) G ∗
          memRegion (s.regs.rsp.toBitVec - 40#64) 8 := by
      have ea : s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (G + 8) =
          s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G := by bv_omega
      have eb : s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 G + BitVec.ofNat 64 G =
          s.regs.rsp.toBitVec - 40#64 := by bv_omega
      rw [ea, memRegion_split _ G 8 (by omega), eb]
    rw [e6]
    simp only [DMem, pnDumpC, MachineData.noMem, Bx, e1, e2, e3, e4, e5, hbx, hbp, h12, h13]
    xent
  refine step_lit hlit hdL hO ⟨rfl, h14, h15, hdf, hkept, hargs.2.2.1, hargs.1⟩ (c := 0)
    (Nat.zero_le _) (o := 0) (n := 47) (by omega) (hargs.2.1.trans (BitVec.add_zero _).symm) hargs.2.2.1
    (BitVec.add_zero _).symm rfl end_E (fun s1 hF1 _ _ hp1 hax1 => ?_)
  obtain ⟨hm1, hc1⟩ := lit_at x hp1 (Nat.zero_le _) (by omega)
  have e1 : (Tabs.dumpLits.drop 0).take 47 = ([123#8] ++ [0x0A#8]) ++
      (((Tabs.dumpLits.drop 2).take 34 ++ [0x0A#8]) ++ (Tabs.dumpLits.drop 37).take 10) := rfl
  rw [e1] at hm1
  obtain ⟨hA, hB⟩ := ConLecheX86.Prove.PinsC16.Dump.take_split (m := 2) (n := 45) hm1 rfl rfl
  obtain ⟨hB1, hB2⟩ := ConLecheX86.Prove.PinsC16.Dump.take_split (m := 35) (n := 10) hB rfl rfl
  have hL1 := ConLecheX86.Prove.PinsC16.Dump.ls_close (P := [123#8]) (linesAt_nil (Bx x)) hA (by decide)
  have hL2 := ConLecheX86.Prove.PinsC16.Dump.ls_close (P := (Tabs.dumpLits.drop 2).take 34) hL1 hB1 (by decide)
  have hLS0 : ConLecheX86.Prove.PinsC16.Dump.LS (Bx x) 37 [] := by
    refine ⟨by rw [hlen_bx hO]; omega, ?_, by simp⟩
    have f1 : F1.bytesU [123#8] = lit "\x7b" := by decide +kernel
    have f2 : F1.bytesU ((Tabs.dumpLits.drop 2).take 34) = ConLecheX86.Prove.PinsC16.Dump.fmtL := by decide +kernel
    rw [f1, f2] at hL2
    exact hL2
  have hq10 : ((Tabs.dumpLits.drop 37).take 10).length = 10 := by decide +kernel
  have hH0 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) 47 37 [] ((Tabs.dumpLits.drop 37).take 10) :=
    ConLecheX86.Prove.PinsC16.Dump.hcur_open (Q := (Tabs.dumpLits.drop 37).take 10) hLS0 (by rw [hq10]; exact hB2) (by decide)
      (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel)
  have htc0 : hdrTc none ([] : Lines) = none := rfl
  xrun hk
  refine step_str hstr hdS hO hF1 hS0.2.2.2.2.1 (ga_of hO hS0) (c := 47) (by omega) (hax1.trans rfl) end_E
    (fun s2 hF2 _ _ hsa => ?_)
  obtain ⟨n1, -, -, -, hlf1, hdx1, -, -⟩ := hsa
  have hc2 := nolf_le x (by omega) hlf1
  have hH1 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH0 hlf1 (by rw [hlen_bx hO]; omega)
  xrun hk
  refine step_lit hlit hdL hO hF2 hc2 (o := 47) (n := 16) (by omega)
    (by show s2.regs.rdx.toBitVec = _; rw [hdx1, ConLecheX86.Prove.PinsC16.Dump.off_add2]) hF2.2.2.2.2.2.1 rfl rfl end_E
    (fun s3 hF3 _ _ hp3 hax3 => ?_)
  obtain ⟨hm3, hc3⟩ := lit_at x hp3 hc2 (by omega)
  obtain ⟨hdr1, hH3, htc1⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.field_tc (T := (Tabs.dumpLits.drop 47).take 16)
    (P := (Tabs.dumpLits.drop 49).take 14) rfl hH1 htc0 hm3 (by decide) (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel)
    (by decide) (by decide +kernel)
  replace hH3 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) (47 + n1 + 16) (47 + n1 + 2) hdr1 ((Tabs.dumpLits.drop 49).take 14) := hH3
  xrun hk
  refine step_str hstr hdS hO hF3 (sok_slot hS0 _ rfl).2.2.2.2.1 (ga_of hO (sok_slot hS0 _ rfl))
    (c := 47 + n1 + 16) hc3 hax3 end_E (fun s4 hF4 _ _ hsa => ?_)
  obtain ⟨n2, -, -, -, hlf2, hdx2, -, -⟩ := hsa
  have hc4 := nolf_le x hc3 hlf2
  have hH4 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH3 hlf2 (by rw [hlen_bx hO]; omega)
  xrun hk
  refine step_lit hlit hdL hO hF4 hc4 (o := 63) (n := 14) (by omega)
    (by show s4.regs.rdx.toBitVec = _; rw [hdx2, ConLecheX86.Prove.PinsC16.Dump.off_add2]) hF4.2.2.2.2.2.1 rfl rfl end_E
    (fun s5 hF5 _ _ hp5 hax5 => ?_)
  obtain ⟨hm5, hc5⟩ := lit_at x hp5 hc4 (by omega)
  obtain ⟨hdr2, hH5, htc2⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.field_tc (T := (Tabs.dumpLits.drop 63).take 14)
    (P := (Tabs.dumpLits.drop 65).take 12) rfl hH4 htc1 hm5 (by decide) (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel)
    (by decide) (by decide +kernel)
  replace hH5 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) (47 + n1 + 16 + n2 + 14) (47 + n1 + 16 + n2 + 2) hdr2
      ((Tabs.dumpLits.drop 65).take 12) := hH5
  xrun hk
  refine step_str hstr hdS hO hF5 (sok_slot hS0 _ rfl).2.2.2.2.1 (ga_of hO (sok_slot hS0 _ rfl))
    (c := 47 + n1 + 16 + n2 + 14) hc5 hax5 end_E (fun s6 hF6 _ _ hsa => ?_)
  obtain ⟨n3, str3, hrd3, -, hlf3, hdx3, hax6, hby3⟩ := hsa
  have hc6 := nolf_le x hc5 hlf3
  have hH6 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH5 hlf3 (by rw [hlen_bx hO]; omega)
  refine step_intern hint hdI hO hF6 (sok_slot hS0 _ rfl) hrl0 (ga_of hO (sok_slot hS0 _ rfl)) hc5
    (str := str3) (by rw [hax6]) hby3 end_E (fun s7 hT st1 w1 hF7 hbx7 _ hi7 hS7 => ?_)
  obtain ⟨hrl1, hr01⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.rws_set (v := BitVec.ofNat 64 hT) hrl0
  xrun hk
  refine step_lit hlit hdL hO hF7 hc6 (o := 77) (n := 16) (by omega)
    (by show s7.regs.rbx.toBitVec = _; rw [hbx7, hdx3, ConLecheX86.Prove.PinsC16.Dump.off_add2]) hF7.2.2.2.2.2.1 rfl rfl end_E
    (fun s8 hF8 _ _ hp8 hax8 => ?_)
  obtain ⟨hm8, hc8⟩ := lit_at x hp8 hc6 (by omega)
  obtain ⟨hdr3, hH8, htc3⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.field_tcl (T := (Tabs.dumpLits.drop 77).take 16)
    (P := (Tabs.dumpLits.drop 79).take 14) rfl rfl (by omega) hH6 htc2 hm8 (by decide)
    (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel) hlf3 hrd3
  replace hH8 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) (47 + n1 + 16 + n2 + 14 + n3 + 16) (47 + n1 + 16 + n2 + 14 + n3 + 2) hdr3
      ((Tabs.dumpLits.drop 79).take 14) := hH8
  xrun hk
  refine step_str hstr hdS hO hF8 (sok_slot hS7 _ rfl).2.2.2.2.1 (ga_of hO (sok_slot hS7 _ rfl))
    (c := 47 + n1 + 16 + n2 + 14 + n3 + 16) hc8 hax8 end_E (fun s9 hF9 _ _ hsa => ?_)
  obtain ⟨n4, -, -, -, hlf4, hdx4, -, -⟩ := hsa
  have hc9 := nolf_le x hc8 hlf4
  have hH9 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH8 hlf4 (by rw [hlen_bx hO]; omega)
  xrun hk
  refine step_lit hlit hdL hO hF9 hc9 (o := 93) (n := 16) (by omega)
    (by show s9.regs.rdx.toBitVec = _; rw [hdx4, ConLecheX86.Prove.PinsC16.Dump.off_add2]) hF9.2.2.2.2.2.1 rfl rfl end_E
    (fun s10 hF10 _ _ hp10 hax10 => ?_)
  obtain ⟨hm10, hc10⟩ := lit_at x hp10 hc9 (by omega)
  obtain ⟨hdr4, hH10, htc4⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.field_keep (T := (Tabs.dumpLits.drop 93).take 16)
    (P := (Tabs.dumpLits.drop 95).take 14) rfl hH9 htc3 hm10 (by decide) (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel)
  replace hH10 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16)
      (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 2) hdr4 ((Tabs.dumpLits.drop 95).take 14) := hH10
  xrun hk
  refine step_str hstr hdS hO hF10 (sok_slot hS7 _ rfl).2.2.2.2.1 (ga_of hO (sok_slot hS7 _ rfl))
    (c := 47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16) hc10 hax10 end_E (fun s11 hF11 _ _ hsa => ?_)
  obtain ⟨n5, -, -, -, hlf5, hdx5, -, -⟩ := hsa
  have hc11 := nolf_le x hc10 hlf5
  have hH11 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH10 hlf5 (by rw [hlen_bx hO]; omega)
  xrun hk
  refine step_lit hlit hdL hO hF11 hc11 (o := 109) (n := 19) (by omega)
    (by show s11.regs.rdx.toBitVec = _; rw [hdx5, ConLecheX86.Prove.PinsC16.Dump.off_add2]) hF11.2.2.2.2.2.1 rfl rfl end_E
    (fun s12 hF12 _ _ hp12 hax12 => ?_)
  obtain ⟨hm12, hc12⟩ := lit_at x hp12 hc11 (by omega)
  obtain ⟨hdr5, hH12, htc5⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.field_keep (T := (Tabs.dumpLits.drop 109).take 19)
    (P := (Tabs.dumpLits.drop 111).take 17) rfl hH11 htc4 hm12 (by decide) (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel)
  replace hH12 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19)
      (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 2) hdr5
      ((Tabs.dumpLits.drop 111).take 17) := hH12
  xrun hk
  refine step_sarr hsarr hdA hO hF12 (sok_slot hS7 _ rfl).2.2.2.2.1 (ga_of hO (sok_slot hS7 _ rfl))
    (c := 47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19) hc12 hax12 end_E
    (fun s13 _ _ hF13 _ _ hn => ?_)
  obtain ⟨n6, hn6, hax13⟩ := hn
  obtain ⟨hlf6, hc13⟩ := sarr_le x hc12 hn6
  have hH13 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH12 hlf6 (by rw [hlen_bx hO]; omega)
  xrun hk
  refine step_lit hlit hdL hO hF13 hc13 (o := 128) (n := 17) (by omega) hax13 hF13.2.2.2.2.2.1 rfl rfl
    end_E (fun s14 hF14 _ _ hp14 hax14 => ?_)
  obtain ⟨hm14, hc14⟩ := lit_at x hp14 hc13 (by omega)
  obtain ⟨hdr6, hH14, htc6⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.field_keep (T := (Tabs.dumpLits.drop 128).take 17)
    (P := (Tabs.dumpLits.drop 130).take 15) rfl hH13 htc5 hm14 (by decide) (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel)
  replace hH14 : ConLecheX86.Prove.PinsC16.Dump.HCur (Bx x) (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 + n6 + 17)
      (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 + n6 + 2) hdr6
      ((Tabs.dumpLits.drop 130).take 15) := hH14
  xrun hk
  refine step_sarr hsarr hdA hO hF14 (sok_slot hS7 _ rfl).2.2.2.2.1 (ga_of hO (sok_slot hS7 _ rfl))
    (c := 47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 + n6 + 17) hc14 hax14 end_E
    (fun s15 u0 u1 hF15 _ _ hn => ?_)
  show wpS _ _ _ _ (SepProp.Satisfies (DMem G x R ra t _ (x.rws.set 0 (BitVec.ofNat 64 hT)) w1
    { x.g with slot := [u0, u1] }))
  obtain ⟨n7, hn7, hax15⟩ := hn
  obtain ⟨hlf7, hc15⟩ := sarr_le x hc14 hn7
  have hH15 := ConLecheX86.Prove.PinsC16.Dump.hcur_adv hH14 hlf7 (by rw [hlen_bx hO]; omega)
  have hSf : SOK x t st1 w1 { x.g with slot := [u0, u1] } := sok_slot hS7 _ rfl
  xrun hk
  refine step_lit hlit hdL hO hF15 hc15 (o := 145) (n := 20) (by omega) hax15 hF15.2.2.2.2.2.1 rfl rfl
    end_E (fun s16 hF16 _ _ hp16 hax16 => ?_)
  obtain ⟨hm16, hc16⟩ := lit_at x hp16 hc15 (by omega)
  have e16 : (Tabs.dumpLits.drop 145).take 20 = (Tabs.dumpLits.drop 145).take 19 ++ [0x0A#8] := rfl
  rw [e16] at hm16
  obtain ⟨hA16, hB16⟩ := ConLecheX86.Prove.PinsC16.Dump.take_split (m := 19) (n := 1) hm16 rfl rfl
  obtain ⟨hdr7, hH16, htc7⟩ := ConLecheX86.Prove.PinsC16.DumpEntry.field_keep (T := (Tabs.dumpLits.drop 145).take 19)
    (P := (Tabs.dumpLits.drop 147).take 17) rfl hH15 htc6 hA16 (by decide)
    (by unfold ConLecheX86.Prove.PinsC16.Dump.NQ; decide +kernel)
  have hLS16 := ConLecheX86.Prove.PinsC16.Dump.hcur_close (P := []) hH16 hB16 (by simp)
  have h19 : ((Tabs.dumpLits.drop 145).take 19).length = 19 := by decide +kernel
  rw [h19, List.length_nil] at hLS16
  simp only [Nat.add_zero] at hLS16
  rw [show 47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 + n6 + 17 + n7 + 19 + 1 =
      47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 + n6 + 17 + n7 + 20 from by omega] at hLS16
  obtain ⟨hdr8, hLS8, htc8⟩ : ∃ hdr, ConLecheX86.Prove.PinsC16.Dump.LS (Bx x) (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 +
      n6 + 17 + n7 + 20) hdr ∧ hdrTc none hdr = some str3 := ⟨_, hLS16, ConLecheX86.Prove.PinsC16.Dump.hdrTc_keep htc7 _⟩
  have hrd16 : X86WP.RdOK s16.regs.rax.toBitVec 1 := by
    rw [hax16]; exact hacc.1.sub _ 1 (by omega)
  refine ConLecheX86.Prove.PinsC16.SArr.wpS_rd8 (a := x.buf) (L := Bx x) (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 +
      n6 + 17 + n7 + 20) (addr := s16.regs.rax.toBitVec) (by simp only [DMem]; xent)
    (by rw [hlen_bx hO]; omega) hax16 (fun r1 => ?_)
  have hDlt : x.D.length < 2 ^ 64 := by have := hargs.2.2.2.1; omega
  xrun hk
  ·
    xcut (.resend (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 + n6 + 17 + n7 + 20) hdr8 str3 hT
      st1 w1 { x.g with slot := [u0, u1] } (x.rws.set 0 (BitVec.ofNat 64 hT)))
    · exact ⟨at_of hF16 hO hax16 hc16, hLS8, htc8, hi7, hrl1, hr01, hSf⟩
    · rw [hF16.1]; exact hm
  ·
    xcut (.res (47 + n1 + 16 + n2 + 14 + n3 + 16 + n4 + 16 + n5 + 19 + n6 + 17 + n7 + 20) hdr8 str3 hT st1
      w1 { x.g with slot := [u0, u1] } (x.rws.set 0 (BitVec.ofNat 64 hT)))
    · exact ⟨at_of hF16 hO hax16 hc16, hLS8, htc8, hi7, hrl1, hr01, hSf⟩
    · rw [hF16.1]; exact hm
    · omega

/-! ## The whole function -/

/-- **`pn_dump` meets its contract** on every host that holds its code, at every placement `k`, given the
contracts of its five callees with any reservations: the reservation `48 + max dL (max dS (max dA (max dI
dO)))` (the four pushes and the 8 bytes of the pad, a call's return cell, the largest callee's
reservation). -/
theorem pn_dump_meets_code {k dL dS dA dI dO : Nat} (hk : XInfixAt ConLecheX86.Prove.PinsC16.Dump.code k)
    (hlit : Lit.litC.Meets dL (Kraken.Labels.label! "pn_lit"))
    (hstr : ConLecheX86.Prove.PinsC16.Str.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hsarr : ConLecheX86.Prove.PinsC16.SArr.pnSArrC.Meets dA (Kraken.Labels.label! "pn_sarr"))
    (hint : F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str"))
    (hop : pnOpC.Meets dO (Kraken.Labels.label! "pn_op")) :
    pnDumpC.Meets (48 + max dL (max dS (max dA (max dI dO)))) (Kraken.Labels.label! "pn_dump") := by
  have e48 : 48 + max dL (max dS (max dA (max dI dO))) =
      (8 + max dL (max dS (max dA (max dI dO)))) + 40 := by omega
  rw [e48]
  intro x R ra t hcall hargs hacc hstk
  have hD := ConLecheX86.F2.Prove.Pins.Ref.call_bound hcall
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 (8 + max dL (max dS (max dA (max dI dO)))) x R ra t).runs_label
    (fun
      | .entry => r_entry hk hlit hstr hsarr hint (by omega) (by omega) (by omega) (by omega) x R ra t
          hargs hacc
      | .res c hdr tc hT st w g rws =>
          r_res hk hlit hstr hsarr (by omega) (by omega) (by omega) x R ra t c hdr tc hT st w g rws
      | .resend c hdr tc hT st w g rws =>
          r_resend hk hlit (by omega) x R ra t c hdr tc hT st w g rws
      | .op c j hdr pre tc hT st1 os hs st w g rws =>
          r_op hk hlit hop (by omega) (by omega) x R ra t c j hdr pre tc hT st1 os hs st w g rws)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, by omega,
      hargs.2.2.2.2.2.2.2.2.2.2⟩
    hmem

end ConLecheX86.F2.Prove.PinsC16.DumpEntry
