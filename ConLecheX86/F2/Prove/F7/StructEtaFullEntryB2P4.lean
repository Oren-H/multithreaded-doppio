import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2Goals
import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2Run
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.StructEtaFullCutPrint
import ConLecheX86.F2.Prove.F7.StructEtaFullCounts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.StructEtaFullCounts ConLecheX86.Prove.F7.StructEtaFullSuffix

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

set_option maxHeartbeats 100000000 in
/-- Piece 4 of `r_entry_pf`: the count reads and the three joins. -/
theorem r_entry_p4 (hT1 : r_entry_T1) (hT2 : r_entry_T2) (hT3 : r_entry_T3) : r_entry_G4 := by
  intro _ W K k hk n hK hSL hEF hET x R ra t s m hmem hsp hsaved hdf hkept hal h14 h15 hdi hsi hdx hla hlb hrep hφn
      hφt hlim hacc harea ha32 hb32 hcs hSw hg hge h104 h112 hsr hsw hr104 harea' hal' hlo8 hsA hB hspb hbxr hbpr
      h12r h13r h14r h15r h14t h15t hget hareat hφ64 s1 na hh1 hn1 hfn1 hrax1 hrdx1 hhv1 hp1 hw2 hh32 hax1' hdx1'
      hhl c us hv1 htag1 hfl1 htv1 hb vc hvc hc32 hpk hrc s2 φ2 hφ2 _ _ _ _ hER base ws lim o Oth hraxN hdxN hlim'
      hbg hb0 hOr hEC hEA hraxN' hrb ho6 hEnv i0 i12 m12 i24 i28 m28 _ _ hb5 heq cvF2 np nf T0 hfv hfa2 hcr hnp hnf hT
      hna' aargs haa s3 tb σ3 x3 φ3 hrep3 hgeo3 hext3 hφ3 hext3_pk hrax3 hltb hmi htb32 henv3 s4 wtb σ4 x4 φ4 hmw hrep4 hgeo4
      hext4 hφ4 hext4_pk hrax4 hlwtb hwtb32 henv4 hacc4 hsA4 hB4 hEA4 hre4 hgeo34 hext34 hφ42 hext34_pk hfs hgo s5 kt hw5 hn5 hfn5
      hrax5 hrdx5 hhv5 hpw hw2w hhw32 hax5' hdx5' hhlw T us' hvw htagw hflw htvw hbw vT hvT hT32 hpkw hrT hEA hre
      hER4 s6 tbl hft pT cT hrcx hrax6 hnameT hp0 hpt htab oT' hrdx6' heg hetl ho6T' hrdx6 hcrT hkindT hc5 ho6T cvT
      capsF2 hcrT' hfT hbit hrdxN htw hraxN6 iD iA iA1 iA4 mA4 iD12 mD12 hctor hnpT hnfT targs hta htlen lus' hvlus'
      hwus' hus'32 hlus'33 hus'2 hlsn hltT hlcC _ _ _ hzeta hce hpe heta hceq hpeq hfail hv1' hdnc hdlus lus hvlus
      hwus hus32 hlus33 hus2 haa4 hn14 hla4 hlb4 halen hpLlt hpClt hcntT hcntC hcT hcC husv hr12v hpLv hpCv hnfv
      hdxN' hgT hgC hA hB2 hnp32 hnf32 hwtbv hrcxN hrdT hrdC hrdW hrdW' hrdS hslotA hslotE hrsiE hr13E hsame
  w121_xrun hk budget 1000000
  have hcTv : ((x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64).extractLsb'
      0 32).toNat = cvT.lps.length := ConLecheX86.F2.Prove.F7.StructEtaFullCounts.count_cell_val hltT
  have hcCv : ((ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64).extractLsb' 0 32).toNat
      = cvF2.lps.length := ConLecheX86.F2.Prove.F7.StructEtaFullCounts.count_cell_val hlcC
  have hcT64 : (BitVec.setWidth 64 ((x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32)
      0#64).extractLsb' 0 32)).toNat = cvT.lps.length := by
    rw [BitVec.toNat_setWidth, hcTv]
    have := hltT.2.1
    have h32 := fld32_ltF (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64) 0
    simp only [ConLecheX86.Prove.Env.u32At, ConLecheX86.Prove.Store.fld] at this
    omega
  rcases hOr with ⟨hbe, hwe, hle⟩ | ⟨hbe, hwe, hle⟩
  ·
    have hbC : base = x4.env.eb := by rw [henv4]; exact hbe
    have hwC : ws = x4.env.ews := by rw [henv4]; exact hwe
    have hlcC' : ConLecheX86.Prove.Env.ListAt x4.env.ews lim
        (Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) cvF2.lps := by
      rw [← hwC]; exact hlcC
    have hlimC' : lim ≤ x4.env.ews.length := by rw [← hwC]; exact hlim'
    have hcCv' : ((x4.env.ews.getD (Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32)
        0#64).extractLsb' 0 32).toNat = cvF2.lps.length := ConLecheX86.F2.Prove.F7.StructEtaFullCounts.count_cell_val hlcC'
    have hr13E' : s2.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (x4.env.ews.getD ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
          (8 * ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) * 8#64
        = x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) := by
      rw [← hwC, ← hbC]; exact hr13E
    have hrdS' : RdOK (s.regs.rsp.toBitVec - 40#64) 8 := by rw [hslotA]; exact hrdS
    have hrdC' : RdOK (s2.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (x4.env.ews.getD ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
          (8 * ((s2.regs.rax.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) * 8#64) 4 := by
      rw [← hwC, ← hbC]; exact hrdC
    rw [hbC, hwC]
    have hetl' : x4.env.et = lim := by rw [henv4]; exact hle.symm
    have hlcC'' : ConLecheX86.Prove.Env.ListAt x4.env.ews x4.env.et
        (Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) cvF2.lps := by
      rw [hetl']; exact hlcC'
    by_cases hpp : Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32
        = Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32
    ·
      have hlps : cvT.lps = cvF2.lps := hsame hwC (by rw [hwC]; exact hpp)
      have hrsiE2 : s6.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
          (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
            (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) * 8#64
          = x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32) := by
        rw [hrsiE, hpp]
      f2_clear_pos 330 [6, 7, 8, 9, 16, 17, 18, 19, 27, 28, 29, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
        47, 48, 49, 50, 62, 66, 67, 69, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 91, 92,
        93, 94, 95, 96, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
        119, 120, 121, 122, 127, 128, 129, 132, 135, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 156,
        158, 159, 160, 161, 162, 164, 166, 167, 168, 169, 170, 175, 182, 183, 184, 185, 186, 187, 189, 190,
        194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 211, 212, 213, 214, 215, 216, 218, 219, 221, 222,
        223, 224, 225, 226, 229, 231, 232, 233, 234, 235, 236, 237, 240, 241, 242, 249, 250, 252, 256, 257,
        258, 259, 260, 261, 262, 267, 268, 271, 272, 274, 275, 281, 282, 284, 289, 290, 291, 292, 293, 294,
        300, 302, 304, 305, 309, 310, 314, 315, 316, 317, 318, 319, 320, 324, 325, 327] skipping hT1 hT2 hT3
      f2_revert_all_but hT1 hT2 hT3
      exact hT1
    ·
      have hne := hpp
      f2_clear_pos 329 [6, 7, 8, 9, 16, 17, 18, 19, 27, 28, 29, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
        47, 48, 49, 50, 62, 66, 67, 69, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 91, 92,
        93, 94, 95, 96, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
        119, 120, 121, 122, 127, 128, 129, 132, 135, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 156,
        158, 159, 160, 161, 162, 164, 166, 167, 168, 169, 170, 175, 182, 183, 184, 185, 186, 187, 189, 190,
        194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 211, 212, 213, 214, 215, 216, 218, 219, 221, 222,
        223, 224, 225, 226, 229, 231, 232, 233, 234, 235, 236, 237, 240, 241, 242, 249, 250, 252, 256, 257,
        258, 259, 260, 261, 262, 267, 268, 271, 272, 274, 275, 281, 282, 284, 289, 290, 291, 292, 293, 294,
        300, 302, 304, 305, 309, 310, 314, 315, 316, 317, 318, 325, 327] skipping hT1 hT2 hT3
      f2_revert_all_but hT1 hT2 hT3
      exact hT2
  ·
    have hbC : base = x4.env.rb := by rw [henv4]; exact hbe
    have hwC : ws = x4.env.rws := by rw [henv4]; exact hwe
    rw [← hbC, ← hwC, hslotA]
    f2_clear_pos 319 [6, 7, 8, 9, 16, 17, 18, 19, 27, 28, 29, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
      48, 49, 50, 62, 66, 67, 69, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 91, 92, 93, 94,
      95, 96, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121,
      122, 127, 128, 129, 132, 135, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 156, 158, 159, 160,
      161, 162, 164, 166, 167, 168, 169, 170, 175, 182, 183, 184, 185, 186, 187, 189, 190, 194, 195, 196,
      197, 199, 200, 201, 203, 204, 205, 211, 212, 213, 214, 215, 216, 218, 219, 221, 222, 223, 224, 225,
      226, 229, 231, 232, 233, 234, 235, 236, 237, 240, 241, 242, 249, 250, 252, 257, 258, 259, 260, 261,
      262, 267, 268, 271, 272, 274, 275, 281, 282, 283, 289, 290, 291, 292, 293, 294, 300, 304, 310] skipping hT1 hT2 hT3
    f2_revert_all_but hT1 hT2 hT3
    exact hT3

end ConLecheX86.F2.Prove.F7.StructEtaFull

/-! Axiom guards. -/
