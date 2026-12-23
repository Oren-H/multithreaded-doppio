import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2Goals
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
/-- Piece 3 of `r_entry_pf`. -/
theorem r_entry_p3 (w121_hcut : r_entry_G4) : r_entry_G3 := by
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
      hwus' hus'32 hlus'33 hus'2 hlsn hltT hlcC _ _ _ hzeta hce hpe
  have heta : capsF2.eta = true := eta_true hbit (by rw [iD] at hzeta; exact hzeta)
  have hceq : tbl.ctor = c := by
    rw [iA] at hce
    have h2 := congrArg BitVec.toNat hce
    rw [lo_val hctor.symm, hrc] at h2
    exact h2
  have hpeq : targs.length = tbl.numParams := by
    rw [iA1] at hpe
    have h2 := congrArg BitVec.toNat hpe
    rw [lo_val hnpT.symm, hax5'] at h2
    omega
  have hfail : cvF2.lps ≠ cvT.lps →
      M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (false, σ4) :=
    fun hne => hgo.trans (w_gate hfn5 hvw hfT hft hta hlsn (fun hh => hne hh.2.2.2.2))
  have hv1' : σ4.store.viewE? hh1 = some (.const c us) := hext34.viewE? hv1
  obtain ⟨hdnc, hdlus⟩ := const_dec hrep4.1.wf hv1'
  obtain ⟨lus, hvlus⟩ := viewLs_of_decLs hdlus
  obtain ⟨hwus, hus32, hlus33, hus2⟩ := ls_facts hrep4.1 hvlus
  have haa4 : Red.appArgsAccS σ4.store x.a.a [] = some aargs := appArgsAccS_ext hext34 haa
  have hn14 : Red.numArgsS σ4.store x.a.a 0 = some na := numArgsS_ext hext34 hn1
  have hla4 : LiveE σ4.store x.a.a := LiveE.ext hext34 hla
  have hlb4 : LiveE σ4.store x.a.b := LiveE.ext hext34 hlb
  have halen : aargs.length = na := by
    have hz := appArgs_length haa hn1; simp at hz; omega
  have hpLlt : Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32 + 1 ≤ x4.env.ews.length := by
    have h1 := hltT.1; unfold listWords at h1; omega
  have hpClt : Store.fld (ws.getD (o + 1) 0#64) 32 32 + 1 ≤ ws.length := by
    have h1 := hlcC.1; unfold listWords at h1; omega
  have hcntT : u32At x4.env.ews (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0 = cvT.lps.length :=
    hltT.2.1
  have hcntC : u32At ws (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0 = cvF2.lps.length := hlcC.2.1
  have hcT : Store.fld (x4.env.ews.getD (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64) 0 32 =
    cvT.lps.length := hcntT
  have hcC : Store.fld (ws.getD (Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64) 0 32 = cvF2.lps.length := hcntC
  have husv : (BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us' := by
    rw [hdx5', ← WordsU.u64At_hi, hpkw, pack_hiU hT32]; exact F2.Prove.F5.Spine.unit_zext hus'32
  have hr12v : (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us := by
    rw [hdx1', ← WordsU.u64At_hi, hpk, pack_hiU hc32]; exact F2.Prove.F5.Spine.unit_zext hus32
  have hpLv := hi_valF (w := x4.env.ews.getD (oT' + 1) 0#64) (k := 8 * 4) rfl rfl
  have hpCv := hi_valF (w := ws.getD (o + 1) 0#64) (k := 8 * 4) rfl rfl
  have hnfv := hi_valF (w := x4.env.ews.getD pT 0#64) (k := 8 * 4) rfl rfl
  have hdxN' : s2.regs.rdx.toBitVec = base := hdxN
  have hgT : x4.env.eb.toNat + 8 * Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32 < 2 ^ 64 := by
    have h1 := heg.2; have h2 := hpLlt; omega
  have hgC : base.toNat + 8 * Store.fld (ws.getD (o + 1) 0#64) 32 32 < 2 ^ 64 := by
    have h1 := hbg; have h2 := hpClt; omega
  have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (x4.env.ews.getD
      (Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) 0#64))).toNat = cvT.lps.length := lo_val hcT
  have hB2 : (u64At x4.img.us (us' + 2)).toNat = lus'.length := by
    have hw : u64At x4.img.us (us' + 2) = BitVec.ofNat 64 lus'.length := hwus'
    rw [hw]; simp only [BitVec.toNat_ofNat]; omega
  have hnp32 : np < 2 ^ 32 := by rw [← hnp]; exact fld32_ltF _ _
  have hnf32 : nf < 2 ^ 32 := by rw [← hnf]; exact fld32_ltF _ _
  have hwtbv : (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = wtb :=
    zx32 hrax4 hwtb32
  have hrcxN : s6.regs.rcx.toBitVec = x4.env.eb := hrcx
  have hrdT : RdOK (s6.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
        (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) * 8#64) 4 := by
    rw [iD12, mD12, leab hrcxN _ _ hpLv (fld32_ltF _ _) hgT]
    refine hre4.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x4.env.eb.isLt
    omega
  have hrdC : RdOK (s2.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
        (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) * 8#64) 4 := by
    rw [i12, m12, leab hdxN' _ _ hpCv (fld32_ltF _ _) hgC]
    refine hrb.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := base.isLt
    omega
  have hrdW : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64
      (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) * 4#64 + 8#64) 8 := by
    rw [BitVec.add_assoc]
    refine hB4.within ?_
    obtain ⟨-, hq32, -, hq2⟩ := ls_facts hrep4.1 hvlus'
    simp only [bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, husv,
      BitVec.toNat_ofNat]
    omega
  have hrdW' : RdOK (s.regs.r15.toBitVec + 8#64 + BitVec.setWidth 64
      (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) * 4#64) 8 := by
    rw [BitVec.add_assoc]
    refine hB4.within ?_
    obtain ⟨-, hq32, -, hq2⟩ := ls_facts hrep4.1 hvlus'
    simp only [bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, husv,
      BitVec.toNat_ofNat]
    omega
  have hrdS : RdOK (s.regs.rsp.toBitVec - 104#64 + 64#64) 8 := by
    refine hsr.within ?_
    simp only [bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    omega
  have hslotA : s.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec - 104#64 + 64#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hslotE : BitVec.setWidth 64
      (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us' := by
    apply BitVec.eq_of_toNat_eq
    rw [husv, BitVec.toNat_ofNat]
    omega
  have hrsiE : s6.regs.rcx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (x4.env.ews.getD ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat / 8) 0#64 >>>
        (8 * ((s6.regs.rdx.toBitVec + 12#64 - x4.env.eb).toNat % 8)))) * 8#64
      = x4.env.eb + BitVec.ofNat 64 (8 * Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32) := by
    rw [iD12, mD12]
    exact leab hrcxN _ _ hpLv (fld32_ltF _ _) hgT
  have hr13E : s2.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
      (ws.getD ((s2.regs.rax.toBitVec + 12#64 - base).toNat / 8) 0#64 >>>
        (8 * ((s2.regs.rax.toBitVec + 12#64 - base).toNat % 8)))) * 8#64
      = base + BitVec.ofNat 64 (8 * Store.fld (ws.getD (o + 1) 0#64) 32 32) := by
    rw [i12, m12]
    exact leab hdxN' _ _ hpCv (fld32_ltF _ _) hgC
  have hsame : ws = x4.env.ews →
      Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32
        = Store.fld (ws.getD (o + 1) 0#64) 32 32 → cvT.lps = cvF2.lps := by
    intro hws hpp
    subst hws
    rw [← hpp] at hlcC
    have hlen : cvT.lps.length = cvF2.lps.length := by
      have h1 := hltT.2.1
      have h2 := hlcC.2.1
      omega
    refine list_eq_of_getD hlen ?_
    intro j hj
    have hj' : j < cvT.lps.length := by omega
    have h1 := hltT.2.2 j hj'
    have h2 := hlcC.2.2 j hj
    rw [getD_eq_getElem' hj, getD_eq_getElem' hj', ← h1, ← h2]
  w121_cut_close w121_hcut

end ConLecheX86.F2.Prove.F7.StructEtaFull

/-! Axiom guards. -/
