import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2Goals2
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
import ConLecheX86.F2.Store.Views2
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
theorem r_entry_x2s1 : r_entry_X2_1 := by
  intro w121_hcut _ W K k hk n hK hSL hEF hET x R ra t s m hmem hsp hsaved hdf hkept hal h14 h15 hdi hsi hdx hla hlb
      hrep hφn hφt hlim hacc harea ha32 hb32 hcs hSw hg hge h104 h112 hsr hsw hr104 harea' hal' hlo8 hsA hB hspb
      hbxr hbpr h12r h13r h14r h15r h14t h15t hget hareat hφ64 s1 na hh1 hn1 hfn1 hrax1 hrdx1 hhv1 hp1 hw2 hh32
      hax1' hdx1' hhl c us hv1 htag1 hfl1 htv1 hb vc hvc hc32 hpk hrc s2 φ2 hφ2 _ _ _ _ hER base ws lim o Oth hraxN
      hdxN hlim' hbg hb0 hOr hEC hEA hraxN' hrb ho6 hEnv i0 i12 m12 i24 i28 m28 _ _ hb5 heq cvF2 np nf T0 hfv hfa2 hcr
      hnp hnf hT hna' aargs haa s3 tb σ3 x3 φ3 hrep3 hgeo3 hext3 hφ3 hext3_pk hrax3 hltb hmi htb32 henv3 s4 wtb σ4 x4 φ4 hmw
      hrep4 hgeo4 hext4 hφ4 hext4_pk hrax4 hlwtb hwtb32 henv4 hacc4 hsA4 hB4 hEA4 hre4 hgeo34 hext34 hφ42 hext34_pk hfs hgo s5 kt hw5
      hn5 hfn5 hrax5 hrdx5 hhv5 hpw hw2w hhw32 hax5' hdx5' hhlw T us' hvw htagw hflw htvw hbw vT hvT hT32 hpkw hrT
      hEA hre hER4 s6 tbl hft pT cT hrcx hrax6 hnameT hp0 hpt htab oT' hrdx6' heg hetl ho6T' hrdx6 hcrT hkindT hc5
      ho6T cvT capsF2 hcrT' hfT hbit hrdxN htw hraxN6 iD iA iA1 iA4 mA4 iD12 mD12 hctor hnpT hnfT targs hta htlen lus'
      hvlus' hwus' hus'32 hlus'33 hus'2 hlsn hltT hlcC _
  w121_xrun hk budget 1000000
  ·
    rename_i h0
    exfalso
    have hz := congrArg BitVec.toNat h0
    rw [hraxN6, BitVec.toNat_ofNat] at hz
    omega
  ·
    rename_i hz
    rw [iD] at hz
    have heta := eta_false hbit hz
    xcut (.fls σ4 x4 φ4)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        hgo.trans (w_gate hfn5 hvw hfT hft hta hlsn (by rw [heta]; simp)), hrep4, hgeo34, hext34, hφ42, hext34_pk⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x4.env = EnvCells x.S x4.env from rfl]
      simp only [EnvCells]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
  ·
    rename_i _ hne
    rw [iA] at hne
    have hcne : tbl.ctor ≠ c := by
      intro hce
      refine ne_of_beqF hne ?_
      rw [lo_val hctor.symm, hrc]
      exact hce
    xcut (.fls σ4 x4 φ4)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        hgo.trans (w_gate hfn5 hvw hfT hft hta hlsn (fun hh => hcne hh.2.1)), hrep4, hgeo34, hext34, hφ42, hext34_pk⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x4.env = EnvCells x.S x4.env from rfl]
      simp only [EnvCells]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
  ·
    rename_i _ _ hne
    rw [iA1] at hne
    have hpne : targs.length ≠ tbl.numParams := by
      intro hpe
      refine ne_of_beqF hne ?_
      rw [lo_val hnpT.symm, hax5']
      omega
    xcut (.fls σ4 x4 φ4)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        hgo.trans (w_gate hfn5 hvw hfT hft hta hlsn (fun hh => hpne hh.2.2.1)), hrep4, hgeo34, hext34,
        hφ42, hext34_pk⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x4.env = EnvCells x.S x4.env from rfl]
      simp only [EnvCells]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
  rename_i hzeta hce hpe
  w121_cut_close w121_hcut

end ConLecheX86.F2.Prove.F7.StructEtaFull

/-! Axiom guards. -/
