import ConLecheX86.F2.Prove.F7.StructEtaFullEntryA
import ConLecheX86.F2.Prove.F7.StructEtaFullEntryB2Goals
import ConLecheX86.F2.Prove.F7.StructEtaFullSuffix
import ConLecheX86.F2.Prove.F7.StructEtaFullCounts
import ConLecheX86.F2.Prove.F7.StructEtaFullM
import ConLecheX86.F2.Prove.F7.StructEtaFullFront
import ConLecheX86.F2.Prove.F7.StructEtaFullCut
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
open_if_ns ConLecheX86.F2.Prove.F7.StructEtaFullCounts ConLecheX86.F2.Prove.F7.StructEtaFullSuffix

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.StructEtaFull

set_option maxHeartbeats 80000000 in
theorem r_entry_t2 : r_entry_T2 := by
  intro _ W K k hk n x R ra t s m hkept hal h14 h15 hdi hsi hdx hφn hφt hlim hacc ha32 hb32 hspb hbxr hbpr h12r
    h13r h14r h15r h14t h15t hget hareat s1 na hh1 hrax1 hax1' c us vc s2 φ2 base ws lim o Oth cvF2 np nf T0 hnp
    hnf hna' aargs s3 tb σ3 x3 φ3 s4 wtb σ4 x4 φ4 hrep4 hlwtb henv4 hgeo34 hext34 hφ42 hext34_pk hgo s5 kt hw5 hn5 hfn5
    hax5' T us' hvw vT hrT s6 tbl hft pT cT oT' hetl cvT capsF2 hfT iA4 mA4 hnpT hnfT targs hta htlen lus'
    hus'32 hus'2 hlsn hltT heta hceq hpeq hfail hdlus lus hus32 haa4 hn14 hla4 hlb4 halen hcntT hcT hcC husv
    hr12v hA hB2 hnp32 hnf32 hwtbv hrdT hrdW hslotA hslotE hrsiE hcTv hcCv hcT64 hlcC' hlimC' hcCv' hr13E' hrdS'
    hrdC' hlcC'' hne
  refine wpS_conseq (fun m hm => Satisfies.mono ?ent2 hm)
    (ConLecheX86.F2.Prove.F7.StructEtaFullSuffix.counts_suffix_one_at (F := ?frame) hk hltT hetl hlcC' hlimC' hne hrsiE hr13E' rfl hslotA
      hslotE hus'2 rfl hrdT hrdS' hrdW hrdC' ?arena2 ?count2 ?ok2)
  case ent2 =>
    simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
      ConLecheX86.F2.Prove.F7.StructEtaFullSuffix.blocksAssertOne]
    xent
  case arena2 =>
    intro hneU
    have hneT : lus'.length ≠ cvT.lps.length :=
      Ne.symm (ConLecheX86.F2.Prove.F7.StructEtaFullCounts.count_ne_of_cmp_false hneU hcT64 hB2)
    xcut (.fls σ4 x4 φ4)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        hgo.trans (w_gate hfn5 hvw hfT hft hta hlsn (fun hh => hneT hh.2.2.2.1)), hrep4, hgeo34,
        hext34, hφ42, hext34_pk⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        ConLecheX86.F2.Prove.F7.StructEtaFullSuffix.blocksAssertOne]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x4.env = EnvCells x.S x4.env from rfl]
      simp only [EnvCells]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
  case count2 =>
    intro _ hneC
    have hdne : cvF2.lps ≠ cvT.lps := by
      intro hh
      have hz := ConLecheX86.F2.Prove.F7.StructEtaFullCounts.ne_of_beq_false hneC
      rw [hcTv, hcCv', hh] at hz
      exact hz rfl
    xcut (.fls σ4 x4 φ4)
    case pre =>
      refine ⟨?_, rfl, hkept, h14r, h15r, h14t, h15t, hget, hareat, hlim,
        hgo.trans (w_gate hfn5 hvw hfT hft hta hlsn (fun hh => hdne hh.2.2.2.2)), hrep4, hgeo34,
        hext34, hφ42, hext34_pk⟩
      rw [← hspb]
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [FrameZ, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        ConLecheX86.F2.Prove.F7.StructEtaFullSuffix.blocksAssertOne]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x4.env = EnvCells x.S x4.env from rfl]
      simp only [EnvCells]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
  case ok2 =>
    intro heqU heqC
    have hlenT : lus'.length = cvT.lps.length := by
      have hz := congrArg BitVec.toNat heqU
      rw [hcT64, hB2] at hz
      omega
    have hlenC : cvF2.lps.length = cvT.lps.length := by
      have hz := congrArg BitVec.toNat heqC
      rw [hcTv, hcCv'] at hz
      omega
    have hgate : cvF2.lps = cvT.lps →
        M3c.structEtaFullHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
          back x.e (K x.fe n x.e) x.fe x.a.d x.a.b T us us' tbl aargs targs σ4 :=
      fun heq => hgo.trans (w_go hfn5 hvw hfT hft hta hlsn ⟨heta, hceq, hpeq, hlenT, heq⟩)
    simp only [ConLecheX86.F2.Prove.F7.StructEtaFullSuffix.afterReads]
    xrun hk
    xcut (.lps ⟨σ4, x4, φ4,
      ⟨BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec),
        s.regs.rdx.toBitVec,
        s1.regs.rax.toBitVec,
        BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32),
        BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 2) 0#32),
        s5.regs.rax.toBitVec,
        BitVec.setWidth 64 (BitVec.setWidth 32
          (x4.env.ews.getD ((s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat / 8) 0#64 >>>
            (8 * ((s6.regs.rax.toBitVec + 4#64 - x4.env.eb).toNat % 8)))),
        BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec),
        BitVec.setWidth 64 (x4.img.us.getD (s5.regs.rdx.toBitVec.toNat + 3) 0#32)⟩,
      us, us', T, tbl, aargs, targs⟩
      ⟨cvF2.lps, cvT.lps, x4.env.eb, x4.env.ews, x4.env.et,
        Store.fld (x4.env.ews.getD (o + 1) 0#64) 32 32,
        Store.fld (x4.env.ews.getD (oT' + 1) 0#64) 32 32⟩)
    case mem =>
      refine Satisfies.mono ?_ hm
      simp only [OkMem, FrameF, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        ConLecheX86.F2.Prove.F7.StructEtaFullSuffix.blocksAssertOne]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x4.env = EnvCells x.S x4.env from rfl]
      simp only [EnvCells]
      rw [← h14, ← h15, ← hspb, ← hbxr, ← hbpr, ← h12r, ← h13r]
      xent
    case pre =>
      refine ⟨⟨by rw [hspb], by rw [hspb], rfl, hkept, h14r, h15r, zx32 hdi ha32, hr12v⟩,
        ⟨h14t, h15t, by rw [← hspb]; exact hal, hget, hareat, hlim, hφn, hφt,
          zx32 hsi hb32, hdx, by dsimp only; rw [hax1']; omega, hrT,
          by dsimp only; rw [hax5']; omega,
          by rw [iA4, mA4]; exact hi_valF rfl hnfT.symm, husv,
          by dsimp only; omega, by rw [hnpT]; exact fld32_ltF _ _,
          by rw [hnfT]; exact fld32_ltF _ _, hpeq,
          haa4, by rw [halen]; exact hn14, by rw [hwtbv]; exact hta,
          by rw [hwtbv, htlen]; exact hn5, hla4, hlb4, by rw [hwtbv]; exact hlwtb,
          hus32, hus'32, hdlus, (const_dec hrep4.1.wf hvw).2, (const_dec hrep4.1.wf hvw).1,
          hrep4, hgeo34, hext34, hφ42, hext34_pk, hacc⟩,
        hrsiE, hr13E',
        (by rw [henv4]; exact Or.inl ⟨rfl, rfl, rfl⟩), hltT, hlcC'', hlenC,
        Nat.le_of_eq hA, ?_, hgate, hfail⟩
      intro j h1 h2
      exfalso
      dsimp only at h1 h2
      rw [hcT64] at h1
      omega
    case meas => omega

end ConLecheX86.F2.Prove.F7.StructEtaFull

/-! Axiom guard. -/
