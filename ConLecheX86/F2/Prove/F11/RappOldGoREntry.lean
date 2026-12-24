import ConLecheX86.F2.Prove.F11.RappGoREntry
import ConLecheX86.F2.Prove.F11.RappOldGoRMemo
import ConLecheX86.F2.Prove.F11.RappOldC
import ConLecheX86.F2.Prove.F11.RappOldGoCuts
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RappsOldCode

open Kraken.X64

open Kraken.X64.Parser

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.Old.GoM
open ConLecheX86.F2.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsOldCode.code k) (V : Tables2) (dm dd : Nat) (x : PA V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.cuts V dm dd x R ra t).Region ((rgoC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hal, hargs, hacc0, hstk, hd64⟩ := hpre
  have hE : PEntry dm dd x t := hargs.1
  have h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hargs.2.1
  have hhd : (x.st.decodeE (hOf t)).isSome := hargs.2.2
  have hacc : PAcc x t := hacc0
  have hstk' : StackOK dd t := hstk
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hlen, hnw, hmemo, hst, hlim48, hres⟩ := id hE
  obtain ⟨hwS, hvacc, hr56, hw532, hr928, hwA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS1, hwS2, hwS3, hwS4, hwS5⟩ := id (hwS : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img)
  rw [← h14] at hwS1 hr56
  rw [← h15] at hwS2
  obtain ⟨-, hhl3, -⟩ := MkApp.kid_facts2 hiok hhd
  have hhl : hOf t < x.img.us.length := by lia
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  rw [← hrdi] at hhl
  obtain ⟨v, hv⟩ := view_of_isSome hhd
  have htag := tag_hdr hiok hv
  rw [← hrdi] at htag
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk' (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    have e : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
    rw [e]; exact this
  have htag0 := htag
  rw [rgoC_pre]
  simp only [PCells, StoreCells2, HotCells, WalkCells]
  rw [← h14, ← h15, ← hbx]
  xnormt
  cases v with
  | bvar i =>
    rw [show ConLecheX86.Prove.Store.tagOf (.e (.bvar i)) = 1 from rfl] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (Nat.le_of_lt hd64) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
          ⟨by
            rw [rapp_leaf x.names x.us 0 x.n hv trivial]
            simp only [Option.some.injEq, Prod.mk.injEq, and_true, BitVec.toNat_setWidth]
            simp only [hOf]; rw [hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))],
            hiok, hvok, hvacc, Grow2.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [PCells, StoreCells2, HotCells, WalkCells]
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm
  | fvar i ty =>
    rw [show ConLecheX86.Prove.Store.tagOf (.e (.fvar i ty)) = 2 from rfl] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (Nat.le_of_lt hd64) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
          ⟨by
            rw [rapp_leaf x.names x.us 0 x.n hv trivial]
            simp only [Option.some.injEq, Prod.mk.injEq, and_true, BitVec.toNat_setWidth]
            simp only [hOf]; rw [hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))],
            hiok, hvok, hvacc, Grow2.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [PCells, StoreCells2, HotCells, WalkCells]
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm
  | sort u =>
    rw [show ConLecheX86.Prove.Store.tagOf (.e (.sort u)) = 3 from rfl] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (Nat.le_of_lt hd64) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
          ⟨by
            rw [rapp_leaf x.names x.us 0 x.n hv trivial]
            simp only [Option.some.injEq, Prod.mk.injEq, and_true, BitVec.toNat_setWidth]
            simp only [hOf]; rw [hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))],
            hiok, hvok, hvacc, Grow2.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [PCells, StoreCells2, HotCells, WalkCells]
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm
  | const c u =>
    rw [show ConLecheX86.Prove.Store.tagOf (.e (.const c u)) = 4 from rfl] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
        have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
        rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
      have hBase : Base dm dd x t := ⟨hE, h32, hhd, hacc, hstk', hal, hge, hd64⟩
      xcut (.const c u)
      · exact ⟨⟨by rw [hsp]; simp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hBase⟩, hdi, hv⟩
      · simp only [Mem0, GCells, PCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.ofA]
        rw [← hsp, ← h14, ← h15, ← hbx]
        xsep hm
  | app a b =>
    rw [tag_app] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
        have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
        rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
      have hBase : Base dm dd x t := ⟨hE, h32, hhd, hacc, hstk', hal, hge, hd64⟩
      xcut (.memo (.app a b))
      · exact ⟨⟨by rw [hsp]; simp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hBase⟩, hdi, hv, trivial, htag0⟩
      · simp only [Mem0, GCells, PCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.ofA]
        rw [← hsp, ← h14, ← h15, ← hbx]
        xsep hm
  | lam a b =>
    rw [tag_lam] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
        have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
        rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
      have hBase : Base dm dd x t := ⟨hE, h32, hhd, hacc, hstk', hal, hge, hd64⟩
      xcut (.memo (.lam a b))
      · exact ⟨⟨by rw [hsp]; simp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hBase⟩, hdi, hv, trivial, htag0⟩
      · simp only [Mem0, GCells, PCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.ofA]
        rw [← hsp, ← h14, ← h15, ← hbx]
        xsep hm
  | forallE a b =>
    rw [tag_pi] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
        have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
        rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
      have hBase : Base dm dd x t := ⟨hE, h32, hhd, hacc, hstk', hal, hge, hd64⟩
      xcut (.memo (.forallE a b))
      · exact ⟨⟨by rw [hsp]; simp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hBase⟩, hdi, hv, trivial, htag0⟩
      · simp only [Mem0, GCells, PCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.ofA]
        rw [← hsp, ← h14, ← h15, ← hbx]
        xsep hm
  | letE a b c =>
    rw [tag_let] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
        have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
        rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
      have hBase : Base dm dd x t := ⟨hE, h32, hhd, hacc, hstk', hal, hge, hd64⟩
      xcut (.memo (.letE a b c))
      · exact ⟨⟨by rw [hsp]; simp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hBase⟩, hdi, hv, trivial, htag0⟩
      · simp only [Mem0, GCells, PCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.ofA]
        rw [← hsp, ← h14, ← h15, ← hbx]
        xsep hm
  | natLit nv =>
    rw [show ConLecheX86.Prove.Store.tagOf (.e (.natLit nv)) = 9 from rfl] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (Nat.le_of_lt hd64) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
          ⟨by
            rw [rapp_leaf x.names x.us 0 x.n hv trivial]
            simp only [Option.some.injEq, Prod.mk.injEq, and_true, BitVec.toNat_setWidth]
            simp only [hOf]; rw [hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))],
            hiok, hvok, hvacc, Grow2.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [PCells, StoreCells2, HotCells, WalkCells]
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm
  | strLit sl =>
    rw [show ConLecheX86.Prove.Store.tagOf (.e (.strLit sl)) = 10 from rfl] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        (Nat.le_of_lt hd64) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
          ⟨by
            rw [rapp_leaf x.names x.us 0 x.n hv trivial]
            simp only [Option.some.injEq, Prod.mk.injEq, and_true, BitVec.toNat_setWidth]
            simp only [hOf]; rw [hdi, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))],
            hiok, hvok, hvacc, Grow2.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [PCells, StoreCells2, HotCells, WalkCells]
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm
  | proj sn i e =>
    rw [tag_proj] at htag
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno htag | skip
      all_goals first | (xend; exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)) | skip
      have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
        have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
        rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
      have hBase : Base dm dd x t := ⟨hE, h32, hhd, hacc, hstk', hal, hge, hd64⟩
      xcut (.memo (.proj sn i e))
      · exact ⟨⟨by rw [hsp]; simp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hBase⟩, hdi, hv, trivial, htag0⟩
      · simp only [Mem0, GCells, PCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.GS.ofA]
        rw [← hsp, ← h14, ← h15, ← hbx]
        xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.Old.GoM
