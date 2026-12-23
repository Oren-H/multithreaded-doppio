import ConLecheX86.Hand.Prove.F1.PgTmplCode
import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR2C16TB
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.Prove.F1.PgJson
import ConLecheX86.Prove.F1.PgKeys
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLeche.Verify.Scan.Proof.Objects

import ConLecheX86.Hand.Prove.F1.PgTmplInJB
import ConLecheX86.Hand.Prove.F1.PgTmplInStrDefsB
import ConLecheX86.Hand.Prove.F1.PgTmplTailDefsB
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText parseNumber)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win win_cmp win_sub win_app)

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]
variable {V cap pre}

set_option maxHeartbeats 4000000 in
/-- **Part 3.** -/
theorem p3_tin : P3_tin V cap pre := by
  intro k hk room dc x R ra t T hlend hend hcall wi w16 w24 s hc I P a b c S ptr buf hI19 hP19 hS64 hbuf h0 ha6 hI hIs
    h1 h2 hab hP hPs h3 hq hbc hS hnl hstr hdx
  have hc' := hc
  obtain ⟨hfr, hzi, hfirst, hbx, h12, hbp⟩ := hc'
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩ := hfr'
  have hlacc : LAccC cap t.regs.r14.toBitVec (wiZ wi) := hzi.2.1.2.2.2.2
  have hwB : WrOK s.regs.rbp.toBitVec 96 := by rw [hbp, h14]; exact hlacc.1.sub 1280 96 (by omega)
  have h64 := room_tin hLA hnl
  have hrd0 : RdOK s.regs.rdx.toBitVec 2 := by rw [hdx]; exact hrL.sub c 2 (by omega)
  have hzs : ZImg V cap pre x t (wiS_tin wi 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr
      (BitVec.ofNat 64 S.utf8ByteSize) buf) := zimg_s_tin hzi hbuf
  have hzs1 : ZImg V cap pre x t (wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr
      (BitVec.ofNat 64 S.utf8ByteSize) buf) := zimg_s_tin hzi hbuf
  have hI64 : I < 2 ^ 64 := Nat.lt_trans hI19 (by decide)
  have hP64 : P < 2 ^ 64 := Nat.lt_trans hP19 (by decide)
  unfold G_tin rest3_tin
  tmem_tin (lr_wiS_tin wi 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize) buf)
  rw [xcap_wiS_tin]
  dsimp only [wiS_tin]
  refine wpS_rd_r3 (a := x.base) (L := x.L) c .W16 (addr := s.regs.rdx.toBitVec) (by xent)
    (by simp only [Width.bytes]; omega) hdx (fun r0 => ?_)
  xrun hk stops ["pg_line__end"]
  · xcut (.rz (wiS_tin wi 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize) buf)
      w16 w24)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩, hzs, hfirst, hbx, h12⟩
    · tmem_tin (lr_wiS_tin wi 0#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize)
        buf)
      rw [xcap_wiS_tin]
      dsimp only [wiS_tin]
      xsep hm
  · rename_i hcmp _
    have hw4 : Win (bytesU x.L) c [125, 125] :=
      win_cmp (w := .W16) (o := c) (n := 2) (by omega) rfl rfl hcmp (by decide)
    obtain ⟨hla, hnl2, hlt2, hsk1⟩ := tin_json_j hLA h0 ha6 hI hIs h1 h2 hab hP hPs h3 hq hbc hS hw4 hnl
    have hnl1 : 0x0A#8 ∉ x.L.take (c + 1) := nolf_le_tin (by omega) hnl2
    have hw1 : (BitVec.ofNat 64 I).toNat = I := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hI64
    have hw2 : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hP64
    have hw4' : (BitVec.ofNat 64 S.utf8ByteSize).toNat = S.utf8ByteSize := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hS64
    have hb7 : x.L[c + 1]? = some 0x7D#8 := win_byte_tin hw4 1 rfl
    have hrdlf : RdOK (s.regs.rdx.toBitVec + 2#64) 1 := by
      rw [hdx, addr_add_r3]; exact hrL.sub (c + 2) 1 (by omega)
    refine wpS_rd_r3 (a := x.base) (L := x.L) (c + 2) .W8 (addr := s.regs.rdx.toBitVec + 2#64) (by xent)
      (by simp only [Width.bytes]; omega) (by rw [hdx, addr_add_r3]) (fun r7 => ?_)
    xrun hk stops ["pg_line__end"]
    · refine exit_end (fun m hm => ?_)
      refine hlend ⟨c + 1, [("in", .num (I : Int)), ("str", .obj [("pre", .num (P : Int)), ("str", .str S)])],
          some (.in, I), .name (.str P S),
          wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize) buf, w16, w24⟩
        (c + 1) _
        ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩,
          ⟨hzs1.1, hzs1.2.1, tin_dec_j I P S, ⟨fun _ _ => hw1, fun h => by simp at h⟩, show c + 1 < x.L.length by omega, hnl1,
            hzs1.2.2⟩,
          ⟨rfl, hw2, hw4', hstr⟩, ?_⟩, hla, hsk1, Nat.le_refl _, by omega, hnl1, ?_⟩ ?_
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec ||| 1#32) = _
        rw [h12, hfirst]
        show BitVec.setWidth 64 (BitVec.setWidth 32 0#64 ||| 1#32) = BitVec.ofNat 64 (1 + 256 * 0)
        decide
      · show s.regs.rdx.toBitVec + 1#64 = _
        rw [hdx, addr_add_r3]
      · tmem_tin (lr_wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize)
          buf)
        rw [xcap_wiS_tin]
        dsimp only [wiS_tin]
        xsep hm
    ·
      rename_i hlf0
      have hstk' := hstk
      obtain ⟨hsr, hsw⟩ := hstk'
      rw [hsp] at hsr hsw
      xrun hk stops ["pg_line__end"]
      have hlf : x.L[c + 1 + 1]'(by omega) = 0x0A#8 := lf_of_cmp0 (o := c + 2) (by omega) (by omega) hlf0
      have hdone := done_tail V cap pre (x := x)
        (g := ⟨c + 1, [("in", .num (I : Int)), ("str", .obj [("pre", .num (P : Int)), ("str", .str S)])], some (.in, I), .name (.str P S), wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize) buf, w16, w24⟩)
        (c1 := c + 1) hla hsk1 hb7 hnl1 (by omega) hlf (tin_dec_j I P S)
        (show (1 : Nat) ≠ 0 by decide) (show (1 : Nat) = clsOf 1 by decide)
        (s16 := s.regs.rdx.toBitVec + 3#64) (by rw [hdx, addr_add_r3])
      refine wpS_mono (fun _ h => h) (fun a s' h => Runs.done (Or.inl h)) ?_
      refine wpS_conseq (M' := Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x (wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize) buf))
        (s.regs.rdx.toBitVec + 3#64) w24 s.regs.rsp.toBitVec)) (fun m hm => ?_) ?_
      · tmem_tin (lr_wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize)
          buf)
        rw [xcap_wiS_tin]
        dsimp only [wiS_tin]
        xsep hm
      · refine hcall ⟨c + 1, [("in", .num (I : Int)), ("str", .obj [("pre", .num (P : Int)), ("str", .str S)])], some (.in, I), .name (.str P S), wiS_tin wi 1#64 (BitVec.ofNat 64 I) (BitVec.ofNat 64 P) ptr (BitVec.ofNat 64 S.utf8ByteSize) buf, s.regs.rdx.toBitVec + 3#64, w24⟩ _ _
          ⟨⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hLA, hrL, hstk, hdc⟩,
            ⟨hzs1.1, hzs1.2.1, tin_dec_j I P S, ⟨fun _ _ => hw1, fun h => by simp at h⟩,
              show c + 1 < x.L.length by omega, hnl1, hzs1.2.2⟩,
            ⟨rfl, hw2, hw4', hstr⟩, ?r12⟩, hdone, rfl, by decide, hfirst, rfl, rfl, rfl⟩, rfl⟩
        case r12 =>
          show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec ||| 1#32) = _
          rw [h12, hfirst]
          show BitVec.setWidth 64 (BitVec.setWidth 32 0#64 ||| 1#32) = BitVec.ofNat 64 (1 + 256 * 0)
          decide

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
