import ConLecheX86.F2.Prove.F1.PsLinesPi
import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F1.PsLinesTwin
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesInline
import ConLecheX86.Hand.Prove.F1.PsLinesInlineSepT
import ConLecheX86.Hand.Prove.F1.PsLinesTwinOf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
variable {V : Tables2} {W : RestView} [XHost]

theorem r_appT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 V)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W) :
    (cutsT room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t) (.app j p q) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hhead⟩ := hpre
  have hidk := hL.idk
  have hend : ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs.EndH R t
      ((cutsT room dc x R ra t).Tgt ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t)
        ((cutsT room dc x R ra t).meas (.app j p q) s)) :=
    fun a st hg hm' => Runs.done (Or.inl (ps_endT rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hg hm'))
  have hgen : ConLecheX86.Hand.Prove.F1.PsLinesInlineDefs.GenH room dc x R ra t j p q
      ((cutsT room dc x R ra t).Tgt ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t)
        ((cutsT room dc x R ra t).meas (.app j p q) s)) :=
    fun s' hL' hm' => Runs.done (Or.inr ⟨.gen j p q, rfl, ⟨⟨hL'.toTwin hidk, hj⟩, hm'⟩,
      show 10 * (x.ls.length - j) + 6 < 10 * (x.ls.length - j) + 8 by omega⟩)
  exact ConLecheX86.Hand.Prove.F1.PsLinesInline.app_runs hk room dc hpf x R ra t j p q hgen hend
    (ConLecheX86.Hand.Prove.F1.PsLinesInlineSep.sep_runsT hk room dc hV hmk x R ra t j p q hidk hgen hend
      (fun c s' hp hm' hlt => Runs.done (Or.inr ⟨c, rfl, ⟨hp, hm'⟩, hlt⟩)) (fun _ h => Or.inl h))
    hL.toPlain hj hhead hm

set_option maxHeartbeats 4000000 in
theorem r_piT {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W) :
    (cutsT room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V W room).Outcome (dc + 64) x R ra t) (.pi j p q) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc⟩, hj,
    hD8⟩ := hpre
  have hL : LoopRegsT room dc x t j p q s :=
    ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hidk, hLA, hrL, hrN, hstk, hdc⟩
  have r6 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 6 .W32
    (by decide) (adr hbx 6)
  have k6 := rdok_cur hLA hj hrL 6 4 (by decide) (adr hbx 6)
  have r10 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 10 .W64
    (by decide) (adr hbx 10)
  have k10 := rdok_cur hLA hj hrL 10 8 (by decide) (adr hbx 10)
  have r18 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 18 .W64
    (by decide) (adr hbx 18)
  have k18 := rdok_cur hLA hj hrL 18 8 (by decide) (adr hbx 18)
  have r26 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 26 .W64
    (by decide) (adr hbx 26)
  have k26 := rdok_cur hLA hj hrL 26 8 (by decide) (adr hbx 26)
  have r34b := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 34 .W8
    (by decide) (adr hbx 34)
  have k34b := rdok_cur hLA hj hrL 34 1 (by decide) (adr hbx 34)
  have r34 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 34 .W32
    (by decide) (adr hbx 34)
  have k34 := rdok_cur hLA hj hrL 34 4 (by decide) (adr hbx 34)
  have r38 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 38 .W8
    (by decide) (adr hbx 38)
  have k38 := rdok_cur hLA hj hrL 38 1 (by decide) (adr hbx 38)
  have r37 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 37 .W32
    (by decide) (adr hbx 37)
  have k37 := rdok_cur hLA hj hrL 37 4 (by decide) (adr hbx 37)
  xrun hk
  all_goals first
    | (xcut (.gen j p q); exact ⟨hL, hj⟩; exact hm; omega)
    | skip
  ·
    rename_i h6 h10 h18 h26 _
    have hK := pi_head hLA hj hD8 h6 h10 h18
    xcut (.pbody j p q .default)
    · refine ⟨hL, hj, ?_, rfl⟩
      have w26 : ((D x j).drop 26).take 8 = [0x64, 0x65, 0x66, 0x61, 0x75, 0x6C, 0x74, 0x22] :=
        win_of (w := .W64) hLA hj (by decide) rfl (h26.trans (by decide))
      exact piPre_take (bi := .default) hK w26 (by decide) (by decide)
    · exact hm
    · omega
  ·
    rename_i h6 h10 h18 _ h26 h34
    have hK := pi_head hLA hj hD8 h6 h10 h18
    xcut (.pbody j p q .implicit)
    · refine ⟨hL, hj, ?_, rfl⟩
      have w26 : ((D x j).drop 26).take 8 = [0x69, 0x6D, 0x70, 0x6C, 0x69, 0x63, 0x69, 0x74] :=
        win_of (w := .W64) hLA hj (by decide) rfl (h26.trans (by decide))
      have w34 : ((D x j).drop 34).take 1 = [0x22] :=
        win_of (w := .W8) hLA hj (by decide) rfl (h34.trans (by decide))
      exact piPre_take (bi := .implicit) hK (win_snoc w26 w34) (by decide) (by decide)
    · exact hm
    · omega
  ·
    rename_i h6 h10 h18 _ _ h26 h34 h38
    have hK := pi_head hLA hj hD8 h6 h10 h18
    xcut (.pbody j p q .instImplicit)
    · refine ⟨hL, hj, ?_, rfl⟩
      have w26 : ((D x j).drop 26).take 8 = [0x69, 0x6E, 0x73, 0x74, 0x49, 0x6D, 0x70, 0x6C] :=
        win_of (w := .W64) hLA hj (by decide) rfl (h26.trans (by decide))
      have w34 : ((D x j).drop 34).take 4 = [0x69, 0x63, 0x69, 0x74] :=
        win_of (w := .W32) hLA hj (by decide) rfl (h34.trans (by decide))
      have w38 : ((D x j).drop 38).take 1 = [0x22] :=
        win_of (w := .W8) hLA hj (by decide) rfl (h38.trans (by decide))
      exact piPre_take (bi := .instImplicit) hK (win_snoc (win_snoc w26 w34) w38) (by decide) (by decide)
    · exact hm
    · omega
  ·
    rename_i h6 h10 h18 _ _ _ h26 h34 h37
    have hK := pi_head hLA hj hD8 h6 h10 h18
    xcut (.pbody j p q .strictImplicit)
    · refine ⟨hL, hj, ?_, rfl⟩
      have w26 : ((D x j).drop 26).take 8 = [0x73, 0x74, 0x72, 0x69, 0x63, 0x74, 0x49, 0x6D] :=
        win_of (w := .W64) hLA hj (by decide) rfl (h26.trans (by decide))
      have w34 : ((D x j).drop 34).take 4 = [0x70, 0x6C, 0x69, 0x63] :=
        win_of (w := .W32) hLA hj (by decide) rfl (h34.trans (by decide))
      have w37 : ((D x j).drop 37).take 4 = [0x63, 0x69, 0x74, 0x22] :=
        win_of (w := .W32) hLA hj (by decide) rfl (h37.trans (by decide))
      have w38 : ((D x j).drop (37 + 1)).take (4 - 1) = [0x69, 0x74, 0x22] := win_tail (d := 1) w37
      exact piPre_take (bi := .strictImplicit) hK (win_snoc (win_snoc w26 w34) w38) (by decide) (by decide)
    · exact hm
    · omega

end ConLecheX86.F2.Prove.F1.PsLines
