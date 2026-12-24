import ConLecheX86.F2.Prove.F1.PsLines2MaskMem
import ConLecheX86.F2.Prove.F1.PsLines2CstCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join win_sub adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)

open ConLecheX86.F2.Prove.F1.Masks (NTab Covers NamesOf lmask)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem cr_cst {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (hgen : GenH lgMask room dc x R ra t j p q T) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) .cst := by
  obtain ⟨k', hk'⟩ := cn_rd_at hk
  xenter hk
  obtain ⟨hL, hj, hhead, hcnt⟩ := hpre
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hLlt := hLA.2.2.2
  have ho64 : off x.ls j + 64 ≤ x.L.length := by
    have := in_bytes hLA hj (Nat.zero_le _) (show 64 ≤ 64 by omega); omega
  have r8 := rd_cur2 (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (g := g0) (r := s.regs.rsp.toBitVec) hLA hj 8 .W64
    (by decide) (adr hbx 8)
  have k8 := rdok_cur2 hLA hj hrL 8 8 (by decide) (adr hbx 8)
  have r16 := rd_cur2 (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (g := g0) (r := s.regs.rsp.toBitVec) hLA hj 16 .W8
    (by decide) (adr hbx 16)
  have k16 := rdok_cur2 hLA hj hrL 16 1 (by decide) (adr hbx 16)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem] at r8 r16 ⊢
  xstep 4
  · exact exit_end fun m hm => hgen g0 _ (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hm
  rename_i c1
  xstep 2
  · exact exit_end fun m hm => hgen g0 _ (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hm
  rename_i c2
  have w0 : Win (bytesU x.L) (off x.ls j) (kConst.take 8) := by
    have e : kConst.take 8 = cstHead := by decide
    rw [e]; exact win_head hhead
  have w1 : Win (bytesU x.L) (off x.ls j + 8) ((kConst.drop 8).take 8) := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl c1 (by decide)
  have w2 : Win (bytesU x.L) (off x.ls j + 8 + 8) ((kConst.drop 8).drop 8) := win_cmp (w := .W8) (n := 1) (by omega) rfl rfl c2 (by decide)
  have wK : Pre x j 17 kConst := ⟨win_join kConst 8 (by decide) w0 (win_join _ 8 (by decide) w1 w2), rfl, by decide⟩
  have h6 := wK.le hLA hj
  have hb := in_bytes hLA hj h6 (show 8 ≤ 64 by omega)
  have hinv : LineInv (fldA x j 17).L := lineInv_in hLA hj h6
  have hrA : X86WP.RdOK (fldA x j 17).p (fldA x j 17).L.length := rd_sub hrL (by omega) hLlt
  have hdi : s.regs.rbx.toBitVec + 17#64 = (fldA x j 17).p := adr hbx 17
  have H : ReadH (.of "cn_rd") (fldA x j 17) (fun s => CsIn room dc x t j p q g0 s) (LoopMem dc x R ra t q g0)
      ((ccuts room dc x R ra t j p q g0).Tgt (fun st => Runs st.pc st.data T) 270) :=
    { fr := fun s s' h hf => h.fr hf
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := ccuts room dc x R ra t j p q g0) CCut.nval rfl
        ⟨h, wK, hN, hcnt⟩ hm (by show 260 < 270; decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g0 s h.1 hm)) }
  have hC := read_runs (.of "cn_rd") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
  xstep 2
  refine read_head (rest := []) (.of "cn_rd") (fldA x j 17) H hC
    ⟨LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, rfl⟩ hdi hinv hrA ?_
  intro s' hf hB hN
  xrun hk stops ["ps_lines__gen"]
  xcut .nval
  · exact ⟨hB, wK, hN, hcnt⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g0 s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

set_option maxHeartbeats 8000000 in
theorem cr_nval {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (hgen : GenH lgMask room dc x R ra t j p q T) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) .nval := by
  xenter hk
  obtain ⟨hI, wK0, hN0, hcnt⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, h10⟩ := hI
  have h14 := hL.1.2.2.1
  have hok := hL.1.2.2.2.2.2.2.2.2.2.1
  have hacc := hL.1.2.2.2.2.2.2.2.2.2.2.1
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hLlt := hLA.2.2.2
  obtain ⟨n1, v, sN, wK, -, hsN, hNA, hv19, hax, hdx⟩ := wK0.nat hLA hj hN0
  have hJ36 : 17 + n1 ≤ 36 := by have := numAt_len19 hNA hv19; omega
  generalize 17 + n1 = J at wK hdx hJ36
  have hroom := wK.room hLA hj
  have hsz := hok.1.nm.size
  have hle := hok.1.nm.le
  have hlen := hok.1.nm.len
  have hcap := hok.1.cap
  have hS := hacc.1.state
  rw [← h14] at hS
  have hNm := hacc.2.2.1.1
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W32
      (wordOfBytes .W32 ((x.L.drop (off x.ls j + J)).take Width.W32.bytes)) :=
    rd_at (off x.ls j + J) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx
  have k0 : RdOK s.regs.rdx.toBitVec 4 := RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  have r3 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + 3#64) .W32
      (wordOfBytes .W32 ((x.L.drop (off x.ls j + J + 3)).take Width.W32.bytes)) :=
    rd_at (off x.ls j + J + 3) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (adr hdx 3)
  have k3 : RdOK (s.regs.rdx.toBitVec + 3#64) 4 := RdOK.within hrL (by rw [adr hdx 3, off_toNat (by omega)]; omega)
  have r7 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + 7#64) .W64
      (win x.L (off x.ls j + J + 7)) :=
    rd_at (off x.ls j + J + 7) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (adr hdx 7)
  have k7 : RdOK (s.regs.rdx.toBitVec + 7#64) 8 := RdOK.within hrL (by rw [adr hdx 7, off_toNat (by omega)]; omega)
  have hlst := hst.lst
  have hlk : g0.kl.length = 1024 := hlst.lk
  have hlv : g0.vl.length = 2048 := hlst.lv
  have hlm : g0.ml.length = 1024 := hlst.lm
  have hsl := slot_lt (k := 10) (by decide) (win x.L (off x.ls j + J + 7))
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  generalize hw : win x.L (off x.ls j + J + 7) = w at r7 hsl ⊢
  have hI1 : ((11400714819323198485#64 * w) >>> 54).toNat = slot 10 w := slot10_toNat w
  have a1 : PLift (RdOK (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2359296#64) 8) := ⟨by
    rw [tab_adr hI1 8 2359296 (by omega) (by decide)]; exact rdTab_rd hwT _ 8 (by omega) (by omega)⟩
  have a2 : PLift (RdOK (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2392068#64) 4) := ⟨by
    rw [tab_adr hI1 8 2392068 (by omega) (by decide)]; exact rdTab_rd hwT _ 4 (by omega) (by omega)⟩
  have a3 : PLift (RdOK (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2392064#64) 4) := ⟨by
    rw [tab_adr hI1 8 2392064 (by omega) (by decide)]; exact rdTab_rd hwT _ 4 (by omega) (by omega)⟩
  have a4 : PLift (RdOK (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 4#64 + 3129344#64) 4) := ⟨by
    rw [tab_adr hI1 4 3129344 (by omega) (by decide)]; exact RdOK.of_wr (mkTab_wr hwT _ 4 (by omega) (by omega))⟩
  have b1 : PLift (X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2359296#64) .W64 (g0.kl.getD (slot 10 w) 0#64)) := ⟨
    rd64_place (a := t.regs.r14.toBitVec + 2359296#64) (by simp only [LoopMem, RdCells]; xent)
      (by rw [← h14]; exact tab_place hI1 8 2359296 2359296 _ (by omega) (by decide) (by omega)) (by omega)⟩
  have b2 : PLift (X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2392068#64) .W32 (g0.vl.getD (2 * slot 10 w + 1) 0#32)) := ⟨
    rd32_place (a := t.regs.r14.toBitVec + 2392064#64) (by simp only [LoopMem, RdCells]; xent)
      (by rw [← h14]; exact tab_place hI1 8 2392068 2392064 _ (by omega) (by decide) (by omega)) (by omega) (by omega)⟩
  have b3 : PLift (X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2392064#64) .W32 (g0.vl.getD (2 * slot 10 w) 0#32)) := ⟨
    rd32_place (a := t.regs.r14.toBitVec + 2392064#64) (by simp only [LoopMem, RdCells]; xent)
      (by rw [← h14]; exact tab_place hI1 8 2392064 2392064 _ (by omega) (by decide) (by omega)) (by omega) (by omega)⟩
  have b4 : PLift (X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 4#64 + 3129344#64) .W32 (g0.ml.getD (slot 10 w) 0#32)) := ⟨
    rd32_place (a := t.regs.r14.toBitVec + 3129344#64) (by simp only [LoopMem, RdCells, MkCells]; xent)
      (by rw [← h14]; exact tab_place hI1 4 3129344 3129344 _ (by omega) (by decide) (by omega)) (by omega) (by omega)⟩
  clear hwT
  simp only [LoopMem, PCells, IdCells] at r0 r3 r7 b1 b2 b3 b4 ⊢
  rw [← h14] at r0 r3 r7 b1 b2 b3 b4 ⊢
  xstep 3
  ·
    exact exit_end fun m hm => hgen g0 _ (CsIn.same hI0).1 (by simp only [LoopMem, PCells, IdCells]; rw [← h14]; exact hm)
  have hvn : v < p.names.size := by
    have h := (by assumption : s.regs.rax.toBitVec.ult (BitVec.ofNat 64 (toW q).ids.nn) = true)
    have h1 : (toW q).ids.nn = q.ids.nn := rfl
    rw [hax, h1] at h
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
    omega
  have hix : ((toW q).ids.nm.base + s.regs.rax.toBitVec * 4#64 - (toW q).ids.nm.base).toNat = 4 * v := by
    rw [X86WP.bv_add_sub_cancel_left, hax, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have kc : RdOK ((toW q).ids.nm.base + s.regs.rax.toBitVec * 4#64) 4 := (RdOK.of_wr hNm).within (by
    rw [show q.ids.nm.base = (toW q).ids.nm.base from rfl, hix]; omega)
  xstep 1
  refine wpS_rd2 (ConLecheX86.Prove.F1.PaConst.rd32_at (vs := (toW q).ids.nm.cells) (j := v) (by xent) hix
    (by show v < q.ids.nm.cells.length; omega)) (fun rc => ?_)
  xstep 3
  · exact exit_end fun m hm => hgen g0 _ (CsIn.same hI0).1 (by simp only [LoopMem, PCells, IdCells]; rw [← h14]; exact hm)
  rename_i c1
  clear rc
  xstep 2
  · exact exit_end fun m hm => hgen g0 _ (CsIn.same hI0).1 (by simp only [LoopMem, PCells, IdCells]; rw [← h14]; exact hm)
  rename_i c2
  have wU : Win (bytesU x.L) (off x.ls j + J) kUs := win_two32 (m := 7) kUs rfl (by decide) (by decide) (by omega) c1 c2 (by decide) (by decide)
  have g1 : Pre x j (J + 7) (cPre sN) := wK.add wU (by decide)
  have hJ : (cPre sN).length = J + 7 := g1.len
  xstep 5
  have b1' := b1.down
  have a1' := a1.down
  xstep 2
  ·
    clear b1 b1' b2 b3 b4 a1 a1' a2 a3 a4
    xcut (.miss (J + 7) sN v)
    · refine ⟨CsIn.same hI0, g1, hsN, hvn, adr hdx 7, rfl, ?_⟩
      show (11400714819323198485#64 * w) >>> 54 = _
      rw [show off x.ls j + (J + 7) = off x.ls j + J + 7 by omega, hw]
      apply BitVec.eq_of_toNat_eq
      rw [hI1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · simp only [LoopMem, PCells, IdCells]; rw [← h14]; exact hm
  · rename_i hkey
    clear b1 b1' a1 a1'
    have b2' := b2.down
    have a2' := a2.down
    xstep 2
    clear b2 b2' a2 a2'
    have b3' := b3.down
    have a3' := a3.down
    xstep 1
    clear b3 b3' a3 a3'
    have b4' := b4.down
    have a4' := a4.down
    xstep 1
    clear b4 b4' a4 a4'
    have hlook := hlst.look (t := w) (v := g0.vl.getD (2 * slot 10 w) 0#32) (n := g0.vl.getD (2 * slot 10 w + 1) 0#32) (m := g0.ml.getD (slot 10 w) 0#32)
    have hlm' : slot 10 w < g0.ml.length := by omega
    have hmk : g0.ml[slot 10 w]? = some (g0.ml.getD (slot 10 w) 0#32) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlm']; rfl
    generalize g0.ml.getD (slot 10 w) 0#32 = km at hlook hmk ⊢
    simp only [rdCells_mk, MkCells]
    xrun hk stops ["ps_lines__gen"]
    have hlk' : slot 10 w < g0.kl.length := by omega
    have hgood2 := hlook
      (by rw [List.getElem?_eq_getElem hlk']; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlk'] at hkey
          exact congrArg some hkey.symm)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl) hmk
    have hgood := hgood2.1
    have hcov := hgood2.2
    rw [← hw] at hgood
    obtain ⟨d, us, hd, hn, ⟨sU, hsU, hbU⟩, hus, hint⟩ := lgList_use (by omega) hgood
    have hdl : (bytesU ((x.L.drop (off x.ls j + J + 7)).take d)).length = d := by
      simp only [bytesU, List.length_map, List.length_take, List.length_drop]; omega
    have wL : Win (bytesU x.L) (off x.ls j + (J + 7)) (sU ++ [0x5D]) := by
      rw [← hbU]; exact ConLecheX86.Prove.F1.PsLines.win_lend (o := off x.ls j + J + 7) (by rw [List.length_drop]; omega)
    have hnlf : (10 : UInt8) ∉ sU ++ [0x5D] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨usText_no_lf hsU, by decide⟩
    have g2 := g1.add wL hnlf
    have hdl' : (sU ++ [0x5D]).length = d := by rw [← hbU]; exact hdl
    rw [hdl', ← List.append_assoc] at g2
    xcut (.hit (J + 7 + d) sN sU v us (g0.vl.getD (2 * slot 10 w) 0#32).toNat (g0.macc ||| km))
    · refine ⟨⟨LoopRegs.setAcc (CsIn.same hI0).1 _, hj, h10⟩, hcov.or_right _, g2, hsN, hvn, hsU, hus, ?_, ?_, rfl, ?_, hcnt, by omega⟩
      · rw [← hw]; exact hint
      · show s.regs.rdx.toBitVec + 7#64 + BitVec.setWidth 64 (g0.vl.getD (2 * slot 10 w + 1) 0#32) = _
        rw [hw] at hn
        rw [hn, adr hdx 7, show BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        congr 2; omega
      · show (BitVec.setWidth 64 (g0.vl.getD (2 * slot 10 w) 0#32)).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (g0.vl.getD (2 * slot 10 w) 0#32).isLt; omega)]
    · simp only [LoopMem, PCells, IdCells, rdCells_mk, MkCells, rdTs_acc]; rw [← h14]; xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2
