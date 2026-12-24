import ConLecheX86.F2.Prove.Walk.ClBackFront
import ConLecheX86.F2.Prove.Walk.CtxGnRunC
import ConLecheX86.F2.Prove.Walk.CtxGnCuts
import ConLecheX86.F2.Prove.Walk.CtxGnEnds
import ConLecheX86.F2.Prove.Walk.JmpTail
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link
open ConLecheX86.Hand.Kept.WkTab

namespace ConLecheX86.F2.Prove.Walk.CtxBack
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGn ConLecheX86.F2.Prove.Walk.ClBackCode ConLecheX86.F2.Prove.Walk.Wn

structure Fresh (st : Store) (d : Nat) (vs opened : List Handle) (c : NumSt) : Prop where
  num : NumOK c
  pos : 1 ≤ c.num
  old : c.old < c.num
  inv : Key.Second (ClQ d vs opened st c.num) c.wk
  first : Key.First (ClQ d vs opened st c.num) c.wn

theorem BackNum.fresh {st : Store} {d : Nat} {vs opened : List Handle} {c c' : NumSt} (hc : NumOK c) (h : BackNum c c') : Fresh st d vs opened c' := by
  obtain ⟨w, hw, -, ⟨hN, rfl⟩ | ⟨ht, rfl⟩⟩ := h
  · have h1 : NumOK ⟨c.num, c.old, c.wn, w⟩ := ⟨hc.num, hc.old, hc.len, hc.fresh, hw⟩
    have hs := Key.Memo.start (Q := ClQ d vs opened st (c.num + 1)) h1 hN fun k r hk => Key.Says.oldP (Nat.le_add_left 1 _) hN (Nat.lt_succ_self _) k r hk
    exact ⟨h1.next hN, Nat.succ_le_succ (Nat.zero_le _), Nat.lt_succ_of_le hc.old, hs.second, hs.first⟩
  · have hs := Key.Memo.cleared (c := ⟨c.num, c.old, c.wn, w⟩) (Q := ClQ d vs opened st 1) hw ht fun k r hk => Key.Says.oldP (Nat.le_refl 1) (by decide) Nat.zero_lt_one k r hk
    exact ⟨NumOK.cleared (c := ⟨c.num, c.old, c.wn, w⟩) hw ht, Nat.le_refl 1, Nat.zero_lt_one, hs.second, hs.first⟩

theorem BackNum.mark {c c' : NumSt} (h : BackNum c c') : c'.wk.mark = c.wk.mark ∨ c'.wk.mark = 3#64 := by
  obtain ⟨w, -, hm, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := h <;> exact hm

/-! ## The ghost values -/

variable {V : Tables2} {e : BitVec 32}

def toV (x : GnArgs (doorT V e)) : GnArgs V :=
  { st := x.st, img := x.img, vi := x.vi, d := x.d, vs := x.vs, ws := x.ws, wbase := x.wbase, gen := x.gen, lim := x.lim, b := x.b, bi := x.bi, low := x.low, cw := x.cw,
    opened := x.opened, lows := x.lows, pw := x.pw, c48 := x.c48 }

def again (x : GnArgs V) (ls : LS V) (c : NumSt) : GnArgs V :=
  { x with st := ls.st, img := ls.img, vi := ls.vi, ws := ls.ws, gen := ls.gen, c48 := ls.c48, pw := { ls.pw with left := ls.pw.first, nst := c, d := x.d, vs := x.vs } }

variable [XHost]

theorem Nest.toV {x : GnArgs (doorT V e)} {S : BitVec 64} {h c : Nat} (hn : Nest x.toCtxArgs S h c) : Nest (CtxBack.toV x).toCtxArgs S h c :=
  ⟨hn.bok, hn.ext, hn.grow, hn.dec, hn.low, hn.len, hn.rd, hn.places, hn.deep, hn.ctab, hn.cpl, hn.opn, hn.plc, hn.pacc, hn.wacc⟩

theorem Nest.again {x : GnArgs V} {S : BitVec 64} {h c : Nat} (hn : Nest x.toCtxArgs S h c) {ls : LS V} (hls : LS.OK x S ls) {c' : NumSt} (hf : Fresh ls.st x.d x.vs x.opened c') :
    Nest (CtxBack.again x ls c').toCtxArgs S h c :=
  ⟨hn.bok, hn.ext.trans hls.ext, hn.grow.comp hls.grow, hn.dec, hn.low, hn.len, hn.rd, hn.places, hn.deep, by
    show ConLecheX86.F2.Prove.Ctx.CtxTab x.b x.opened x.lows ls.pw.top x.cw
    rw [PW.topN hls.ptop]; exact hn.ctab, hn.cpl, hn.opn, ⟨hls.plc.tab, hf.num, hf.pos, hf.inv⟩, hn.pacc, hn.wacc⟩

theorem post_plain {top m dd : Nat} {x : GnArgs (doorT V e)} {t u : MachineData} {w : DoorW} (hsi : t.regs.rsi.toBitVec = 0#64) :
    ((gnC V top m dd).post (toV x) t u ∗ doorAt t.regs.r14.toBitVec w e) ⊢ (gnRunC (doorT V e) m dd).post x t u := by
  simp only [gnC, sepExists_sepConj_left]
  refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' =>
    Entails.sepExists_elim fun pw' => Entails.sepExists_elim fun c' => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun ⟨hrun, hok, hvok, hva, hgr, hlen, _, hst, hlive, hfix, hplc⟩ => ?_
  rw [hsi] at hrun
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right pw'
    (Entails.sepExists_right c' ?_))))))
  refine entails_trans ?_ (pure_intro ⟨hrun, hok, hvok, hva, hgr, hlen, hst, hlive, RunPw.of_fix hfix, hplc⟩)
  refine entails_trans (sepConj_mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (CxCells.bytes _ _ _ _ _ _ _ _)))) (sepConj_mono_left (door_in t.regs.r14.toBitVec w))) (Entails.of_eq ?_)
  show _ = StoreCells2 _ _ img' ∗ ((doorReg t.regs.r14.toBitVec ∗ ((t.regs.r14.toBitVec + 4020#64) ↦₃₂ e)) ∗ V.cells t.regs.r14.toBitVec vi') ∗ _ ∗ _
  ac_rfl

theorem post_again {m dd : Nat} {x : GnArgs (doorT V e)} {t q u : MachineData} {w : DoorW} {ls : LS V} {c c' : NumSt} (hls : LS.OK (toV x) t.regs.r14.toBitVec ls)
    (hb : ClBack x.d x.vs (hOf t) 0 x.st ls.st) (hc : c = ls.pw.nst) (hn : BackNum c c') (hdi : q.regs.rdi.toBitVec = t.regs.rdi.toBitVec) (hsi : q.regs.rsi.toBitVec = 0#64)
    (h14 : q.regs.r14 = t.regs.r14) (h15 : q.regs.r15 = t.regs.r15) :
    ((ctxGnOldC V m dd).post (again (toV x) ls c') q u ∗ doorAt t.regs.r14.toBitVec w e) ⊢ (gnRunC (doorT V e) m dd).post x t u := by
  subst hc
  simp only [gnC, sepExists_sepConj_left]
  refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' =>
    Entails.sepExists_elim fun pw' => Entails.sepExists_elim fun c1 => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun ⟨hrun, hok, hvok, hva, hgr, hlen, _, hst, hlive, hfix, hplc⟩ => ?_
  rw [hdi, hsi] at hrun
  rw [h14] at hva
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right pw'
    (Entails.sepExists_right c1 ?_))))))
  have hmk : pw'.nst.wk.mark = c'.wk.mark := PW.markN hfix
  refine entails_trans ?_ (pure_intro ⟨hb.done hrun, hok, hvok, hva, hls.grow.comp hgr, hlen, hst, fun k hk hne => (hls.live k hk hne).trans (hlive k hk hne),
    ⟨(show pw'.top = ls.pw.top from (PW.topN hfix :)).trans (show ls.pw.top = x.pw.top from PW.topN hls.ptop), by rw [hmk]; exact hn.mark.imp (fun h => h.trans (PW.markN hls.ptop)) id⟩, hplc⟩)
  rw [h14, h15]
  refine entails_trans (sepConj_mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (CxCells.bytes _ _ _ _ _ _ _ _)))) (sepConj_mono_left (door_in t.regs.r14.toBitVec w))) (Entails.of_eq ?_)
  show _ = StoreCells2 _ _ img' ∗ ((doorReg t.regs.r14.toBitVec ∗ ((t.regs.r14.toBitVec + 4020#64) ↦₃₂ e)) ∗ V.cells t.regs.r14.toBitVec vi') ∗ _ ∗ _
  ac_rfl

structure IsDoor (w : DoorW) (t : MachineData) : Prop where
  sp : w.sp = t.regs.rsp.toBitVec
  nd : BitVec.setWidth 64 w.nd = t.regs.rdi.toBitVec
  bx : w.bx = t.regs.rbx.toBitVec
  c12 : w.c12 = t.regs.r12.toBitVec
  bp : w.bp = t.regs.rbp.toBitVec

def Beside (x : GnArgs V) (ls : LS V) (ra : Int64) (t : MachineData) (R : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗ ((t.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 277872640#64) x.cw ∗
    ((t.regs.r14.toBitVec + 3672#64) ↦₆₄ ls.pw.top) ∗ ConLecheX86.F2.Prove.Ctx.PlaceFl t.regs.r14.toBitVec x.lim ls.pw.first ls.pw.left ls.pw.ser ls.pw.sers ls.pw.tab ∗
    ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ ls.c48)) ∗ R

def ncuts (dd : Nat) (x : GnArgs V) (ls : LS V) (R : SepProp) (ra : Int64) (t : MachineData) (w : DoorW) (e : BitVec 32) (c' : NumSt) : Cuts Unit where
  lab _ := "ctx_back__num"
  pre _ s := BkRegs t s ∧ s.regs.rsp.toBitVec = w.sp
  mem _ _ := Satisfies (memRegion (w.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells t.regs.r14.toBitVec c' ∗ (doorAt t.regs.r14.toBitVec w e ∗ Beside x ls ra t R)))
  meas _ _ := 0

set_option maxHeartbeats 4000000 in
theorem r_num {k : Nat} (hk : XInfixAt code_ctx_back k) {mk dd : Nat} (hdd : dd < 2 ^ 64) (hold : (ctxGnOldC V mk dd).Meets dd (Kraken.Labels.label! "ctx_gn_old")) (x : GnArgs (doorT V e)) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : (gnRunC (doorT V e) mk dd).args x t.noMem) (hacc : (gnRunC (doorT V e) mk dd).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hstk : StackOK dd t) (w : DoorW) (hw : IsDoor w t) (ls : LS V) (hls : LS.OK (toV x) t.regs.r14.toBitVec ls) (hb : ClBack x.d x.vs (hOf t) 0 x.st ls.st) (c' : NumSt) (hn : BackNum ls.pw.nst c') (i : Unit) :
    (ncuts dd (toV x) ls R ra t w e c').Region ((gnRunC (doorT V e) mk dd).Outcome dd x R ra t) i := by
  xenter hk
  obtain ⟨⟨h13, h14, h15, hdf, hkept⟩, hsp⟩ := hpre
  obtain ⟨⟨hok, hvok, h13v, hd32, ⟨hk32, hnest⟩, hh32, hhd, hc0, hcut, hlen, hnw, hgm, hst, hlim, hrsp⟩, hsi0, hG⟩ := id hargs
  obtain ⟨hsa, hva, hwA, hwN⟩ := id hacc
  simp only [MachineData.noMem] at h13v hnest hh32 hhd hcut hrsp hsa hva hsi0
  have hf : Fresh ls.st x.d x.vs x.opened c' := hn.fresh hls.plc.num
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  obtain ⟨v0, hv0⟩ := view_of_isSome hhd
  have hacc2 := StoreAcc2.of_grow hsa hls.grow
  have hdiN : t.regs.rdi.toBitVec.toNat = hOf t := rfl
  simp only [Beside, doorAt, doorWords, ConLecheX86.F2.Prove.Ctx.PlaceFl]
  rw [← h14, ← h15, ← hw.sp]
  generalize hNC : NumCells s.regs.r14.toBitVec c' = NC
  xrun hk stops ["ctx_gn_old"]
  refine exit_runs (fun m hm => ?_)
  refine Runs.mono ?_ (fun _ h => Or.inl h)
  refine jmp_tail (c := ctxGnOldC V mk dd) (C := gnRunC (doorT V e) mk dd) hold (y := again (toV x) ls c') (x := x) (F := doorAt t.regs.r14.toBitVec w e) (R := R) (ra := ra) (t := t)
    ?hsp ?hsv ?hkp ?hdf ?hal (Nat.le_of_lt hdd) ?hm ?hargs ?hacc ?hstk (fun u => ?hpost) (fun _ _ => trivial) (fun _ _ h => ?hends) (fun _ h => h)
  case hsp => exact UInt64.toBitVec_inj.mp (hsp.trans hw.sp)
  case hsv => exact ⟨UInt64.toBitVec_inj.mp hw.bx, UInt64.toBitVec_inj.mp hw.bp, UInt64.toBitVec_inj.mp hw.c12, h13, h14, h15⟩
  case hkp => exact hkept
  case hdf => exact hdf
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hsp, hw.sp]; exact hal
  case hm =>
    show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∗ V.cells s.regs.r14.toBitVec ls.vi ∗ CxCells s.regs.r14.toBitVec (toV x).lim ls.gen (toV x).wbase ls.ws (toV x).low (toV x).cw
        { ls.pw with left := ls.pw.first, nst := c', d := x.d, vs := x.vs } ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ ls.c48)) ∗ (doorAt t.regs.r14.toBitVec w e ∗ R))
    simp only [CxCells, PwCells, doorAt, doorWords, ConLecheX86.F2.Prove.Ctx.PlaceFl]
    rw [← h14, hsp, hNC]
    xsep hm
  case hargs =>
    show (gnC V absLim mk dd).args (again (toV x) ls c') _
    simp only [gnC, again, toV, MachineData.noMem]
    have hdi : (BitVec.setWidth 64 w.nd).toNat = hOf t := congrArg BitVec.toNat hw.nd
    refine ⟨hls.img, hls.vok, by rw [h13]; exact h13v, hd32, ⟨hk32, ?_⟩, ?_, ?_, by decide, ?_, hls.len, hnw, ⟨rfl, rfl, hf.first, fun h => absurd h (Nat.ne_of_lt hf.old)⟩, hls.stamps, hlim, ?_⟩
    · have h1 := Nest.again (Nest.toV hnest) hls hf
      rw [hsi0] at h1
      rw [h14, hw.nd]
      exact h1
    · rw [hdi]; exact hh32
    · rw [hdi]; exact isSome_ext hls.ext hhd
    · rw [hdi]; exact (fvCut_ext hls.ext hv0).trans hcut
    · rw [hsp, hw.sp]; exact hrsp
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∧ V.acc s.regs.r14.toBitVec ls.vi ∧ WrOK x.wbase (8 * aWords) ∧ WrOK (s.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords)
    rw [h14, h15]
    exact ⟨hacc2, hls.vacc, hwA, hwN⟩
  case hstk =>
    show StackAt dd s.regs.rsp.toBitVec
    rw [hsp, hw.sp]; exact hstk
  case hpost => exact post_again (t := t.noMem) hls hb rfl hn hw.nd rfl h14 h15
  case hends => exact GiveUpAt.trans h h14 h15 hkept

theorem back_meets {k : Nat} (hk : XInfixAt code_ctx_back k) (hclr : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) {mk dd : Nat} (hdd : dd < 2 ^ 64)
    (hold : (ctxGnOldC V mk dd).Meets dd (Kraken.Labels.label! "ctx_gn_old")) (x : GnArgs (doorT V e)) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (gnRunC (doorT V e) mk dd).args x t.noMem) (hacc : (gnRunC (doorT V e) mk dd).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK dd t) (w : DoorW)
    (hw : IsDoor w t) {st : MachineState} (hX : GnBack dd (toV x) (doorAt t.regs.r14.toBitVec w e ∗ R) ra t st) :
    Runs st.pc st.data ((gnRunC (doorT V e) mk dd).Outcome dd x R ra t) := by
  obtain ⟨hpc, h13, h14, h15, hdf, hkept, ls, hls, hb, hm⟩ := hX
  obtain ⟨⟨-, -, -, -, ⟨-, hnest⟩, -, -, -, -, -, -, -, -, ⟨-, -, h32⟩, -⟩, hsi0, hG⟩ := id hargs
  obtain ⟨hsa, -, -, hwN⟩ := id hacc
  have hb : ClBack x.d x.vs (hOf t) 0 x.st ls.st := by
    have h : ClBack x.d x.vs (hOf t) (cOf t) x.st ls.st := hb
    rwa [show cOf t = 0 from congrArg BitVec.toNat hsi0] at h
  rw [hpc]
  refine runs_trans (back_runs (t := t) (d := w) (e := e) (c := ls.pw.nst) (F := Beside (toV x) ls ra t R) hk hclr hsa.state hnest.wacc hwN hG hls.plc.num h32 hdd (by rw [hw.sp]; exact hal)
    (by rw [hw.sp]; exact hstk) ⟨h13, h14, h15, hdf, hkept⟩ ?_) (fun q hq => ?_)
  · refine Satisfies.mono (Entails.of_eq ?_) hm
    unfold BackMem LSCells Beside
    simp only [CxCells, PwCells]
    rw [hw.sp]
    show _ ∗ _ ∗ ((StoreCells2 _ _ ls.img ∗ V.cells _ ls.vi ∗ (LiftCells _ x.lim ls.gen x.wbase ls.ws ∗ ((t.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ _ ∗ _ ∗ _ ∗ _) ∗ _) ∗ _) = _
    ac_rfl
  · rcases hq with ⟨hg, hany⟩ | ⟨c', hn, hpc', hsp', g13, g14, g15, gdf, gk, hm'⟩
    · exact Runs.done (Or.inr ⟨hg, Satisfies.mono (by unfold Beside; xaf) hany⟩)
    · rw [hpc']
      exact (ncuts dd (toV x) ls R ra t w e c').runs_label (fun i => r_num hk hdd hold x R ra t hargs hacc hal hstk w hw ls hls hb c' hn i) () rfl ⟨⟨g13, g14, g15, gdf, gk⟩, hsp'⟩ hm'

end ConLecheX86.F2.Prove.Walk.CtxBack
