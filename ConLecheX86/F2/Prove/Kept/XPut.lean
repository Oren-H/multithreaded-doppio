import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.XPut

variable [XHost]

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_x_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        xPutC.args x s ∧ xPutC.acc x s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (xPutC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
theorem xslot_lt {e : Bool} {f kk : Nat} (h : XImg.xslot e f = some kk) : kk < 6 :=
  XGet.XL.xslot_lt h

omit [XHost] in
theorem xAfter_clear {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : XImg.xslot x.e x.f = some kk)
    (hn : nres img'.us x.h = false) : xAfter x img' = x.t.putK kk x.h x.v := by
  simp only [xAfter, hslot, hn, Bool.false_eq_true, ↓reduceIte]

omit [XHost] in
theorem xAfter_set {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : XImg.xslot x.e x.f = some kk)
    (hn : nres img'.us x.h = true) : xAfter x img' = x.t := by
  simp only [xAfter, hslot, hn, ↓reduceIte]

omit [XHost] in
theorem xAfter_none {x : Args} {img' : StoreImg2} (hslot : XImg.xslot x.e x.f = none) : xAfter x img' = x.t := by
  simp only [xAfter, hslot]

omit [XHost] in
theorem lAfter_clear {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : XImg.xslot x.e x.f = some kk)
    (hn : nres img'.us x.h = false) : lAfter x img' = x.l := by
  simp only [lAfter, hslot, hn, Bool.false_eq_true, false_and, ↓reduceIte]

omit [XHost] in
theorem lAfter_out {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : XImg.xslot x.e x.f = some kk)
    (hz : x.fx.ovl = 0#64) : lAfter x img' = x.l := by
  simp only [lAfter, hslot, hz, ne_eq, not_true_eq_false, and_false, ↓reduceIte]

omit [XHost] in
theorem lAfter_lm {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : XImg.xslot x.e x.f = some kk)
    (hn : nres img'.us x.h = true) (hz : x.fx.ovl ≠ 0#64) : lAfter x img' = x.l.put kk x.h x.q := by
  simp only [lAfter, hslot, hn, ne_eq, hz, not_false_eq_true, and_self, ↓reduceIte]

omit [XHost] in
theorem lAfter_none {x : Args} {img' : StoreImg2} (hslot : XImg.xslot x.e x.f = none) : lAfter x img' = x.l := by
  simp only [lAfter, hslot]

/-- A return: what the contract's outcome asks, from the image after and the memory. -/
theorem xp_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : Post x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      ((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
        (XCells t.regs.r14.toBitVec (xAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
          (LCells t.regs.r14.toBitVec (lAfter x img') ∗ ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R)) :
    xPutC.Outcome 48 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [xPutC, MachineData.noMem]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
  exact SepProp.pure_intro hpost

set_option maxHeartbeats 2000000 in
omit [XHost] in
/-- The five pieces below the return cell at the return of the fresh path (the 16 bytes under `kr_fresh`'s frame,
its return cell, the three saved words) are the reservation of 48 bytes. -/
theorem frame48x (r a b c : BitVec 64) :
    (memRegion (r - 48#64) 16 ∗ memRegion (r - 32#64) 8 ∗ ((r - 24#64) ↦₆₄ c) ∗ ((r - 16#64) ↦₆₄ a) ∗
      ((r - 8#64) ↦₆₄ b)) ⊢ memRegion (r - 48#64) 48 := by
  have e1 := memRegion_split (r - 48#64) 16 32 (by decide)
  have e2 := memRegion_split (r - 32#64) 8 24 (by decide)
  have e3 := memRegion_split (r - 24#64) 8 16 (by decide)
  have e4 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 48#64 + BitVec.ofNat 64 16 = r - 32#64 by bv_omega] at e1
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega] at e2
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega] at e3
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at e4
  rw [show (48 : Nat) = 16 + 32 from rfl, e1, show (32 : Nat) = 8 + 24 from rfl, e2,
    show (24 : Nat) = 8 + 16 from rfl, e3, show (16 : Nat) = 8 + 8 from rfl, e4]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono
    (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

theorem find_exit {k : Nat} (hk : XInfixAt code k) {ι : Type} {C : Cuts ι} {n : Nat} {x : Args} {R : SepProp}
    {ra : Int64} {t s0 : MachineData} {m : DataMem} {kk : Nat} {st' : Store} {img' : StoreImg2}
    (hslot : XImg.xslot x.e x.f = some kk) (hsp : s0.regs.rsp = t.regs.rsp)
    (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hdf : s0.df = false) (hkept : Kept t s0)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (h9 : s0.regs.r9.toBitVec.toNat = kk)
    (hdx : s0.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.v) (hS : WrOK s0.regs.r14.toBitVec 4096) (hok : XOK x.t)
    (hM : WrOK x.t.mbase (8 * x.t.slots.length)) (hR : WrOK x.t.rbase (8 * x.t.recs.length))
    (hrs : RdOK s0.regs.rsp.toBitVec 8) (hpost : Post x st' img') (hn : nres img'.us x.h = false)
    (hm : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (XCells s0.regs.r14.toBitVec x.t ∗
      (memRegion (s0.regs.rsp.toBitVec - 48#64) 48 ∗
        ((fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x.fx img' (s0.regs.rsp.toBitVec - 32#64) ∗
          (TowerCell s0.regs.r14.toBitVec x.e ∗ (LCells s0.regs.r14.toBitVec x.l ∗ ((s0.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R)))) :
    Runs (Kraken.Labels.label! "kr_x_put__find") { s0 with dmem := m } (C.Tgt (xPutC.Outcome 48 x R ra t) n) := by
  refine runs_trans (find_runs hk hok hdi hh h9 (xslot_lt hslot) hdx hS hM hR hrs hm) (fun st hst => ?_)
  obtain ⟨hpc, hrsp, hsv, hdf', hk', hm'⟩ := hst
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  rw [hpc]
  refine Runs.done (Or.inl (xp_ret (st' := st') (img' := img') (by rw [hrsp, hsp]) (hdf'.trans hdf)
    ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩ hpost ?_))
  rw [xAfter_clear hslot hn, lAfter_clear hslot hn, ← hsp, ← h14, ← h15]
  refine SepProp.Satisfies.mono (X86WP.Heap.Entails.of_eq ?_) hm'
  ac_rfl

/-- The cut table of the piece from `kr_x_put__guard`. -/
inductive GCut | guard

def gcuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (kk : Nat) : Cuts GCut where
  lab | .guard => "kr_x_put__guard"
  pre
    | .guard => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        xPutC.args x s ∧ xPutC.acc x s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s ∧
        s.regs.r9.toBitVec.toNat = kk
  mem
    | .guard => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (xPutC.pre x t.noMem ∗ R))
  meas
    | .guard => fun _ => 2 ^ 64

theorem r_guard {k : Nat} (hk : XInfixAt code k) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) {kk : Nat} (hslot : XImg.xslot x.e x.f = some kk) :
    (gcuts x R ra t kk).Region (xPutC.Outcome 48 x R ra t) .guard := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq⟩, ⟨hacc, harea, hM, hR, hL⟩,
    hstk, hal, h9⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.fx.img.us.length) := RdOK.of_wr hBw
  rw [xPutC_pre]
  simp only [fCells, StoreCells2, TowerCell]
  rw [← h14, ← h15, ← hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  have hh60 : s.regs.rdi.toBitVec.toNat < 2 ^ 60 := by omega
  have hh : x.h < 2 ^ 32 := by omega
  xrun hk stops ["kr_x_put__find"]
  ·
    have hg : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nres x.fx.img.us x.h = false := by
      have := guard_eq x.fx.img.us x.h; rw [hg] at this; simpa using this
    refine exit_runs (fun m hm => ?_)
    refine find_exit hk (st' := x.fx.st) (img' := x.fx.img) hslot hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept hdi hh h9
      hdx hSw hxok hM hR hrs ?_ hn ?_
    · simp [Post, hslot, hn]
    · simp only [fCells, StoreCells2, TowerCell, sub32_16]
      xsep hm
  ·
    have hg : ((x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
        == 0#32) = false := by assumption
    rw [hdi, guard_eq] at hg
    have hn : nres x.fx.img.us x.h = true := by simpa using hg
    have e24 : memRegion (s.regs.rsp.toBitVec - 48#64) 24 = memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 8 := by
      rw [show (24 : Nat) = 16 + 8 from rfl, memRegion_split _ 16 8 (by decide),
        show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    rw [e24]
    xcallHe hf with x.fx (frame := F)
    case hd => omega
    case hmem =>
      simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
      have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
      rw [e1, e2]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs =>
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfok
      exact ⟨f1, hdi.trans hhh.symm, f2, f3, f4, f5, f6, f7⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hg', h14', h15', hdf', hk'⟩ := hends
      have hk2 : Kept t.noMem s'.noMem :=
        ⟨hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩
      repeat (first
        | exact Runs.done (Or.inl (Or.inr ⟨⟨hg', h14'.trans h14, h15'.trans h15, hdf', hk2⟩, hm'⟩))
        | replace hm' := Tail.any_absorb hm')
    case hacc =>
      refine ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, ?_⟩
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
      exact harea
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> bv_omega
    case hret =>
      intro s' _
      simp only [freshC]
      refine Tail.wpS_open2 (fun st1 img1 hφ => ?_)
      obtain ⟨hfs, hok1, hfw, hrax⟩ := hφ
      have hlen1 : img1.us.length = x.fx.img.us.length := hfw.2.1
      have hB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hB
      have hBw1 : WrOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hBw
      simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk stops ["kr_x_put__find"]
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hdi] at hg1
        have hn1 : nres img1.us x.h = false := by
          have := guard_eq img1.us x.h; rw [hg1] at this; simpa using this
        refine exit_runs (fun m hm => ?_)
        refine find_exit hk (st' := st1) (img' := img1) hslot hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ rfl hkept hdi hh
          h9 hdx hSw hxok hM hR hrs ?_ hn1 ?_
        · simp only [Post, hslot, hn, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
        · refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_left (frame48x _ s.regs.rdx.toBitVec s.regs.rdi.toBitVec s.regs.r9.toBitVec)))) ?_
          simp only [fCells, StoreCells2, TowerCell, sub32_16]
          xsep hm
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hn1 : nres img1.us x.h = true := by simpa using hg1
        have hov : x.fx.ovl ≠ 0#64 := by
          intro h0
          have hz : (x.fx.ovl == 0#64) = false := by assumption
          rw [h0] at hz; exact absurd hz (by decide)
        have hk6 : kk < 6 := xslot_lt hslot
        refine exit_runs (fun m hm => ?_)
        refine hl.use (x := ⟨x.l, x.h, kk⟩)
          (R := (fCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx img1 (s.regs.rsp.toBitVec - 32#64) ∗
            (XCells s.regs.r14.toBitVec x.t ∗ TowerCell s.regs.r14.toBitVec x.e)) ∗ R) (ra := ra) ?_ ?_ ?_ ?_
          (fun st hst => Eventually.done _ (Or.inl ?_))
        · refine Tail.call_of_heap hal rfl (by decide) ?_
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (frame48x _ s.regs.rdx.toBitVec s.regs.rdi.toBitVec s.regs.r9.toBitVec))) ?_
          simp only [LmPut.lmPutC_pre, MachineData.noMem, fCells, StoreCells2, TowerCell, sub32_16]
          xsep hm
        · refine ⟨hlok, ?_, ?_, show kk < 8 by omega⟩
          · exact (show s.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.h by rw [hdi]; exact Nat.mod_eq_of_lt hh)
          · exact (show s.regs.r9.toBitVec.toNat % 2 ^ 32 = kk by rw [h9]; exact Nat.mod_eq_of_lt (by omega))
        · exact ⟨hS, hL⟩
        · exact hstk0
        · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ _ => trivial)
            (fun _ _ h => h.elim)
          intro s''
          simp only [LmPut.lmPutC, xPutC, MachineData.noMem]
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st1)
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img1)
          rw [xAfter_set hslot hn1, lAfter_lm hslot hn1 hov, ← hq, ← h14, ← h15, ← hsp]
          refine SepProp.entails_trans (X86WP.Heap.Entails.of_eq (by ac_rfl)) (SepProp.pure_intro ?_)
          simp only [Post, hslot, hn, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hn1 : nres img1.us x.h = true := by simpa using hg1
        have hz : x.fx.ovl = 0#64 := by assumption
        xend
        refine xp_ret (st' := st1) (img' := img1) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
          ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
        · simp only [Post, hslot, hn, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
        · rw [xAfter_set hslot hn1, lAfter_out hslot hz]
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (frame48x _ s.regs.rdx.toBitVec s.regs.rdi.toBitVec s.regs.r9.toBitVec))) ?_
          rw [hsp, h14, h15] at hm
          simp only [fCells, StoreCells2, TowerCell, sub32_16]
          xsep hm

/-- The exit to `kr_x_put__guard`: the piece of the guard (`r_guard`). -/
theorem guard_exit {k : Nat} (hk : XInfixAt code k) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) {ι : Type} {C : Cuts ι} {n : Nat} {x : Args} {R : SepProp} {ra : Int64} {t s0 : MachineData} {m : DataMem}
    {kk : Nat} (hslot : XImg.xslot x.e x.f = some kk) (hpre : (gcuts x R ra t kk).pre .guard { s0 with dmem := m })
    (hm : (gcuts x R ra t kk).mem .guard { s0 with dmem := m } m) :
    Runs (Kraken.Labels.label! "kr_x_put__guard") { s0 with dmem := m } (C.Tgt (xPutC.Outcome 48 x R ra t) n) :=
  Runs.mono ((gcuts x R ra t kk).runs_label (fun | .guard => r_guard hk hf hl x R ra t hslot) .guard rfl hpre hm)
    (fun _ h => Or.inl h)

omit [XHost] in
theorem f_eq {r : BitVec 64} {f c : Nat} (hsi : r.toNat % 2 ^ 32 = f) (hc : c < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 c) : f = c := by
  rw [low32_of hsi] at h
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h'
  have : f < 2 ^ 32 := by omega
  omega

omit [XHost] in
theorem f_ne {r : BitVec 64} {f c : Nat} (hsi : r.toNat % 2 ^ 32 = f)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 c) = false) : f ≠ c := by
  intro hfc
  rw [low32_of hsi, hfc] at h
  simp at h

theorem r_entry {k : Nat} (hk : XInfixAt code k) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (xPutC.Outcome 48 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq⟩, ⟨hacc, harea, hM, hR, hL⟩,
    hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  rw [xPutC_pre]
  simp only [TowerCell]
  rw [← h14, ← h15, ← hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hgm : ∀ {s0 : MachineData} {m : DataMem} {kk : Nat}, s0.regs.rsp = s.regs.rsp →
      m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 48 ∗
        ((fCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx x.fx.img (s.regs.rsp.toBitVec - 32#64) ∗
          (XCells s.regs.r14.toBitVec x.t ∗ ((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
            (LCells s.regs.r14.toBitVec x.l ∗ ((s.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R) →
      (gcuts x R ra t kk).mem .guard { s0 with dmem := m } m := by
    intro s0 m kk hr hm
    show m ⊨ _
    simp only [hr, xPutC_pre, MachineData.noMem, TowerCell]
    rw [← h14, ← h15, ← hsp]
    exact hm
  xrun hk stops ["kr_x_put__guard"]
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hf0 : x.f = 0 := f_eq hsi (by decide) (by assumption)
    have hslot : XImg.xslot x.e x.f = some 0 := by rw [he, hf0]; rfl
    refine exit_runs (fun m hm => guard_exit hk hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hf1 : x.f = 1 := f_eq hsi (by decide) (by assumption)
    have hslot : XImg.xslot x.e x.f = some 1 := by rw [he, hf1]; rfl
    refine exit_runs (fun m hm => guard_exit hk hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hf0 : x.f ≠ 0 := f_ne hsi (c := 0) (by assumption)
    have hf1 : x.f ≠ 1 := f_ne hsi (c := 1) (by assumption)
    have hslot : XImg.xslot x.e x.f = none := by simp [XImg.xslot, he, hf0, hf1]
    xend
    refine xp_ret (st' := x.fx.st) (img' := x.fx.img) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · simp [Post, hslot]
    · rw [xAfter_none hslot, lAfter_none hslot]
      rw [hsp, h14, h15] at hm
      simp only [TowerCell]
      xsep hm
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    have hf2 : x.f = 2 := f_eq hsi (by decide) (by assumption)
    have hslot : XImg.xslot x.e x.f = some 2 := by rw [he, hf2]; rfl
    refine exit_runs (fun m hm => guard_exit hk hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    have hf2 : x.f ≠ 2 := f_ne hsi (c := 2) (by assumption)
    have hf0 : x.f = 0 := f_eq hsi (by decide) (by assumption)
    have hslot : XImg.xslot x.e x.f = some 3 := by rw [he, hf0]; rfl
    refine exit_runs (fun m hm => guard_exit hk hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    have hf2 : x.f ≠ 2 := f_ne hsi (c := 2) (by assumption)
    have hf0 : x.f ≠ 0 := f_ne hsi (c := 0) (by assumption)
    have hf3 : x.f = 3 := f_eq hsi (by decide) (by assumption)
    have hslot : XImg.xslot x.e x.f = some 4 := by rw [he, hf3]; rfl
    refine exit_runs (fun m hm => guard_exit hk hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    have hf0 : x.f ≠ 0 := f_ne hsi (c := 0) (by assumption)
    have hf2 : x.f ≠ 2 := f_ne hsi (c := 2) (by assumption)
    have hf3 : x.f ≠ 3 := f_ne hsi (c := 3) (by assumption)
    have hf1 : x.f = 1 := f_eq hsi (by decide) (by assumption)
    have hslot : XImg.xslot x.e x.f = some 5 := by rw [he, hf1]; rfl
    refine exit_runs (fun m hm => guard_exit hk hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    have hf0 : x.f ≠ 0 := f_ne hsi (c := 0) (by assumption)
    have hf2 : x.f ≠ 2 := f_ne hsi (c := 2) (by assumption)
    have hf3 : x.f ≠ 3 := f_ne hsi (c := 3) (by assumption)
    have hf1 : x.f ≠ 1 := f_ne hsi (c := 1) (by assumption)
    have hslot : XImg.xslot x.e x.f = none := by simp [XImg.xslot, he, hf0, hf2, hf3, hf1]
    xend
    refine xp_ret (st' := x.fx.st) (img' := x.fx.img) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · simp [Post, hslot]
    · rw [xAfter_none hslot, lAfter_none hslot]
      rw [hsp, h14, h15] at hm
      simp only [TowerCell]
      xsep hm

theorem xPut_meets_code {k : Nat} (hk : XInfixAt code k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    xPutC.Meets 48 (Kraken.Labels.label! "kr_x_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hf hl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩
    hmem

theorem kr_x_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.kr_x_put k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    xPutC.Meets 48 (Kraken.Labels.label! "kr_x_put") :=
  xPut_meets_code (code_eq_text ▸ hk) hf hl

end ConLecheX86.F2.Prove.Kept.XPut
