import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutRoom
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.KrFarX
open ConLecheX86.F2.Prove.Kept.PutRoom
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.XPut

/-- The cells of a call beside its reservation, with the area up to `r - 48`, `r` the entry's stack pointer. -/
def Cells48 (x : Args) (B S r : BitVec 64) (img' : StoreImg2) (t' : XImg) (l' : LImg) : SepProp :=
  fCells B S x.fx img' (r - 32#64) ∗ (XCells S t' ∗ TowerCell S x.e ∗ (LCells S l' ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))

/-- The reservation of 72 with the area up to `r - 72` is the reservation of 48 with the area up to `r - 48`. -/
theorem room48 {x : Args} {B S r : BitVec 64} {img' : StoreImg2} {X R : SepProp} (hl : x.fx.lo.toNat + 72 ≤ r.toNat) :
    (memRegion (r - 72#64) 72 ∗ ((fCells B S x.fx img' (r - 56#64) ∗ X) ∗ R)) = (memRegion (r - 48#64) 48 ∗ ((fCells B S x.fx img' (r - 32#64) ∗ X) ∗ R)) := by
  rw [region72, fCells_room hl]; ac_rfl

variable [XHost]

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_x_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        xPutNC.args x s ∧ xPutNC.acc x s ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 48 ∗
        (Cells48 x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.fx.img x.t x.l ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-! The slots of the towers' memos -/

omit [XHost] in
theorem xslot_lt {e : Bool} {f kk : Nat} (h : XImg.xslot e f = some kk) : kk < 6 :=
  XGet.XL.xslot_lt h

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

/-! The slot of a call -/

omit [XHost] in
theorem sl_lt {x : Args} {kk : Nat} (h : x.sl = some kk) : kk < 8 :=
  XGet.XL.slotN_lt h

omit [XHost] in
theorem xAfterN_clear {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : x.sl = some kk)
    (hn : nres img'.us x.h = false) : xAfterN x img' = x.t.putK kk x.h x.v := by
  simp only [xAfterN, hslot, hn, Bool.false_eq_true, ↓reduceIte]

omit [XHost] in
theorem xAfterN_set {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : x.sl = some kk)
    (hn : nres img'.us x.h = true) : xAfterN x img' = x.t := by
  simp only [xAfterN, hslot, hn, ↓reduceIte]

omit [XHost] in
theorem xAfterN_none {x : Args} {img' : StoreImg2} (hslot : x.sl = none) : xAfterN x img' = x.t := by
  simp only [xAfterN, hslot]

omit [XHost] in
theorem lAfterN_clear {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : x.sl = some kk)
    (hn : nres img'.us x.h = false) : lAfterN x img' = x.l := by
  simp only [lAfterN, hslot, hn, Bool.false_eq_true, false_and, ↓reduceIte]

omit [XHost] in
theorem lAfterN_out {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : x.sl = some kk)
    (hz : x.fx.ovl = 0#64) : lAfterN x img' = x.l := by
  simp only [lAfterN, hslot, hz, ne_eq, not_true_eq_false, and_false, ↓reduceIte]

omit [XHost] in
theorem lAfterN_lm {x : Args} {img' : StoreImg2} {kk : Nat} (hslot : x.sl = some kk)
    (hn : nres img'.us x.h = true) (hz : x.fx.ovl ≠ 0#64) : lAfterN x img' = x.l.put kk x.h x.q := by
  simp only [lAfterN, hslot, hn, ne_eq, hz, not_false_eq_true, and_self, ↓reduceIte]

omit [XHost] in
theorem lAfterN_none {x : Args} {img' : StoreImg2} (hslot : x.sl = none) : lAfterN x img' = x.l := by
  simp only [lAfterN, hslot]

/-- A return: what the contract's outcome asks, from the image after and the memory. -/
theorem xp_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : PostN x st' img')
    (hlo : x.fx.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      ((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
        (XCells t.regs.r14.toBitVec (xAfterN x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
          (LCells t.regs.r14.toBitVec (lAfterN x img') ∗ ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R)) :
    xPutNC.Outcome 72 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [← room48 hlo] at hm
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [xPutNC, MachineData.noMem]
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
  rw [show r - 48#64 + BitVec.ofNat 64 16 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e1
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e3
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e4
  rw [show (48 : Nat) = 16 + 32 from rfl, e1, show (32 : Nat) = 8 + 24 from rfl, e2,
    show (24 : Nat) = 8 + 16 from rfl, e3, show (16 : Nat) = 8 + 8 from rfl, e4]
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono
    (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

theorem find_exit {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) {ι : Type} {C : Cuts ι} {n : Nat} {x : Args} {R : SepProp}
    {ra : Int64} {t s0 : MachineData} {m : DataMem} {kk : Nat} {st' : Store} {img' : StoreImg2}
    (hslot : x.sl = some kk) (hsp : s0.regs.rsp = t.regs.rsp)
    (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hdf : s0.df = false) (hkept : Kept t s0)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (h9 : s0.regs.r9.toBitVec.toNat = kk)
    (hdx : s0.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.v) (hS : WrOK s0.regs.r14.toBitVec 4096) (hok : XOK x.t)
    (hM : WrOK x.t.mbase (8 * x.t.slots.length)) (hR : WrOK x.t.rbase (8 * x.t.recs.length))
    (hstk : StackOK 72 s0) (hal : Kraken.X64.Stack.EntryAligned s0) (hlo : x.fx.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat) (hpost : PostN x st' img') (hn : nres img'.us x.h = false)
    (hm : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (XCells s0.regs.r14.toBitVec x.t ∗
      (memRegion (s0.regs.rsp.toBitVec - 48#64) 48 ∗
        ((fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x.fx img' (s0.regs.rsp.toBitVec - 32#64) ∗
          (TowerCell s0.regs.r14.toBitVec x.e ∗ (LCells s0.regs.r14.toBitVec x.l ∗ ((s0.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R)))) :
    Runs (Kraken.Labels.label! "kr_x_put__find") { s0 with dmem := m } (C.Tgt (xPutNC.Outcome 72 x R ra t) n) := by
  have hlo' : x.fx.lo.toNat + 72 ≤ s0.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hlo
  have hm := SepProp.Satisfies.mono (X86WP.Heap.Entails.of_eq (show _ = (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s0.regs.rsp.toBitVec - 72#64) 72 ∗
      (XCells s0.regs.r14.toBitVec x.t ∗ ((fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x.fx img' (s0.regs.rsp.toBitVec - 56#64) ∗
        (TowerCell s0.regs.r14.toBitVec x.e ∗ (LCells s0.regs.r14.toBitVec x.l ∗ ((s0.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R)) from by
      rw [region72, fCells_room hlo']; ac_rfl)) hm
  refine runs_trans (find_runs hk hfar hok hdi hh h9 (sl_lt hslot) hdx hS hM hR hstk hal hdf hm) (fun st hst => ?_)
  obtain ⟨hpc, hrsp, hsv, hdf', hk', hm'⟩ := hst
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  rw [hpc]
  refine Runs.done (Or.inl (xp_ret (st' := st') (img' := img') (by rw [hrsp, hsp]) (hdf'.trans hdf)
    ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩ hpost hlo ?_))
  rw [xAfterN_clear hslot hn, lAfterN_clear hslot hn, ← hsp, ← h14, ← h15]
  refine SepProp.Satisfies.mono (X86WP.Heap.Entails.of_eq ?_) hm'
  rw [region72, fCells_room hlo']
  ac_rfl

/-- The cut table of the piece from `kr_x_put__guard`. -/
inductive GCut | guard

def gcuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (kk : Nat) : Cuts GCut where
  lab | .guard => "kr_x_put__guard"
  pre
    | .guard => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        xPutNC.args x s ∧ xPutNC.acc x s ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s ∧
        s.regs.r9.toBitVec.toNat = kk
  mem
    | .guard => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 48 ∗
        (Cells48 x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.fx.img x.t x.l ∗ R))
  meas
    | .guard => fun _ => 2 ^ 64

theorem r_guard {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) {kk : Nat} (hslot : x.sl = some kk) :
    (gcuts x R ra t kk).Region (xPutNC.Outcome 72 x R ra t) .guard := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨hacc, harea, hM, hR, hL⟩,
    hstk, hal, h9⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.fx.img.us.length) := hBw
  simp only [Cells48]
  simp only [fCells, StoreCells2, TowerCell]
  rw [← h14, ← h15, ← hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  have hh60 : s.regs.rdi.toBitVec.toNat < 2 ^ 60 := by lia
  have hh : x.h < 2 ^ 32 := by lia
  xrun hk stops ["kr_x_put__find"]
  ·
    have hg : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nres x.fx.img.us x.h = false := by
      have := guard_eq x.fx.img.us x.h; rw [hg] at this; simpa using this
    refine exit_runs (fun m hm => ?_)
    refine find_exit hk hfar (st' := x.fx.st) (img' := x.fx.img) hslot hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept hdi hh h9
      hdx hSw hxok hM hR hstk0 hal (hsp ▸ hlo) ?_ hn ?_
    · simp [PostN, hslot, hn]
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
        show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rw [e24]
    xcallHe hf with x.fx (frame := F)
    case hd => lia
    case hmem =>
      simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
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
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact area_join harea ⟨hsr, hsw⟩ hlo
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hret =>
      intro s' _
      simp only [freshC]
      refine Tail.wpS_open2 (fun st1 img1 hφ => ?_)
      obtain ⟨hfs, hok1, hfw, hrax⟩ := hφ
      have hlen1 : img1.us.length = x.fx.img.us.length := hfw.2.1
      have hB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hB
      have hBw1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hBw
      simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk stops ["kr_x_put__find"]
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hdi] at hg1
        have hn1 : nres img1.us x.h = false := by
          have := guard_eq img1.us x.h; rw [hg1] at this; simpa using this
        refine exit_runs (fun m hm => ?_)
        refine find_exit hk hfar (st' := st1) (img' := img1) hslot hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ rfl hkept hdi hh
          h9 hdx hSw hxok hM hR hstk0 hal (hsp ▸ hlo) ?_ hn1 ?_
        · simp only [PostN, hslot, hn, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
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
        have hk6 : kk < 8 := sl_lt hslot
        refine exit_runs (fun m hm => ?_)
        refine (hl.mono_room (d' := 72) (by decide) (by decide)).use (x := ⟨x.l, x.h, kk⟩)
          (R := (fCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx img1 (s.regs.rsp.toBitVec - 56#64) ∗
            (XCells s.regs.r14.toBitVec x.t ∗ TowerCell s.regs.r14.toBitVec x.e)) ∗ R) (ra := ra) ?_ ?_ ?_ ?_
          (fun st hst => Eventually.done _ (Or.inl ?_))
        · refine Tail.call_of_heap hal rfl (by decide) ?_
          have hlo' : x.fx.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := hlo
          show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗
            (LmPut.lmPutC.pre ⟨x.l, x.h, kk⟩ _ ∗ ((fCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx img1 (s.regs.rsp.toBitVec - 56#64) ∗
              (XCells s.regs.r14.toBitVec x.t ∗ TowerCell s.regs.r14.toBitVec x.e)) ∗ R))
          rw [region72, show ∀ A B C D E H : SepProp, (A ∗ (B ∗ C) ∗ (D ∗ ((E ∗ H) ∗ R))) = (A ∗ C ∗ (D ∗ (((B ∗ E) ∗ H) ∗ R))) from
            fun A B C D E H => by ac_rfl, ← fCells_room hlo']
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (frame48x _ s.regs.rdx.toBitVec s.regs.rdi.toBitVec s.regs.r9.toBitVec))) ?_
          simp only [LmPut.lmPutC_pre, MachineData.noMem, fCells, StoreCells2, TowerCell, sub32_16]
          xsep hm
        · refine ⟨hlok, ?_, ?_, show kk < 8 by lia⟩
          · exact (show s.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.h by rw [hdi]; exact Nat.mod_eq_of_lt hh)
          · exact (show s.regs.r9.toBitVec.toNat % 2 ^ 32 = kk by rw [h9]; exact Nat.mod_eq_of_lt (by lia))
        · exact ⟨hS, hL⟩
        · exact hstk0
        · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ _ => trivial)
            (fun _ _ h => h.elim)
          intro s''
          simp only [LmPut.lmPutC, xPutNC, MachineData.noMem]
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st1)
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img1)
          rw [xAfterN_set hslot hn1, lAfterN_lm hslot hn1 hov, ← hq, ← h14, ← h15, ← hsp]
          refine SepProp.entails_trans (X86WP.Heap.Entails.of_eq (by ac_rfl)) (SepProp.pure_intro ?_)
          simp only [PostN, hslot, hn, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hn1 : nres img1.us x.h = true := by simpa using hg1
        have hz : x.fx.ovl = 0#64 := by assumption
        xend
        refine xp_ret (st' := st1) (img' := img1) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
          ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (hsp ▸ hlo) ?_
        · simp only [PostN, hslot, hn, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
        · rw [xAfterN_set hslot hn1, lAfterN_out hslot hz]
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (frame48x _ s.regs.rdx.toBitVec s.regs.rdi.toBitVec s.regs.r9.toBitVec))) ?_
          rw [hsp, h14, h15] at hm
          simp only [fCells, StoreCells2, TowerCell, sub32_16]
          xsep hm

/-- The exit to `kr_x_put__guard`: the piece of the guard (`r_guard`). -/
theorem guard_exit {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) {ι : Type} {C : Cuts ι} {n : Nat} {x : Args} {R : SepProp} {ra : Int64} {t s0 : MachineData} {m : DataMem}
    {kk : Nat} (hslot : x.sl = some kk) (hpre : (gcuts x R ra t kk).pre .guard { s0 with dmem := m })
    (hm : (gcuts x R ra t kk).mem .guard { s0 with dmem := m } m) :
    Runs (Kraken.Labels.label! "kr_x_put__guard") { s0 with dmem := m } (C.Tgt (xPutNC.Outcome 72 x R ra t) n) :=
  Runs.mono ((gcuts x R ra t kk).runs_label (fun | .guard => r_guard hk hfar hf hl x R ra t hslot) .guard rfl hpre hm)
    (fun _ h => Or.inl h)

omit [XHost] in
theorem f_eq {r : BitVec 64} {f c : Nat} (hsi : r.toNat % 2 ^ 32 = f) (hc : c < 2 ^ 32)
    (h : BitVec.setWidth 32 r = BitVec.ofNat 32 c) : f = c := by
  rw [low32_of hsi] at h
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h'
  have : f < 2 ^ 32 := by lia
  lia

omit [XHost] in
theorem f_ne {r : BitVec 64} {f c : Nat} (hsi : r.toNat % 2 ^ 32 = f)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 c) = false) : f ≠ c := by
  intro hfc
  rw [low32_of hsi, hfc] at h
  simp at h

theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x")) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (xPutNC.Outcome 72 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨hacc, harea, hM, hR, hL⟩,
    hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  simp only [Cells48]
  simp only [TowerCell, fCells]
  rw [← h14, ← h15, ← hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hgm : ∀ {s0 : MachineData} {m : DataMem} {kk : Nat}, s0.regs.rsp = s.regs.rsp →
      m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 48 ∗
        (((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx.img ∗ ((s.regs.r14.toBitVec + 536#64) ↦₆₄ x.fx.ovl) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.fx.lit) ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.fx.lim) ∗ memRegion x.fx.lo ((s.regs.rsp.toBitVec - 48#64).toNat - x.fx.lo.toNat)) ∗
          (XCells s.regs.r14.toBitVec x.t ∗ ((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
            (LCells s.regs.r14.toBitVec x.l ∗ ((s.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R) →
      (gcuts x R ra t kk).mem .guard { s0 with dmem := m } m := by
    intro s0 m kk hr hm
    show m ⊨ _
    simp only [hr, Cells48, TowerCell, fCells, sub32_16]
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
    have hslot : x.sl = some 0 := by simp [Args.sl, XGet.slotN, XImg.xslot, he, hf0]
    refine exit_runs (fun m hm => guard_exit hk hfar hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hf1 : x.f = 1 := f_eq hsi (by decide) (by assumption)
    have hslot : x.sl = some 1 := by simp [Args.sl, XGet.slotN, XImg.xslot, he, hf1]
    refine exit_runs (fun m hm => guard_exit hk hfar hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hf0 : x.f ≠ 0 := f_ne hsi (c := 0) (by assumption)
    have hf1 : x.f ≠ 1 := f_ne hsi (c := 1) (by assumption)
    have hf4 : x.f ≠ 4 := f_ne hsi (c := 4) (by assumption)
    have hslot : x.sl = none := by simp [Args.sl, XGet.slotN, XImg.xslot, he, hf0, hf1, hf4]
    xend
    refine xp_ret (st' := x.fx.st) (img' := x.fx.img) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (hsp ▸ hlo) ?_
    · simp [PostN, hslot]
    · rw [xAfterN_none hslot, lAfterN_none hslot]
      rw [hsp, h14, h15] at hm
      simp only [TowerCell, fCells, sub32_16]
      xsep hm
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    have hf2 : x.f = 2 := f_eq hsi (by decide) (by assumption)
    have hslot : x.sl = some 2 := by simp [Args.sl, XGet.slotN, XImg.xslot, he, hf2]
    refine exit_runs (fun m hm => guard_exit hk hfar hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    have hf2 : x.f ≠ 2 := f_ne hsi (c := 2) (by assumption)
    have hf0 : x.f = 0 := f_eq hsi (by decide) (by assumption)
    have hslot : x.sl = some 3 := by simp [Args.sl, XGet.slotN, XImg.xslot, he, hf0]
    refine exit_runs (fun m hm => guard_exit hk hfar hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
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
    have hslot : x.sl = some 4 := by simp [Args.sl, XGet.slotN, XImg.xslot, he, hf3]
    refine exit_runs (fun m hm => guard_exit hk hfar hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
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
    have hslot : x.sl = some 5 := by simp [Args.sl, XGet.slotN, XImg.xslot, he, hf1]
    refine exit_runs (fun m hm => guard_exit hk hfar hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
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
    have hslot : x.sl = none := by simp [Args.sl, XGet.slotN, XImg.xslot, he, hf0, hf2, hf3, hf1]
    xend
    refine xp_ret (st' := x.fx.st) (img' := x.fx.img) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (hsp ▸ hlo) ?_
    · simp [PostN, hslot]
    · rw [xAfterN_none hslot, lAfterN_none hslot]
      rw [hsp, h14, h15] at hm
      simp only [TowerCell, fCells, sub32_16]
      xsep hm
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hf4 : x.f = 4 := f_eq hsi (by decide) (by assumption)
    have hov : x.fx.ovl = 0#64 := by assumption
    have hslot : x.sl = some 6 := by rw [Args.sl_want he hf4, if_pos hov]
    refine exit_runs (fun m hm => guard_exit hk hfar hf hl hslot ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hdi, hhh, hlen, hcap, hsi, hdx, hfok, hxok, hlok, hq, hlo⟩, ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hL⟩, hstk,
      hal, rfl⟩ (hgm rfl hm))
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hf4 : x.f = 4 := f_eq hsi (by decide) (by assumption)
    have hov : x.fx.ovl ≠ 0#64 := by
      intro h0
      have hz : (x.fx.ovl == 0#64) = false := by assumption
      rw [h0] at hz; exact absurd hz (by decide)
    have hslot : x.sl = none := by rw [Args.sl_want he hf4, if_neg hov]
    xend
    refine xp_ret (st' := x.fx.st) (img' := x.fx.img) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (hsp ▸ hlo) ?_
    · simp [PostN, hslot]
    · rw [xAfterN_none hslot, lAfterN_none hslot]
      rw [hsp, h14, h15] at hm
      simp only [TowerCell, fCells, sub32_16]
      xsep hm

theorem xPut_meets_code {k : Nat} (hk : XInfixAt code k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    xPutNC.Meets 72 (Kraken.Labels.label! "kr_x_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hlo : x.fx.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.2.2.2.2
  have hmem : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      (Cells48 x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.fx.img x.t x.l ∗ R) := by
    refine SepProp.Satisfies.mono (X86WP.Heap.Entails.of_eq ?_) hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 72#64) 72 ∗
      ((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 56#64) ∗ _) ∗ R) = _
    simp only [Cells48]
    rw [room48 hlo]
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hfar hf hl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩
    hmem

end ConLecheX86.F2.Prove.Kept.XPut
