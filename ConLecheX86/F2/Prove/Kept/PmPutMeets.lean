import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.Prove.Kept.Tail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.F2.Prove.Kept.FreshUse (FStep FreshNext)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.PmPut

variable [XHost]

omit [XHost] in
/-- The PAIR after, when both bits are clear in the image after: the write. -/
theorem pAfter_clear {x : Args} {img' : StoreImg2} (ha : nres img'.us x.a = false) (hb : nres img'.us x.b = false) :
    pAfter x img' = x.p.put x.e x.a x.b x.r := by
  simp only [pAfter, ha, hb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

omit [XHost] in
/-- The PAIR after, when a key's bit is set in the image after. -/
theorem pAfter_set {x : Args} {img' : StoreImg2} (h : (nres img'.us x.a || nres img'.us x.b) = true) :
    pAfter x img' = if x.fx.ovl = 0#64 then x.p else x.p.putP x.e x.a x.b x.r x.gen := by
  simp only [pAfter, h, ↓reduceIte]

/-- A return: what the contract's outcome asks, from the image after and the memory. -/
theorem pp_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : Post x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗
      ((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
        (PairCells t.regs.r14.toBitVec (pAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
          GenCell t.regs.r14.toBitVec x.gen)) ∗ R)) :
    pmPutC.Outcome 48 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [pmPutC, MachineData.noMem]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
  exact SepProp.pure_intro hpost

set_option maxHeartbeats 2000000 in
omit [XHost] in
/-- The five pieces below the return cell on the fresh path (the 16 bytes under `kr_fresh`'s frame, its return
cell, the three pushed words) are the reservation of 48 bytes. -/
theorem frame48p (r a b c : BitVec 64) :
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

/-- `pp_ret` with the reservation in the five pieces of the fresh path. -/
theorem pp_ret2 {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    {a b c : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : Post x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ c) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ b)) ∗
      ((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
        (PairCells t.regs.r14.toBitVec (pAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
          GenCell t.regs.r14.toBitVec x.gen)) ∗ R)) :
    pmPutC.Outcome 48 x R ra t ⟨st, ra⟩ :=
  pp_ret hrsp hdf hsaved hkept hpost
    (SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (frame48p _ _ _ _))) hm)

theorem write_exit {k : Nat} (hk : XInfixAt code k) {ι : Type} {C : Cuts ι} {n : Nat} {x : Args} {R G : SepProp}
    {ra : Int64} {t s0 : MachineData} {m : DataMem} {st' : Store} {img' : StoreImg2}
    (hsp : s0.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hdf : s0.df = false)
    (hkept : Kept t s0) (hdi : s0.regs.rdi.toBitVec.toNat = x.a) (ha : x.a < 2 ^ 32)
    (hsi : s0.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.b) (hdx : s0.regs.rdx.toBitVec.toNat % 2 = x.r.toNat)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hok : PairOK x.p) (hP : WrOK x.p.base (8 * x.p.ws.length))
    (hrs : RdOK s0.regs.rsp.toBitVec 8) (hpost : Post x st' img') (hna : nres img'.us x.a = false)
    (hnb : nres img'.us x.b = false) (hG : G ⊢ memRegion (s0.regs.rsp.toBitVec - 48#64) 48)
    (hm : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((PairCells s0.regs.r14.toBitVec x.p ∗ TowerCell s0.regs.r14.toBitVec x.e) ∗
        (G ∗ (GenCell s0.regs.r14.toBitVec x.gen ∗
          (fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x.fx img' (s0.regs.rsp.toBitVec - 32#64) ∗ R))))) :
    Runs (Kraken.Labels.label! "pm_put__write") { s0 with dmem := m } (C.Tgt (pmPutC.Outcome 48 x R ra t) n) := by
  refine runs_trans (write_runs hk hok hdi ha hsi hdx hS hP hrs hm) (fun st hst => ?_)
  obtain ⟨hpc, hrsp, hsv, hdf', hk', hm'⟩ := hst
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  rw [hpc]
  refine Runs.done (Or.inl (pp_ret (st' := st') (img' := img') (by rw [hrsp, hsp]) (hdf'.trans hdf)
    ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩ hpost ?_))
  have hm2 := SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_left hG))) hm'
  rw [pAfter_clear hna hnb, ← hsp, ← h14, ← h15]
  refine SepProp.Satisfies.mono (X86WP.Heap.Entails.of_eq ?_) hm2
  ac_rfl

theorem skip_exit {k : Nat} (hk : XInfixAt code k) {ι : Type} {C : Cuts ι} {n : Nat} {x : Args} {R : SepProp}
    {ra : Int64} {t s0 s : MachineData} {m : DataMem} {st' : Store} {img' : StoreImg2} {a64 b64 c64 : BitVec 64}
    (hsp0 : s0.regs.rsp = t.regs.rsp) (hsaved0 : Kraken.X64.SysV.SavedRegs t s0) (hdf0 : s0.df = false)
    (hkept0 : Kept t s0) (hsp : s.regs.rsp = { toBitVec := s0.regs.rsp.toBitVec - 24#64 })
    (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df) (hkept : Kept s0 s) (ha64 : a64.toNat = x.a)
    (ha : x.a < 2 ^ 32) (hb64 : b64.toNat % 2 ^ 32 = x.b) (hc64 : c64.toNat % 2 = x.r.toNat) (hg : x.gen < 2 ^ 32)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hok : PairOK x.p) (hP : WrOK x.p.base (8 * x.p.ws.length))
    (hst : RdOK (s0.regs.rsp.toBitVec - 24#64) 32) (hpost : Post x st' img')
    (hset : (nres img'.us x.a || nres img'.us x.b) = true)
    (hm : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((PairCells s0.regs.r14.toBitVec x.p ∗ TowerCell s0.regs.r14.toBitVec x.e) ∗
        SFrame s0.regs.r14.toBitVec s0.regs.rsp.toBitVec a64 b64 c64 x.fx.ovl x.gen
          (memRegion (s0.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s0.regs.rsp.toBitVec - 32#64) 8 ∗
            (StoreCells2 s0.regs.r15.toBitVec s0.regs.r14.toBitVec img' ∗
              ((s0.regs.r14.toBitVec + 704#64) ↦₆₄ x.fx.lit) ∗ ((s0.regs.r14.toBitVec + 56#64) ↦₆₄ x.fx.lim) ∗
              memRegion x.fx.lo ((s0.regs.rsp.toBitVec - 32#64 - 16#64).toNat - x.fx.lo.toNat)) ∗ R))) :
    Runs (Kraken.Labels.label! "pm_put__skip") { s with dmem := m } (C.Tgt (pmPutC.Outcome 48 x R ra t) n) := by
  refine runs_trans (skip_runs hk hsp hsaved hdf hkept hok ha64 ha hb64 hc64 hg hS hP hst hm) (fun st hd => ?_)
  obtain ⟨hpc, hrsp, ⟨g1, g2, g3, g4, g5, g6⟩, hdf', ⟨j1, j2, j3, j4⟩, hm'⟩ := hd
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved0
  obtain ⟨k1, k2, k3, k4⟩ := hkept0
  rw [hpc]
  refine Runs.done (Or.inl (pp_ret2 (a := b64) (b := a64) (c := c64) (st' := st') (img' := img') (by rw [hrsp, hsp0])
    (hdf'.trans hdf0) ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩ hpost ?_))
  rw [pAfter_set hset, ← hsp0, ← h14, ← h15]
  simp only [SFrame, fCells] at hm' ⊢
  refine SepProp.Satisfies.mono (X86WP.Heap.Entails.of_eq ?_) hm'
  ac_rfl

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hn : FreshNext) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pmPutC.Outcome 48 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hla, hlb, hcap, hdx, hhh, hfok, hdb, hpok, hgen⟩, ⟨hacc, harea, hP⟩,
    hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.fx.img.us.length) := RdOK.of_wr hBw
  rw [pmPutC_pre]
  simp only [fCells, StoreCells2]
  rw [← h14, ← h15, ← hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  have hst24 : RdOK (s.regs.rsp.toBitVec - 24#64) 32 := hsr.within (by bv_omega)
  have ha60 : s.regs.rdi.toBitVec.toNat < 2 ^ 60 := by omega
  have hb60 : s.regs.rsi.toBitVec.toNat < 2 ^ 60 := by omega
  have hax : x.a < 2 ^ 32 := by omega
  have hsix : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.b := by rw [hsi]; exact Nat.mod_eq_of_lt (by omega)
  have e24 : memRegion (s.regs.rsp.toBitVec - 48#64) 24 = memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗
      memRegion (s.regs.rsp.toBitVec - 32#64) 8 := by
    rw [show (24 : Nat) = 16 + 8 from rfl, memRegion_split _ 16 8 (by decide),
      show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
  xrun hk stops ["pm_put__write", "pm_put__skip"]
  ·
    have hga : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    have hgb : x.fx.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    rw [hdi] at hga
    rw [hsi] at hgb
    have hna : nres x.fx.img.us x.a = false := by
      have := guard_eq x.fx.img.us x.a; rw [hga] at this; simpa using this
    have hnb : nres x.fx.img.us x.b = false := by
      have := guard_eq x.fx.img.us x.b; rw [hgb] at this; simpa using this
    refine exit_runs (fun m hm => ?_)
    refine write_exit hk (st' := x.fx.st) (img' := x.fx.img) (G := memRegion (s.regs.rsp.toBitVec - 48#64) 48)
      hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept hdi hax hsix hdx hS hpok hP hrs ?_ hna hnb
      (SepProp.entails_refl _) ?_
    · simp [Post, hna, hnb]
    · simp only [fCells, StoreCells2, sub32_16]
      xsep hm
  ·
    have hga : ((x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
        == 0#32) = false := by assumption
    rw [hdi, guard_eq] at hga
    have hna : nres x.fx.img.us x.a = true := by simpa using hga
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
      have hfsA : freshStore x.fx.st x.fx.V x.a = some st1 := by rw [← hhh]; exact hfs
      have hA1 : WrOK img1.tapp.base (4 * img1.tapp.n) := by rw [hfw.1]; exact hAw
      have hL1 : WrOK img1.tlam.base (4 * img1.tlam.n) := by rw [hfw.1]; exact hLw
      have hP1 : WrOK img1.tpi.base (4 * img1.tpi.n) := by rw [hfw.1]; exact hPw
      simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk stops ["pm_put__write", "pm_put__skip"]
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hna1 : nres img1.us x.a = true := by simpa using hg1
        refine exit_runs (fun m hm => ?_)
        refine skip_exit hk (s0 := s) (st' := st1) (img' := img1) (a64 := s.regs.rdi.toBitVec)
          (b64 := s.regs.rsi.toBitVec) (c64 := s.regs.rdx.toBitVec) hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by first | rfl | exact hdf.symm) ⟨rfl, rfl, rfl, rfl⟩ hdi hax hsix hdx hgen hS hpok hP hst24 ?_
          (by simp [hna1]) ?_
        · simp only [Post, FStep, hna, ↓reduceIte]
          refine ⟨st1, img1, ⟨hfsA, hok1, hfw⟩, ?_⟩
          simp [hna1]
        · simp only [SFrame, StoreCells2, sub32_16]
          xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hdi] at hg1
        have hna1 : nres img1.us x.a = false := by
          have := guard_eq img1.us x.a; rw [hg1] at this; simpa using this
        have hgb1 : ((img1.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hsi, guard_eq] at hgb1
        have hnb1 : nres img1.us x.b = true := by simpa using hgb1
        have hfok1 : FreshOK { x.fx with st := st1, img := img1, h := x.b } :=
          hn x.fx x.b st1 img1 hfok hdb ⟨hfs, hok1, hfw⟩
        xcallHe hf with { x.fx with st := st1, img := img1, h := x.b } (frame := F2)
        case hd => omega
        case hmem =>
          simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
          have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
          rw [e1, e2]
          xent
        case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
        case hdf => rfl
        case hargs =>
          obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfok1
          exact ⟨f1, hsi, f2, f3, f4, f5, f6, f7⟩
        case hend =>
          intro ra' a' s'' hends hm'
          obtain ⟨hg', h14', h15', hdf', hk'⟩ := hends
          have hk2 : Kept t.noMem s''.noMem :=
            ⟨hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩
          repeat (first
            | exact Runs.done (Or.inl (Or.inr ⟨⟨hg', h14'.trans h14, h15'.trans h15, hdf', hk2⟩, hm'⟩))
            | replace hm' := Tail.any_absorb hm')
        case hacc =>
          refine ⟨⟨hSw, hBw1, hA1, hL1, hP1⟩, ?_⟩
          simp only [callEntry, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by bv_omega]
          exact harea
        case hstk =>
          simp only [Reg64s.get64]
          refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> bv_omega
        case hret =>
          intro s'' _
          simp only [freshC]
          refine Tail.wpS_open2 (fun st2 img2 hφ2 => ?_)
          obtain ⟨hfs2, hok2, hfw2, hrax2⟩ := hφ2
          have hlen2 : img2.us.length = x.fx.img.us.length := hfw2.2.1.trans hlen1
          have hB2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hB
          simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
          xrun hk stops ["pm_put__write", "pm_put__skip"]
          ·
            have hg2 : ((img2.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&&
                1024#32) == 0#32) = false := by assumption
            rw [hsi, guard_eq] at hg2
            have hnb2 : nres img2.us x.b = true := by simpa using hg2
            refine exit_runs (fun m hm => ?_)
            refine skip_exit hk (s0 := s) (st' := st2) (img' := img2) (a64 := s.regs.rdi.toBitVec)
              (b64 := s.regs.rsi.toBitVec) (c64 := s.regs.rdx.toBitVec) hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept rfl
              ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by first | rfl | exact hdf.symm) ⟨rfl, rfl, rfl, rfl⟩ hdi hax hsix hdx hgen hS hpok hP hst24 ?_
              (by simp [hnb2]) ?_
            · simp only [Post, FStep, hna, ↓reduceIte]
              refine ⟨st1, img1, ⟨hfsA, hok1, hfw⟩, ?_⟩
              simp only [hna1, hnb1, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hfs2, hok2, hfw2⟩
            · simp only [SFrame, StoreCells2, sub32_16]
              xsep hm
          ·
            have hg2 : img2.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32
                = 0#32 := by assumption
            rw [hsi] at hg2
            have hnb2 : nres img2.us x.b = false := by
              have := guard_eq img2.us x.b; rw [hg2] at this; simpa using this
            have hna2 : nres img2.us x.a = false := FreshUse.nres_mono hfw2 hna1
            refine exit_runs (fun m hm => ?_)
            refine write_exit hk (st' := st2) (img' := img2)
              (G := memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
                ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
                ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
                ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec))
              hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ rfl hkept hdi hax hsix hdx hS hpok hP hrs ?_ hna2 hnb2
              (frame48p _ _ _ _) ?_
            · simp only [Post, FStep, hna, ↓reduceIte]
              refine ⟨st1, img1, ⟨hfsA, hok1, hfw⟩, ?_⟩
              simp only [hna1, hnb1, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hfs2, hok2, hfw2⟩
            · simp only [fCells, StoreCells2, sub32_16]
              xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hdi] at hg1
        have hna1 : nres img1.us x.a = false := by
          have := guard_eq img1.us x.a; rw [hg1] at this; simpa using this
        have hgb1 : img1.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hsi] at hgb1
        have hnb1 : nres img1.us x.b = false := by
          have := guard_eq img1.us x.b; rw [hgb1] at this; simpa using this
        refine exit_runs (fun m hm => ?_)
        refine write_exit hk (st' := st1) (img' := img1)
          (G := memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
            ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec))
          hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ rfl hkept hdi hax hsix hdx hS hpok hP hrs ?_ hna1 hnb1
          (frame48p _ _ _ _) ?_
        · simp only [Post, FStep, hna, ↓reduceIte]
          refine ⟨st1, img1, ⟨hfsA, hok1, hfw⟩, ?_⟩
          simp [hna1, hnb1]
        · simp only [fCells, StoreCells2, sub32_16]
          xsep hm
  ·
    have hga : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    have hgb : ((x.fx.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32)
        == 0#32) = false := by assumption
    rw [hdi] at hga
    rw [hsi, guard_eq] at hgb
    have hna : nres x.fx.img.us x.a = false := by
      have := guard_eq x.fx.img.us x.a; rw [hga] at this; simpa using this
    have hnb : nres x.fx.img.us x.b = true := by simpa using hgb
    rw [e24]
    xcallHe hf with { x.fx with h := x.b } (frame := F)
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
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := FreshUse.freshOK_at hfok hdb
      exact ⟨f1, hsi, f2, f3, f4, f5, f6, f7⟩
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
      xrun hk stops ["pm_put__write", "pm_put__skip"]
      ·
        have hg1 : ((img1.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hsi, guard_eq] at hg1
        have hnb1 : nres img1.us x.b = true := by simpa using hg1
        refine exit_runs (fun m hm => ?_)
        refine skip_exit hk (s0 := s) (st' := st1) (img' := img1) (a64 := s.regs.rdi.toBitVec)
          (b64 := s.regs.rsi.toBitVec) (c64 := s.regs.rdx.toBitVec) hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by first | rfl | exact hdf.symm) ⟨rfl, rfl, rfl, rfl⟩ hdi hax hsix hdx hgen hS hpok hP hst24 ?_
          (by simp [hnb1]) ?_
        · simp only [Post, FStep, hna, hnb, Bool.false_eq_true, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
        · simp only [SFrame, StoreCells2, sub32_16]
          xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hsi] at hg1
        have hnb1 : nres img1.us x.b = false := by
          have := guard_eq img1.us x.b; rw [hg1] at this; simpa using this
        have hna1 : nres img1.us x.a = false := FreshUse.nres_mono hfw hna
        refine exit_runs (fun m hm => ?_)
        refine write_exit hk (st' := st1) (img' := img1)
          (G := memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
            ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec))
          hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ rfl hkept hdi hax hsix hdx hS hpok hP hrs ?_ hna1 hnb1
          (frame48p _ _ _ _) ?_
        · simp only [Post, FStep, hna, hnb, Bool.false_eq_true, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
        · simp only [fCells, StoreCells2, sub32_16]
          xsep hm

theorem pmPut_meets_code {k : Nat} (hk : XInfixAt code k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")) (hn : FreshNext) :
    pmPutC.Meets 48 (Kraken.Labels.label! "pm_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hf hn x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩
    hmem

/-- The blocks are the text's. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pm_put := by rfl

/-- **`pm_put` meets its contract, given `kr_fresh`'s and `FreshNext`.** The code the reader reads from the pinned
text of `pm_put`, placed anywhere in any host program where `kr_fresh` meets `freshC`, meets `pmPutC`: when both keys'
`F_NRES` bits are clear, the lasting entry; otherwise `kr_fresh` on the key(s) whose bit is set, as the code orders them,
and the lasting entry when both bits are clear afterwards, else a phase entry of the present generation while an overlay
is in use. Every other run ends at a give-up of `kr_fresh` (`GiveUpAt`). -/
theorem pm_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pm_put k)
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")) (hn : FreshNext) :
    pmPutC.Meets 48 (Kraken.Labels.label! "pm_put") :=
  pmPut_meets_code (code_eq_text ▸ hk) hf hn

end ConLecheX86.F2.Prove.Kept.PmPut
