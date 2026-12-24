import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.TypePutJProbe
import ConLecheX86.F2.Prove.Kept.PutTag
import ConLecheX86.F2.Prove.Kept.PutRoom
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.CtPut

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut
open ConLecheX86.F2.Prove.Kept.WcorePut (tag_ult and_nres_low freshW_small bound5 post_lift)
open ConLecheX86.F2.Prove.Kept.PutRoom (area_join region72 frame72)
open ConLecheX86.Prove.Exit (GiveUpAt kept_trans)

namespace ConLecheX86.F2.Prove.Kept.TypePutJ
open_if_ns ConLecheX86.Prove.Kept.TypePutJ ConLecheX86.Prove.Kept ConLecheX86.Prove

theorem sub56_16 (r : BitVec 64) : r - 56#64 - 16#64 = r - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- T15 is untouched when the key's bit is clear in the image after. -/
theorem lAfterJ_clear {x : ArgsJ} {img' : StoreImg2} (he : x.e = false) (hn : nres img'.us x.h = false) :
    lAfterJ x img' = x.l := by
  simp only [lAfterJ, he, Bool.false_eq_true, ↓reduceIte, hn, false_and]

theorem lAfterJ_out {x : ArgsJ} {img' : StoreImg2} (he : x.e = false) (hz : x.fx.ovl = 0#64) :
    lAfterJ x img' = x.l := by
  simp only [lAfterJ, he, Bool.false_eq_true, ↓reduceIte, hz, ne_eq, not_true_eq_false, and_false]

theorem lAfterJ_lm {x : ArgsJ} {img' : StoreImg2} (he : x.e = false) (hn : nres img'.us x.h = true)
    (hz : x.fx.ovl ≠ 0#64) : lAfterJ x img' = x.l.put 6 x.h (BitVec.ofNat 64 x.v) := by
  simp only [lAfterJ, he, Bool.false_eq_true, ↓reduceIte, hn, ne_eq, hz, not_false_eq_true, and_self]

/-- The write's unit `h + 4` lies in the arena when the live expression node `h` is not 12 bytes (from `bound5`). -/
theorem bound4 {st : Store} {img : StoreImg2} {h : Nat} (hok : StoreImgOK2 st img) (hd : (st.decodeE h).isSome)
    (hs : smallU img.us h = false) : h + 4 < img.us.length := by
  have := bound5 hok hd hs; lia

/-- `kr_x_put`'s T15 after keeps the generation. -/
theorem lAfter_gen (g : XPut.Args) (img' : StoreImg2) : (XPut.lAfter g img').gen = g.l.gen := by
  unfold XPut.lAfter
  repeat' split
  all_goals rfl

/-- `kr_type_put`'s T15 after keeps the generation (the post's cell at `S + 528` reads it). -/
theorem lAfterJ_gen (x : ArgsJ) (img' : StoreImg2) : (lAfterJ x img').gen = x.l.gen := by
  unfold lAfterJ
  split
  · exact lAfter_gen _ _
  · split <;> rfl

variable [XHost]

inductive Cut | entry

def cuts (x : ArgsJ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_type_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        typePutCJ.args x s ∧ typePutCJ.acc x s ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗ (typePutCJ.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return: what the contract's outcome asks, from the image after and the memory. -/
theorem wp_ret {x : ArgsJ} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : PostJ x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 72#64) 72 ∗
      (((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 56#64) ∗
        (XCells t.regs.r14.toBitVec (xAfterJ x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
          (LCells t.regs.r14.toBitVec (lAfterJ x img') ∗
            ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗
        T1MCells t.regs.r14.toBitVec (mAfterJ x img')) ∗ R)) :
    typePutCJ.Outcome 72 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  simp only [typePutCJ, cellsJ, MachineData.noMem, lAfterJ_gen]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
  exact SepProp.pure_intro hpost

/-- `wp_ret` with the reservation in the five pieces of the fresh path. -/
theorem wp_ret2 {x : ArgsJ} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    {a b : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hpost : PostJ x st' img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - 72#64) 24 ∗ (memRegion (t.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ b))) ∗
      (((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 56#64) ∗
        (XCells t.regs.r14.toBitVec (xAfterJ x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
          (LCells t.regs.r14.toBitVec (lAfterJ x img') ∗
            ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗
        T1MCells t.regs.r14.toBitVec (mAfterJ x img')) ∗ R)) :
    typePutCJ.Outcome 72 x R ra t ⟨st, ra⟩ :=
  wp_ret hrsp hdf hsaved hkept hpost
    (SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (frame72 _ _ _))) hm)

theorem t1m_exit {k : Nat} (hk : XInfixAt code k) (hfar : farT1C.Meets 56 (Kraken.Labels.label! "kr_far_t1m")) {ι : Type} {C : Cuts ι} {n : Nat} {x : ArgsJ} {R : SepProp}
    {ra : Int64} {t s0 : MachineData} {m : DataMem} {st' : Store} {img' : StoreImg2} {A : SepProp}
    (hsp : s0.regs.rsp = t.regs.rsp)
    (hsaved : Kraken.X64.SysV.SavedRegs t s0) (hdf : s0.df = false) (hkept : Kept t s0)
    (hdi : s0.regs.rdi.toBitVec.toNat = x.h) (hh : x.h < 2 ^ 32) (hsi : s0.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v)
    (hS : WrOK s0.regs.r14.toBitVec 4096) (hmok : T1OK x.m) (hT : T1Wr s0.regs.r15.toBitVec x.m)
    (hstk : StackOK 72 s0) (hal : Kraken.X64.Stack.EntryAligned s0) (he : x.e = false) (hpost : PostJ x st' img')
    (hn : nres img'.us x.h = false) (hsm : smallU img'.us x.h = true)
    (hA : A ⊢ memRegion (s0.regs.rsp.toBitVec - 72#64) 72)
    (hm : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T1MCells s0.regs.r14.toBitVec x.m ∗ (A ∗
      ((fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x.fx img' (s0.regs.rsp.toBitVec - 56#64) ∗
        (XCells s0.regs.r14.toBitVec x.xt ∗ TowerCell s0.regs.r14.toBitVec x.e ∗ (LCells s0.regs.r14.toBitVec x.l ∗
          ((s0.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R)))) :
    Runs (Kraken.Labels.label! "kr_type_put__t1m") { s0 with dmem := m }
      (C.Tgt (typePutCJ.Outcome 72 x R ra t) n) := by
  have hm1 : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s0.regs.rsp.toBitVec - 72#64) 72 ∗ (T1MCells s0.regs.r14.toBitVec x.m ∗
      ((fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec x.fx img' (s0.regs.rsp.toBitVec - 56#64) ∗
        (XCells s0.regs.r14.toBitVec x.xt ∗ TowerCell s0.regs.r14.toBitVec x.e ∗ (LCells s0.regs.r14.toBitVec x.l ∗
          ((s0.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)))) ∗ R))) :=
    SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.entails_trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left hA))
      (X86WP.Heap.Entails.of_eq (by ac_rfl)))) hm
  refine runs_trans (t1m_runs hk hfar hmok hdi hh hsi hdf hS hT hstk hal hm1) (fun st hst => ?_)
  obtain ⟨hpc, hrsp, hsv, hdf', hk', hm'⟩ := hst
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  rw [hpc]
  refine Runs.done (Or.inl (wp_ret (st' := st') (img' := img') (by rw [hrsp, hsp]) (hdf'.trans hdf)
    ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩ hpost ?_))
  have em : mAfterJ x img' = sidePut x.m x.h x.v := by simp only [mAfterJ, he, hn, hsm, Bool.false_eq_true, ↓reduceIte]
  have et : xAfterJ x img' = x.xt := by simp only [xAfterJ, he, Bool.false_eq_true, ↓reduceIte]
  rw [em, et, lAfterJ_clear he hn, ← hsp, ← h14, ← h15]
  exact SepProp.Satisfies.mono (X86WP.Heap.Entails.of_eq (by ac_rfl)) hm'

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfar : farT1C.Meets 56 (Kraken.Labels.label! "kr_far_t1m")) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 72 (Kraken.Labels.label! "lm_put"))
    (x : ArgsJ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (typePutCJ.Outcome 72 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hhh, hlen, hcap, hsi, hfok, hxok, hlok, hmok, hlo⟩,
      ⟨hacc, harea, hM, hR, hLb, hT⟩, hstk, hal⟩ :=
    hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hhalf : smallU x.fx.img.us x.h = false → WrOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 16#64) 4 ∧ WrOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 20#64) 4 := fun hs => by
    first
      | exact ConLecheX86.F2.Prove.Kept.WcorePut.half_wr hacc hfok.1 (hhh ▸ hfok.2.1) hs hdi
      | (rw [h15]; exact ConLecheX86.F2.Prove.Kept.WcorePut.half_wr hacc hfok.1 (hhh ▸ hfok.2.1) hs hdi)
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * x.fx.img.us.length) := hBw
  rw [typePutCJ_pre]
  simp only [cellsJ, fCells, StoreCells2, TowerCell]
  rw [← h14, ← h15, ← hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hstk0 := hstk
  have harea1 := area_join harea hstk hlo
  obtain ⟨hsr, hsw⟩ := hstk
  have hh : x.h < 2 ^ 32 := by lia
  have hj : s.regs.rdi.toBitVec.toNat < x.fx.img.us.length := by lia
  have hb4 : smallU x.fx.img.us x.h = false → s.regs.rdi.toBitVec.toNat + 4 < x.fx.img.us.length := fun hs => by
    rw [hdi]; exact bound4 hfok.1 (by rw [← hhh]; exact hfok.2.1) hs
  have hroom : memRegion x.fx.lo ((s.regs.rsp.toBitVec - 48#64).toNat - x.fx.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 72#64) 24 ∗ memRegion x.fx.lo ((s.regs.rsp.toBitVec - 72#64).toNat - x.fx.lo.toNat) := by
    have h := memRegion_split_below (lo := x.fx.lo) (r := s.regs.rsp.toBitVec - 48#64) (n := 24) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    rw [show s.regs.rsp.toBitVec - 48#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    rw [h, show (s.regs.rsp.toBitVec - 72#64).toNat - x.fx.lo.toNat = (s.regs.rsp.toBitVec - 48#64).toNat - 24 - x.fx.lo.toNat by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xrun hk stops ["kr_type_put__t1m"]
  ·
    have ha : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
    have he : x.e = true := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · exact he
      · rw [he] at ha; exact absurd ha (by decide)
    refine exit_runs (fun m hm => ?_)
    refine hx.use (x := (xargs x)) (R := T1MCells s.regs.r14.toBitVec x.m ∗ R) (ra := ra) ?_ ?_ ?_ ?_
      (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine Tail.call_of_heap hal hdf (by decide) ?_
      simp only [XPut.xPutC_pre, xargs, fCells, StoreCells2, TowerCell, sub56_16]
      xsep hm
    · refine ⟨hdi, hhh, by show x.h < x.fx.img.us.length; lia, hcap, rfl, ?_, hfok, hxok, hlok, ?_, hlo, fun h => absurd h.2 (by show ¬ (3 = 4); decide)⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat % 2 ^ 32 = x.v
        simp only [BitVec.toNat_setWidth]; lia
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 x.v
        refine BitVec.eq_of_toNat_eq ?_
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
    · exact ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, harea, hM, hR, hLb⟩
    · exact hstk0
    · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ _ => trivial)
        (fun a s'' h => ConLecheX86.Prove.Exit.GiveUpAt.trans h h14 h15 hkept)
      intro s''
      simp only [XPut.xPutC, typePutCJ, cellsJ, MachineData.noMem]
      rw [← h14, ← h15, ← hsp]
      refine post_lift (fun a b hP => ⟨by simpa only [PostJ, he, ↓reduceIte] using hP, ?_⟩)
      simp only [xargs, xAfterJ, lAfterJ, mAfterJ, he, ↓reduceIte, lAfter_gen]
      exact SepProp.entails_refl _
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hg : ((x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32) == 0#32) = false := by assumption
    rw [hdi, guard_eq] at hg
    have hn : nres x.fx.img.us x.h = true := by simpa using hg
    have e32 : memRegion (s.regs.rsp.toBitVec - 72#64) 56 = memRegion (s.regs.rsp.toBitVec - 72#64) 24 ∗ (memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗
        (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8)) := by
      rw [show (56 : Nat) = 24 + 32 from rfl, memRegion_split _ 24 32 (by decide),
        show s.regs.rsp.toBitVec - 72#64 + BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show (32 : Nat) = 16 + 16 from rfl, memRegion_split _ 16 16 (by decide),
        show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show (16 : Nat) = 8 + 8 from rfl, memRegion_split (s.regs.rsp.toBitVec - 32#64) 8 8 (by decide),
        show s.regs.rsp.toBitVec - 32#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rw [e32]
    xcallHe hf with x.fx (frame := F)
    case hd => lia
    case hmem =>
      simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2, hroom]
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
      exact harea1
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
      have hj1 : s.regs.rdi.toBitVec.toNat < img1.us.length := by lia
      have hsm1 : smallU img1.us x.h = smallU x.fx.img.us x.h := freshW_small hfw.2 x.h
      have hb41 : smallU img1.us x.h = false → s.regs.rdi.toBitVec.toNat + 4 < img1.us.length := fun hs => by
        rw [hlen1]; exact hb4 (by rw [← hsm1]; exact hs)
      simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hroom]
      xrun hk stops ["kr_type_put__t1m"]
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32) == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hn1 : nres img1.us x.h = true := by simpa using hg1
        have hovl : x.fx.ovl = 0#64 := by assumption
        xend
        refine wp_ret2 (a := s.regs.rsi.toBitVec) (b := s.regs.rdi.toBitVec) (st' := st1) (img' := img1)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
        · simp only [PostJ, he, hn]; exact ⟨img1, hfs, hok1, hfw, by simp [hn1]⟩
        · rw [hsp, h14, h15] at hm; simp only [he] at hm
          rw [lAfterJ_out he hovl, show mAfterJ x img1 = x.m by simp [mAfterJ, he, hn1]]
          simp only [fCells, StoreCells2, TowerCell, sub56_16, xAfterJ, he, Bool.false_eq_true, ↓reduceIte]; xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
        rw [hdi] at hg1
        have hn1 : nres img1.us x.h = false := by
          have := guard_eq img1.us x.h; rw [hg1] at this; simpa using this
        have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (img1.us.getD s.regs.rdi.toBitVec.toNat 0#32))
            - 5#32) = false := by assumption
        rw [tag_ult, hdi] at ht
        have hs1 : smallU img1.us x.h = true := by simpa using ht
        refine exit_runs (fun m hm => ?_)
        refine t1m_exit hk hfar (st' := st1) (img' := img1)
          (A := memRegion (s.regs.rsp.toBitVec - 72#64) 24 ∗ (memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
            memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec)))
          hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ rfl hkept hdi hh hsi hSw hmok hT hstk0 hal he ?_ hn1 hs1 (frame72 _ _ _) ?_
        · simp only [PostJ, he, hn]; exact ⟨img1, hfs, hok1, hfw, by simp [hn1, wImg, hs1]⟩
        · simp only [fCells, StoreCells2, TowerCell, sub56_16]
          rw [he] at hm ⊢
          xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
        rw [hdi] at hg1
        have hn1 : nres img1.us x.h = false := by
          have := guard_eq img1.us x.h; rw [hg1] at this; simpa using this
        have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (img1.us.getD s.regs.rdi.toBitVec.toNat 0#32))
            - 5#32) = true := by assumption
        rw [tag_ult, hdi] at ht
        have hs1 : smallU img1.us x.h = false := by simpa using ht
        obtain ⟨hW16, h20x⟩ := hhalf (by rw [← hsm1]; exact hs1)
        have hb := hb41 hs1
        xrun hk
        xend
        refine wp_ret2 (a := s.regs.rsi.toBitVec) (b := s.regs.rdi.toBitVec) (st' := st1)
          (img' := { img1 with us := putT1 img1.us x.h x.v })
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
        · simp only [PostJ, he, hn]; exact ⟨img1, hfs, hok1, hfw, by simp [hn1, wImg, hs1]⟩
        · rw [hsp, h14, h15, hdi, low32_of hsi] at hm; simp only [he] at hm
          rw [lAfterJ_clear he (by show nres (putT1 img1.us x.h x.v) x.h = false; rw [nres_putT1_self]; exact hn1),
            show mAfterJ x { img1 with us := putT1 img1.us x.h x.v } = x.m by
              simp [mAfterJ, he, nres_putT1_self, hn1, smallU_putT1_self, hs1]]
          simp only [fCells, StoreCells2, TowerCell, sub56_16, putT1, xAfterJ, he, Bool.false_eq_true, ↓reduceIte]
          xsep hm
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32) == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hn1 : nres img1.us x.h = true := by simpa using hg1
        have hovl : x.fx.ovl ≠ 0#64 := by
          have h0 : (x.fx.ovl == 0#64) = false := by assumption
          simpa using h0
        have hq : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 x.v := by
          refine BitVec.eq_of_toNat_eq ?_
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
        refine exit_runs (fun m hm => ?_)
        refine hl.use (x := ⟨x.l, x.h, 6⟩)
          (R := ((fCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.fx img1 (s.regs.rsp.toBitVec - 56#64) ∗
            (XCells s.regs.r14.toBitVec x.xt ∗ TowerCell s.regs.r14.toBitVec x.e)) ∗
            T1MCells s.regs.r14.toBitVec x.m) ∗ R) (ra := ra) ?_ ?_ ?_ ?_
          (fun st hst => Eventually.done _ (Or.inl ?_))
        · refine Tail.call_of_heap hal rfl (by decide) ?_
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
            (frame72 _ s.regs.rsi.toBitVec s.regs.rdi.toBitVec))) ?_
          simp only [LmPut.lmPutC_pre, MachineData.noMem, fCells, StoreCells2, TowerCell, sub56_16]
          xsep hm
        · refine ⟨hlok, ?_, ?_, show (6 : Nat) < 8 by lia⟩
          · exact (show s.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.h by
              rw [hdi]; exact Nat.mod_eq_of_lt (by lia))
          · exact (show (6#64 : BitVec 64).toNat % 2 ^ 32 = 6 by decide)
        · exact ⟨hS, hLb⟩
        · exact hstk0
        · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ _ => trivial)
            (fun _ _ h => h.elim)
          intro s''
          simp only [LmPut.lmPutC, typePutCJ, cellsJ, MachineData.noMem]
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st1)
          refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img1)
          rw [show xAfterJ x img1 = x.xt by simp only [xAfterJ, he, Bool.false_eq_true, ↓reduceIte],
            show mAfterJ x img1 = x.m by simp [mAfterJ, he, hn1],
            lAfterJ_lm he hn1 hovl, ← hq, ← h14, ← h15, ← hsp]
          refine SepProp.entails_trans (X86WP.Heap.Entails.of_eq (by ac_rfl)) (SepProp.pure_intro ?_)
          simp only [PostJ, he, hn, Bool.false_eq_true, ↓reduceIte]
          exact ⟨img1, hfs, hok1, hfw, by simp [hn1]⟩
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hg : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nres x.fx.img.us x.h = false := by
      have := guard_eq x.fx.img.us x.h; rw [hg] at this; simpa using this
    have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32))
        - 5#32) = false := by assumption
    rw [tag_ult, hdi] at ht
    have hs : smallU x.fx.img.us x.h = true := by simpa using ht
    refine exit_runs (fun m hm => ?_)
    refine t1m_exit hk hfar (st' := x.fx.st) (img' := x.fx.img) (A := memRegion (s.regs.rsp.toBitVec - 72#64) 72)
      hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept hdi hh hsi hSw hmok hT hstk0 hal he ?_ hn hs (SepProp.entails_refl _) ?_
    · simp [PostJ, he, hn, wImg, hs]
    · simp only [fCells, StoreCells2, TowerCell, sub56_16]
      rw [he] at hm ⊢
      xsep hm
  ·
    have ha : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
    have he : x.e = false := by
      rcases Bool.eq_false_or_eq_true x.e with he | he
      · rw [he] at ha; exact absurd ha (by decide)
      · exact he
    have hg : x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32 := by assumption
    rw [hdi] at hg
    have hn : nres x.fx.img.us x.h = false := by
      have := guard_eq x.fx.img.us x.h; rw [hg] at this; simpa using this
    have ht : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32))
        - 5#32) = true := by assumption
    rw [tag_ult, hdi] at ht
    have hs : smallU x.fx.img.us x.h = false := by simpa using ht
    obtain ⟨hW16, h20x⟩ := hhalf hs
    have hb := hb4 hs
    xrun hk
    xend
    refine wp_ret (st' := x.fx.st) (img' := { x.fx.img with us := putT1 x.fx.img.us x.h x.v })
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · simp [PostJ, he, hn, wImg, hs]
    · rw [hsp, h14, h15, hdi, low32_of hsi] at hm; simp only [he] at hm
      rw [lAfterJ_clear he (by show nres (putT1 x.fx.img.us x.h x.v) x.h = false; rw [nres_putT1_self]; exact hn),
        show mAfterJ x { x.fx.img with us := putT1 x.fx.img.us x.h x.v } = x.m by
          simp [mAfterJ, he, nres_putT1_self, hn, smallU_putT1_self, hs]]
      simp only [fCells, StoreCells2, TowerCell, sub56_16, putT1, xAfterJ, he, Bool.false_eq_true, ↓reduceIte]
      xsep hm

theorem typePut_meets_code {k : Nat} (hk : XInfixAt code k)
    (hfar : farT1C.Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hx : XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put"))
    (hl : LmPut.lmPutC.Meets 72 (Kraken.Labels.label! "lm_put")) :
    typePutCJ.Meets 72 (Kraken.Labels.label! "kr_type_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hfar hf hx hl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩
    hmem

end ConLecheX86.F2.Prove.Kept.TypePutJ

namespace ConLecheX86.F2.Prove.Kept.TypePutJ
open ConLecheX86.Prove.Kept

variable [XHost]

end ConLecheX86.F2.Prove.Kept.TypePutJ
