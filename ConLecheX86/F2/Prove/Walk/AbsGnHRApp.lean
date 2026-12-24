import ConLecheX86.F2.Prove.Walk.AbsGnHEnds
import ConLecheX86.F2.Prove.Walk.AbsGoRApp
import ConLecheX86.F2.Prove.Walk.AbsGnHStep
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Heap.Narrow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsGnH
open ConLecheX86.F2.Prove.Walk.AbsGoH (tcut_iff tcut_false tmask_hi awrE_tcut proj_tcut)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsGnHCode
open ConLecheX86.F2.Prove.Walk.AbsGo (absApp_word1 absApp_hi absApp_bit32 absApp_cut_iff absApp_same_eq absApp_split32 absApp_split32' absApp_stk32 absApp_rd20 absApp_rd16 awrE_cut awrE_go awr_leaf awr_fvar_in awr_fvar_out awr_app_run awr_lam_run awr_forallE_run awr_letE_run awr_proj_run internE2_self awr_app_same awr_lam_same awr_forallE_same awr_letE_same awr_proj_same node_words fv_bit AbsP.mono grow_tr awrE_grows')

variable [XHost]

omit [XHost] in
theorem key_nat {V : Tables2} {x : AbnArgs V} {t : MachineData} (hN1 : 1 ≤ x.nst.num) (hN : x.nst.num < 2 ^ 16) (hh : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (hc : t.regs.rsi.toBitVec.toNat < 65534) :
    (keyOf x t).toNat = x.nst.num * 2 ^ 48 - t.regs.rsi.toBitVec.toNat * 2 ^ 32 + t.regs.rdi.toBitVec.toNat ∧ t.regs.rsi.toBitVec.toNat * 2 ^ 32 ≤ x.nst.num * 2 ^ 48 :=
  ⟨Wn.keyP_toNat hh (by lia) hN1 hN, Nat.le_trans (Nat.le_add_left _ _) (Wn.room_down Wn.stepOK_plain (Nat.le_of_lt hc) hN1)⟩

omit [XHost] in
/-- The low half of the key word, zero-extended, is the visited handle (`movl 16(%rsp), %eax`). -/
theorem key_lo64 {V : Tables2} {x : AbnArgs V} {t : MachineData} (hN1 : 1 ≤ x.nst.num) (hN : x.nst.num < 2 ^ 16) (hh : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (hc : t.regs.rsi.toBitVec.toNat < 65534) : BitVec.setWidth 64 (BitVec.setWidth 32 (keyOf x t)) = t.regs.rdi.toBitVec := by
  obtain ⟨h1, h2⟩ := key_nat (t := t) hN1 hN hh hc
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, h1]
  lia

omit [XHost] in
theorem key_hi_toNat {V : Tables2} {x : AbnArgs V} {t : MachineData} (hN1 : 1 ≤ x.nst.num) (hN : x.nst.num < 2 ^ 16) (hh : t.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (hc : t.regs.rsi.toBitVec.toNat < 65534) :
    (BitVec.setWidth 64 (Wn.numW x.nst.num - BitVec.setWidth 32 (keyOf x t >>> 32))).toNat = cOf t := by
  obtain ⟨h1, h2⟩ := key_nat (t := t) hN1 hN hh hc
  have h3 := Wn.numW_toNat hN
  have h4 : (BitVec.setWidth 32 (keyOf x t >>> 32)).toNat = x.nst.num * 65536 - t.regs.rsi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1]
    lia
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, h3, h4]
  unfold cOf
  lia

set_option maxHeartbeats 4000000 in
theorem r_appA {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : AbnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.appA f a f' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, h12, h2, hdi32, hrax, hext, hdf', hls⟩ := hpre
  have hka := kids_app hiok.wf hv
  have hkl := kids_lt hiok.wf hv
  have hfh : f < hOf t := hkl f (by simp [Node.kids])
  have hah : a < hOf t := hkl a (by simp [Node.kids])
  obtain ⟨hwf1, hX1, -⟩ := awrE_grows' hiok.wf hka.1 h1
  obtain ⟨-, -, hda'⟩ := awrE_grows' hwf1 (isSome_ext hX1 hka.2) h2
  have hrun := awr_app_run hv hfh hah h1 h2
  have hf32 := (kid_facts2 hls.img hdf').2.2
  obtain ⟨hw1, hw2, hlen3, -⟩ := absApp_word1 hiok hls.grow hv
  have hb1 : s.regs.rax.toBitVec.toNat + 1 < ls.img.us.length := by lia
  have hb2 : s.regs.rax.toBitVec.toNat + 2 < ls.img.us.length := by lia
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  simp only [Mem3, Pushed3, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [absApp_split32 _ (D := mk) (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  have hhO : hOf t < 2 ^ 32 := hh32
  as_aux_lemma =>
    xrun hk
    ·
      have he1 := ‹ls.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32 = BitVec.setWidth 32 s.regs.r12.toBitVec›
      have he2 := ‹ls.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec›
      rw [hrax] at he1 he2
      have hf32h : f < 2 ^ 32 := by lia
      have ha32h : a < 2 ^ 32 := by lia
      have hff : f' = f := absApp_same_eq hw1 hf32h h12 hf32 he1
      have haa : s.regs.rdi.toBitVec.toNat = a := absApp_same_eq hw2 ha32h rfl hdi32 he2
      subst hff
      rw [haa] at h2
      have hsame := awr_app_same hv hfh hah h1 h2 hls.img.wf hls.ext
      xcut (.outA (hOf t) ls)
      · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc,
          hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hsame, hrax, hhO, hls⟩
      · simp only [Mem3, Pushed3, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [absApp_split32 _ (D := mk) (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    all_goals
      xcallHe hc.app with (⟨ls.st, ls.img, f', s.regs.rdi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
        (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ pl) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 dd) (dd - 32 - mk) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
          ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
          (x.wbase ↦₆₄* ls.ws) ∗ Wn.NumCells s.regs.r14.toBitVec ls.nst ∗ R
      case hd => have := x.lim.isLt; lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hdf', hda', ?_, ?_⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · simp only [BitVec.toNat_setWidth]; lia
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact hacc2
      case hstk =>
        show StackAt mk (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact absApp_stk32 hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨hex, -, h14', h15', hdf'', hk'⟩ := hends
        refine Runs.done (Or.inl (go_end ⟨hex ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf'',
          kept_trans hkept hk'⟩ hm' ?_))
        xaf
      case hret =>
        intro s' _
        simp only [ConLecheX86.F2.Prove.Store.binC]
        refine absApp_openE fun st' => absApp_openE fun img' => absApp_pure fun hφ => ?_
        obtain ⟨hmk, hok', hgr⟩ := hφ
        simp only [afterCall] at hmk
        obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 hdf'
        obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 hda'
        obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hls.img.wf hef hea hmk
        have hr32 := (kid_facts2 hok' (by rw [hdec]; rfl)).2.2
        have hvok' := hc.keep.app hmk hls.img hok' hgr hls.vok
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.outA s'.regs.rax.toBitVec.toNat ⟨st', img', ls.vi, ls.ws, ls.nst⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, ?_, rfl, hr32, LS.OK.after_mk hls hX hok' hvok' hls.vacc hgr⟩
          rw [hrun]; exact hmk
        · simp only [Mem3, Pushed3, LSCells, LiftCells]
          rw [absApp_split32 _ (D := mk) (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          xsep hm

/-- The facts of the cut `appA`, as a statement (read with `rw`, so that a stepped state is not unfolded). -/
theorem cuts_pre_appA (V : Tables2) (mk dd : Nat) (x : AbnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t s : MachineData)
    (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).pre (.appA f a f' st1 ls) s = (ArmA mk dd x t s ∧ x.st.viewE? (hOf t) = some (.app f a) ∧
        awrE x.d x.k f (cOf t) x.st = some (f', st1) ∧ s.regs.r12.toBitVec.toNat = f' ∧
        awrE x.d x.k a (cOf t) st1 = some (s.regs.rdi.toBitVec.toNat, ls.st) ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        s.regs.rax.toBitVec.toNat = hOf t ∧
        Ext st1 ls.st ∧ (ls.st.decodeE f').isSome ∧ LS.OK x t.regs.r14.toBitVec ls) := rfl

/-- The memory of the cut `appA`. -/
theorem cuts_mem_appA (V : Tables2) (mk dd : Nat) (x : AbnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t s : MachineData)
    (f a f' : Nat) (st1 : Store) (ls : LS V) (m : DataMem) :
    (cuts V mk dd x pl R ra t).mem (.appA f a f' st1 ls) s m = SepProp.Satisfies (Mem3 dd x pl R ra t ls) m := rfl

/-- The measure of the cut `appA`. -/
theorem cuts_meas_appA (V : Tables2) (mk dd : Nat) (x : AbnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t s : MachineData)
    (f a f' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x pl R ra t).meas (.appA f a f' st1 ls) s = 9 := rfl

set_option maxHeartbeats 4000000 in
theorem r_appF {k : Nat} (hk : XInfixAt code_gnh k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : AbnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (ls : LS V) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) (.appF f a ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut, hacc,
    hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, hdi32, hls⟩ := hpre
  have hka := kids_app hiok.wf hv
  have hda := isSome_ext hls.ext hka.2
  obtain ⟨-, -, hdf'⟩ := awrE_grows' hiok.wf hka.1 h1
  obtain ⟨va, hva⟩ := view_of_isSome hda
  have hcutI := cutI hcut hls.img hva hda
  have ha32 := kid_facts2 hls.img hda
  obtain ⟨hw1, hw2, hlen3, hh32'⟩ := absApp_word1 hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hf32 := (kid_facts2 hiok hka.1).2.2
  have hc32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by lia
  have hnum : ls.nst.num = x.nst.num := num_of hls.fix
  have hN1 : 1 ≤ x.nst.num := hnum ▸ hls.memo.2.pos
  have hN : x.nst.num < 2 ^ 16 := hnum ▸ hls.memo.2.ok.num
  have hlo := key_lo64 (x := x) hN1 hN hh32 hc0
  have hhi := key_hi_toNat (x := x) hN1 hN hh32 hc0
  rw [← hnum] at hhi
  have hrdi := absApp_hi (us := ls.img.us) (rfl : t.regs.rdi.toBitVec.toNat = hOf t) hw2 ha32.2.2
  have hb2 : t.regs.rdi.toBitVec.toNat + 2 < ls.img.us.length := by unfold hOf at hlen3; lia
  have hbA : (BitVec.setWidth 64 (ls.img.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      ls.img.us.length := by rw [hrdi]; lia
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem3, Pushed3, LSCells, LiftCells, Wn.NumCells, StoreCells2, HotCellsApp2, HotCells]
  rw [absApp_split32' _ (by lia) hd64]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, -⟩ := stack_top hstk (n := 24) (by lia)
  rw [← hsp] at hrs
  rw [ht]
  xnormt
  refine absApp_rd16 s.regs.rsp.toBitVec (keyOf x t) (by xent) (fun hrd16 => ?_)
  refine absApp_rd20 s.regs.rsp.toBitVec (keyOf x t) (by xent) (fun hrd20 => ?_)
  as_aux_lemma =>
    xstep 4
    rw [hlo]
    xrun hk
    ·
      have hz := ‹ls.img.us.getD _ 0#32 &&& 2048#32 = 0#32›
      rw [hrdi] at hz
      have hcT : absTCut ls.st x.d a = true := hcutI.1 hz
      xcut (.appA f a s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
          hacc, hwA, hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, h1, ?_, ?_, ?_, rfl, Ext.refl _, hdf', hls⟩
        · simp only [BitVec.toNat_setWidth]; lia
        · rw [hrdi]; exact awrE_tcut hcT
        · rw [hrdi]; exact ha32.2.2
      · simp only [Mem3, Pushed3, LSCells, LiftCells, Wn.NumCells, StoreCells2, HotCellsApp2, HotCells]
        rw [absApp_split32' _ (by lia) hd64, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hnz := ‹(ls.img.us.getD _ 0#32 &&& 2048#32 == 0#32) = false›
      rw [hrdi] at hnz
      have hcF : absTCut ls.st x.d a = false := by
        cases hb : absTCut ls.st x.d a
        · rfl
        · exfalso
          have h0 := hcutI.2 hb
          rw [h0] at hnz
          exact absurd hnz (by decide)
      refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callHeW (x := AbnArgs.sub x ls) (F := ?F) (by xtgt) (hc.go32 (by lia)) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F =>
        exact ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ pl) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [absGnHC, AbnArgs.sub, StoreCells2, HotCellsApp2, HotCells, LiftCells, Wn.NumCells, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [absGnHC, AbnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, hd32, hk32, by rw [hrdi]; exact ha32.2.2,
          by rw [hrdi]; exact hda, by rw [hhi]; exact hc0, by rw [hrdi]; exact absHCut_false hcF (absHCut_8 hcut), hls.len, hnw, hls.memo,
          hls.stamps, ⟨hlim.1, hlim.2.1, by lia⟩, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [absGnHC, AbnArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact absApp_stk32 hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        exact fun _ _ _ h => Runs.done (Or.inl (Or.inr (h.up hls h14 h15 hrdi hhi (fun _ hl => AbsLeft.app2 hiok.wf hv h1 hl)
          (fun A => ConLecheX86.F2.Prove.Walk.Whole.up3 hlim.2.2 hd64 ht rfl A))))
      case hret =>
        intro s' _
        refine absApp_openE fun st' => absApp_openE fun img' => absApp_openE fun vi' => absApp_openE fun ws' => absApp_openE fun nst' =>
          absApp_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive', hfix'⟩ := hφ
        simp only [AbnArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hhi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hda hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive' hfix'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [AbnArgs.sub, LiftCells, Wn.NumCells, callEntry, Reg64s.get64, Reg64s.set64]
        refine absApp_rd16 s.regs.rsp.toBitVec (keyOf x t) (by xent) (fun hrd16' => ?_)
        xrun hk
        refine X86WP.Loop.exit_cut (C := cuts V mk dd x pl R ra t)
          (.appA f a s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', ws', nst'⟩) rfl (fun m hm => ⟨?_, ?_, ?_⟩)
        · rw [cuts_pre_appA]
          refine ⟨⟨⟨?_, ?_, ?_, ?_, rfl, hkept, hal, hlim1, hdd, hlim, hr13, hd32, hk32, hh32, hc0, hhd, hcut,
            hacc, hwA, hnw, hstk, hiok, hd64⟩, ?_, ?_⟩, hv, h1, ?_, ?_, ?_, ?_, hX, isSome_ext hX hdf', hOK⟩
          · xnormt; exact hsp
          · xnormt; exact h13
          · xnormt; exact h14
          · xnormt; exact h15
          · xnormt; exact hbx
          · xnormt; exact hbp
          · xnormt; simp only [BitVec.toNat_setWidth]; lia
          · xnormt
            rw [hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · xnormt; simp only [BitVec.toNat_setWidth]; lia
          · xnormt; rw [hlo]
        · rw [cuts_mem_appA]
          simp only [Mem3, Pushed3, LSCells, LiftCells, Wn.NumCells]
          rw [absApp_split32' _ (by lia) hd64, ← h14, ← h15, ht]
          xnormt
          xsep hm
        · rw [cuts_meas_appA]; lia

end ConLecheX86.F2.Prove.Walk.AbsGnH
