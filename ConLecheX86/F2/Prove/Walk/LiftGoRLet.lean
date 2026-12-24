import ConLecheX86.F2.Prove.Walk.LiftGoStep
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Link2
import X86WP.Mech.Conseq
import ConLecheX86.Prove.Walk.LiftGoRLet
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LiftCode

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_letB {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' v' : Nat) (st1 st2 : Store)
    (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.letB ty v b ty' v' st1 st2 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12, hr3, hb32, hx1, hx2, hd1, hd2, hty32, hv32, hls⟩ := hpre
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB hwP
  have h48 : 48 + mk ≤ dd := by lia
  have hmk := Contract.Meets.mono_room hc.lett (d' := dd - 48) (by lia) (by lia)
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ (by lia) hd64]
  have e_ty : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; rw [h12]; lia
  have e_v : (s.regs.r12.toBitVec >>> 32).toNat = v' := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h12]; lia
  have e_b : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hwf hv
  obtain ⟨hwf1, hX1, -⟩ := lwE_grows' hwf hkt hr1
  obtain ⟨hwf2, hX2, -⟩ := lwE_grows' hwf1 (isSome_ext hX1 hkv) hr2
  obtain ⟨-, -, hd3⟩ := lwE_grows' hwf2 (isSome_ext (Ext.trans hX1 hX2) hkb) hr3
  have hstk' : StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact letB_stk hstk (by lia) hd64
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    exact StoreAcc2.of_grow ⟨hwS, hwB, hwA', hwL, hwP⟩ hls.grow
  as_aux_lemma =>
    xrun hk
    xcallHe hmk with (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V) (frame := Fc)
    case Fc =>
      exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec)) ∗
        ((((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
          ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ls.ws)) ∗ R))
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, StoreCells2, HotCellsApp2, HotCells]
      xent
    case hal => exact hal'
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [e_ty, e_v, e_b]
      exact ⟨hls.img, hls.vok, hd1, hd2, hd3⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      exact ⟨hsacc, by rw [h14]; exact hls.vacc, trivial⟩
    case hstk => exact hstk'
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, -, he14, he15, hedf, hek⟩ := hends
      exact Runs.done (Or.inl (go_end ⟨Or.inr (Or.inr ha), he14.trans h14, he15.trans h15, hedf, kept_trans hkept hek⟩
        (letB_any3 hm') (SepProp.entails_refl _)))
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
      refine letB_wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk hva'
      rw [e_ty, e_v, e_b] at hmk
      have hk3 := kids_lt hwf hv
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk3
      have hlw : lw x.amount (hOf t) (cOf t) x.st = some (s'.regs.rax.toBitVec.toNat, st') := by
        rw [lw_letE_run hv hk3.1 hk3.2.1 hk3.2.2 hcc hr1 hr2 hr3]; exact hmk
      obtain ⟨et, het⟩ := Option.isSome_iff_exists.1 hd1
      obtain ⟨ev, hev⟩ := Option.isSome_iff_exists.1 hd2
      obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.1 hd3
      obtain ⟨-, hXm, hdec⟩ := ConLecheX86.Link.mkLetE2_spec hls.img.wf het hev heb hmk
      have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (kid_facts2 hok' hdec').2.2
      have hls' := LS.OK.after_mk hls hXm hok' hvok' (by rw [← h14]; exact hva') hgr
      xrun hk
      xcut (.out s'.regs.rax.toBitVec.toNat ⟨st', img', vi', ls.ws⟩)
      · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
          hstk, hiok, hd64⟩, hlw, rfl, h32, hls'⟩
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ (by lia) hd64]
        simp only [StoreCells2, HotCellsApp2, HotCells] at hm
        xsep hm

omit [XHost] in
/-- The units of a viewed letE node in any image grown from the image of its store: unit `h + 2`
is `ty`, unit `h + 3` is `v`, unit `h + 6` is `b`, all eight units inside the arena. -/
theorem letB_words {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img')
    {h ty v b : Nat} (hv : st.viewE? h = some (.letE ty v b)) :
    img'.us.getD (h + 2) 0 = BitVec.ofNat 32 ty ∧ img'.us.getD (h + 3) 0 = BitVec.ofNat 32 v ∧
      img'.us.getD (h + 6) 0 = BitVec.ofNat 32 b ∧ h + 8 ≤ img'.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨-, hf, hlen, h32⟩ := node_words hok hv
  have hn : st.node? h = some (.e (.letE ty v b)) := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hsp := (hok.wf2.span h ent hent).2
  rw [hev] at hsp
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false, Handle] at hsp hlen h32
  have htop := hok.top
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hok.wf hv
  have ht32 := (kid_facts2 hok hkt).2.2
  have hv32 := (kid_facts2 hok hkv).2.2
  have hb32 := (kid_facts2 hok hkb).2.2
  obtain ⟨f1, f3⟩ := hf
  obtain ⟨u2, u3⟩ := u64At_pack f1 ht32 hv32
  obtain ⟨u6, -⟩ := u64At_pack f3 hb32 (by decide)
  refine ⟨by rw [hg.old (h + 2) (by lia)]; exact u2, by rw [hg.old (h + 3) (by lia)]; exact u3,
    by rw [hg.old (h + 6) (by lia)]; exact u6, by rw [hg.len]; lia, h32⟩

set_option maxHeartbeats 4000000 in
theorem r_letV {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.letV ty v b ty' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12, hr2, hv32, hx1, hd1, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, hkb⟩ := kids_letE hwf hv
  obtain ⟨hwf1, -, -⟩ := lwE_grows' hwf hkt hr1
  obtain ⟨-, -, hdv'⟩ := lwE_grows' hwf1 (isSome_ext (lwE_grows' hwf hkt hr1).2.1 hkv) hr2
  have hdb := isSome_ext hls.ext hkb
  obtain ⟨vb, hvb⟩ := view_of_isSome hdb
  have hlbr := range_half hls.img hvb
  have hb32 := kid_facts2 hls.img hdb
  have hty32 := (kid_facts2 hls.img hd1).2.2
  obtain ⟨-, -, hw6, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have h12' : (s.regs.r12.toBitVec ||| s.regs.rdi.toBitVec <<< 32).toNat = ty' + s.regs.rdi.toBitVec.toNat * 2 ^ 32 := by
    rw [letB_or _ _ (by lia) hv32, h12]
  have hj8 : s.regs.rbx.toBitVec.toNat + 8 ≤ ls.img.us.length := by rw [hbx]; exact hlen8
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b := by
    rw [hbx]; exact unit_val hw6 hb32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr b := by
    rw [hrdi, rng64u]; exact hlbr
  have hrsi : (s.regs.rbp.toBitVec + 1#64).toNat = cOf t + 1 := by
    have hc' : cOf t < 65535 := hcc
    rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 24 6 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)) (by rw [hrdi]; have h1 := hb32.2.1; lia)
    xrun hk
    ·
      have hcE := edge_depth hbp hcc ‹_›
      xcut (.lettE ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls)
      · exact ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hcE, hr1, hr2, h12', hx1, hd1, hdv', hty32, hv32, hls⟩
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hc1 : cOf t + 1 < satLbr := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65535#64 = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hrsi] at h
        exact h
      have hle : ls.st.lbr b ≤ cOf t + 1 := by
        have h := ‹(s.regs.rbp.toBitVec + 1#64).ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcT : lbrCut ls.st b (cOf t + 1) = true := by rw [cut_iff hc1]; exact decide_eq_true hle
      xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12', ?_, ?_, hx1, Ext.refl _, hd1, hdv', hty32, hv32,
          hls⟩
        · rw [hrdi]; exact lwE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hc1 : cOf t + 1 < satLbr := by
        have h := ‹BitVec.ult (s.regs.rbp.toBitVec + 1#64) 65535#64 = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hrsi] at h
        exact h
      have hlt : cOf t + 1 < ls.st.lbr b := by
        have h := ‹(s.regs.rbp.toBitVec + 1#64).ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcF : lbrCut ls.st b (cOf t + 1) = false := by
        rw [cut_iff hc1]; exact decide_eq_false (Nat.not_le.mpr hlt)
      xcallHe (hc.go h48) with (LiftArgs.sub x ls) (frame := Fc)
      case Fc =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [liftGoC, LiftArgs.sub, StoreCells2, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, ham, by rw [hrdi]; exact hb32.2.2, by rw [hrdi]; exact hdb,
          by rw [hrsi]; exact hc1, by rw [hrdi, hrsi]; exact hcF, hls.len, hnw, hls.memo, hls.stamps, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun ws' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [LiftArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hdb hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LiftArgs.sub, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' s.regs.rdi.toBitVec.toNat st1 ls.st ⟨st', img', vi', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12', ?_, ?_, Ext.trans hx1 hX, hX,
            isSome_ext hX hd1, isSome_ext hX hdv', hty32, hv32, hOK⟩
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LiftCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of `lift_go__let_e`**: the body at the depth `satLbr`. A body whose stored range is known is taken as it is; else
`lift_go_e` is asked at the reservation `dd - 48` and answers the body itself; then the cut `lift_go__let_b`. -/
theorem r_lettE {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b ty' v' : Nat) (st1 : Store) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.lettE ty v b ty' v' st1 ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hcE, hr1, hr2, h12, hx1, hd1, hd2, hty32, hv32, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨-, -, hkb⟩ := kids_letE hwf hv
  have hdb := isSome_ext hls.ext hkb
  obtain ⟨vb, hvb⟩ := view_of_isSome hdb
  have hlbr := range_half hls.img hvb
  have hl16 : ls.st.lbr b < 2 ^ 16 := by
    rw [← hlbr]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  have hb32 := kid_facts2 hls.img hdb
  obtain ⟨-, -, hw6, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have hj8 : s.regs.rbx.toBitVec.toNat + 8 ≤ ls.img.us.length := by rw [hbx]; exact hlen8
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b := by
    rw [hbx]; exact unit_val hw6 hb32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr b := by
    rw [hrdi, rng64u]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 24 6 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)) (by rw [hrdi]; have h1 := hb32.2.1; lia)
    xrun hk
    ·
      have hcT := edge_cut hl16 (edge_known hlbrv ‹_›)
      xcut (.letB ty v b ty' v' st1 ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12, ?_, ?_, hx1, Ext.refl _, hd1, hd2, hty32, hv32, hls⟩
        · rw [hrdi, hcE]; exact lwE_cut hcT
        · rw [hrdi]; exact hb32.2.2
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      xcallHe (hc.edge h48) with (⟨ls.st, ls.img, x.amount, ls.ws, x.wbase, x.gen, x.lim⟩ : LiftEArgs) (frame := Fc)
      case Fc =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
          V.cells s.regs.r14.toBitVec ls.vi ∗ R
      case hd => lia
      case hmem =>
        simp only [liftGoEC, StoreCells2, LiftCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [liftGoEC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, by rw [hrdi]; exact hb32.2.2, by rw [hrdi]; exact hdb, hls.len, hnw, hls.memo, hls.stamps,
          by lia, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [liftGoEC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        simp only [liftGoEC]
        refine letB_openE fun ws' => letB_pure fun hφ => ?_
        obtain ⟨hrax, hstable, hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrax hstable
        rw [hrdi] at hstable
        have hOK := LS.OK.after_edge hls hlen' hmemo' hst' hlive'
        have hrb : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = b := by
          rw [hrax]
          have h := hrdi
          have hb := hb32.2.2
          simp only [BitVec.toNat_setWidth] at h ⊢
          lia
        simp only [LiftCells, StoreCells2, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letB ty v b ty' v' st1 ls.st ⟨ls.st, ls.img, ls.vi, ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hr2, h12, ?_, ?_, hx1, Ext.refl _, hd1, hd2, hty32, hv32, hOK⟩
          · rw [hrb, hcE]; exact lwE_edge (fun _ => hstable)
          · rw [hrb]; exact hb32.2.2
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_letT {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat) (ls : LS V) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.letT ty v b ls) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, hty32, hls⟩ := hpre
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, -⟩ := kids_letE hwf hv
  obtain ⟨-, -, hdt'⟩ := lwE_grows' hwf hkt hr1
  have hdv := isSome_ext hls.ext hkv
  obtain ⟨vv, hvv⟩ := view_of_isSome hdv
  have hlbr := range_half hls.img hvv
  have hv32 := kid_facts2 hls.img hdv
  obtain ⟨-, hw3, -, hlen8, hh32'⟩ := letB_words hiok hls.grow hv
  have hrsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have h48 : 48 ≤ dd := by lia
  have h12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hj8 : s.regs.rbx.toBitVec.toNat + 8 ≤ ls.img.us.length := by rw [hbx]; exact hlen8
  have hrdi : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = v := by
    rw [hbx]; exact unit_val hw3 hv32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (ls.img.us.getD
      (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat
      0#32 >>> 16)))).toNat = ls.st.lbr v := by
    rw [hrdi, rng64u]; exact hlbr
  have hacc2 := StoreAcc2.of_grow hacc hls.grow
  obtain ⟨hwS, hwB, -, -, -⟩ := StoreAcc2.of_grow hacc hls.grow
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
  rw [← h14, ← h15]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht]
  xnormt
  rw [letB_room _ h48 hd64]
  as_aux_lemma =>
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := ls.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rbx.toBitVec 12 3 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (ls.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)) (by rw [hrdi]; have h1 := hv32.2.1; lia)
    xrun hk
    ·
      have hle : ls.st.lbr v ≤ cOf t := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcT : lbrCut ls.st v (cOf t) = true := by rw [cut_iff hcc]; exact decide_eq_true hle
      xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ls)
      · refine ⟨⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
          hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_, Ext.refl _, hdt', hls⟩
        · rw [hrdi]; exact lwE_cut hcT
        · rw [hrdi]; exact hv32.2.2
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2]
        rw [← h14, ← h15, ht]
        xnormt
        rw [letB_room _ h48 hd64]
        xsep hm
    ·
      have hlt : cOf t < ls.st.lbr v := by
        have h := ‹s.regs.rbp.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hbp] at h
        exact h
      have hcF : lbrCut ls.st v (cOf t) = false := by
        rw [cut_iff hcc]; exact decide_eq_false (Nat.not_le.mpr hlt)
      xcallHe (hc.go h48) with (LiftArgs.sub x ls) (frame := Fc)
      case Fc =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ keyOf t) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [liftGoC, LiftArgs.sub, StoreCells2, LiftCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hls.img, hls.vok, by rw [h13]; exact hr13, ham, by rw [hrdi]; exact hv32.2.2, by rw [hrdi]; exact hdv,
          by rw [hbp]; exact hcc, by rw [hrdi, hbp]; exact hcF, hls.len, hnw, hls.memo, hls.stamps, hlim, ?_⟩
        intro _
        have e : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]
        lia
      case hacc =>
        simp only [liftGoC, LiftArgs.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc2, hls.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8#64)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun ws' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [LiftArgs.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlive' hmemo' hgr'
        rw [hrdi, hbp] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hls hdv hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LiftArgs.sub, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xcut (.letV ty v b s.regs.rdi.toBitVec.toNat ls.st ⟨st', img', vi', ws'⟩)
        · refine ⟨⟨⟨hsp, h13, h14, h15, rfl, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA,
            hnw, hstk, hiok, hd64⟩, hbx, hbp⟩, hv, hr1, h12', ?_, ?_, hX, isSome_ext hX hdt', hOK⟩
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LiftCells]
          rw [← h14, ← h15, ht]
          xnormt
          rw [letB_room _ h48 hd64]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_lett {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hc : Callees V mk dd)
    (x : LiftArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Nat)
    (hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x)) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) (.lett ty v b) := by
  xenter hk
  obtain ⟨hF, hdi, hsi, hbx, hbp, h12, hv⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64⟩ := id hF
  have h48 : 48 ≤ dd := by lia
  have hwf := hiok.wf
  obtain ⟨hkt, hkv, -⟩ := kids_letE hwf hv
  obtain ⟨vt, hvt⟩ := view_of_isSome hkt
  have hlbr := range_half hiok hvt
  have ht32 := kid_facts2 hiok hkt
  obtain ⟨hw2, -, -, hlen8, hh32'⟩ := letB_words hiok (Grow2.refl _) hv
  have hrdi0 : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hj8 : s.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hrdi0]; exact hlen8
  have hrdi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = ty := by
    rw [hrdi0]; exact unit_val hw2 ht32.2.2
  have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat
      0#32 >>> 16)))).toNat = x.st.lbr ty := by
    rw [hrdi, rng64u]; exact hlbr
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have htl := ht32.2.1
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB hwP
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
  have e40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40] at hrs hws
  simp only [Mem2, Pushed2, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
  rw [ht, rLett_split _ h48 hd64, ← h14, ← h15]
  xnormt
  as_aux_lemma =>
    xstep 6
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hwB (fun hU => ?_)
    obtain ⟨rk, ak⟩ := hU.unit s.regs.rdi.toBitVec 8 2 rfl (by lia)
    obtain ⟨rkh, akh⟩ := hU.high (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)) (by rw [hrdi]; lia)
    xrun hk
    ·
      have hle : x.st.lbr ty ≤ cOf t := by
        have h := ‹s.regs.rsi.toBitVec.ult _ = false›
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcT : lbrCut x.st ty (cOf t) = true := by rw [cut_iff hcc]; exact decide_eq_true hle
      xcut (.letT ty v b (LS.ofArgs x))
      · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, hdf, hkept, hal,
          hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64⟩, hrdi0, hrsi⟩, hv, ?_,
          ?_, hE⟩
        · rw [hrdi]; exact lwE_cut hcT
        · rw [hrdi]; exact ht32.2.2
      · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
        rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
        xnormt
        xsep hm
    ·
      have hlt : cOf t < x.st.lbr ty := by
        have h := ‹s.regs.rsi.toBitVec.ult _ = true›
        simp only [BitVec.ult, decide_eq_true_eq] at h
        rw [hlbrv, hrsi] at h
        exact h
      have hcF : lbrCut x.st ty (cOf t) = false := by
        rw [cut_iff hcc]; exact decide_eq_false (Nat.not_le.mpr hlt)
      rw [rLett_join _ h48 hd64]
      xcallHe (hc.go h48) with (LiftArgs.sub x (LS.ofArgs x)) (frame := Fc)
      case Fc =>
        exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf t) ∗ (s.regs.rsp.toBitVec ↦₆₄ slotAddr x t) ∗ R
      case hd => lia
      case hmem =>
        simp only [liftGoC, LiftArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          LiftCells, StoreCells2, HotCellsApp2, HotCells]
        xnormt
        xent
      case hal => rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [liftGoC, LiftArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hE.vok, by rw [h13]; exact hr13, ham, by rw [hrdi]; exact ht32.2.2, by rw [hrdi]; exact hkt,
          by rw [hrsi]; exact hcc, by rw [hrdi, hrsi]; exact hcF, hE.len, hnw, hE.memo, hE.stamps, hlim, ?_⟩
        intro hl
        have : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        lia
      case hacc =>
        simp only [liftGoC, LiftArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hE.vacc, hwA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 24#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact letB_stk hstk (by lia) hd64
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s' _
        refine letB_openE fun st' => letB_openE fun img' => letB_openE fun vi' => letB_openE fun ws' =>
          letB_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hmemo', hst', hlive'⟩ := hφ
        simp only [LiftArgs.sub, LS.ofArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        simp only [LiftArgs.sub, LS.ofArgs] at hlive' hmemo' hgr'
        rw [hrdi, hrsi] at hrun
        rw [h14] at hvacc'
        obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hkt hrun hok' hvok' hvacc' hgr' hlen' hmemo' hst' hlive'
        have hr32 := (kid_facts2 hok' hdr).2.2
        simp only [LiftArgs.sub, LS.ofArgs, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64,
          Reg64s.set64]
        xrun hk
        xcut (.letT ty v b ⟨st', img', vi', ws'⟩)
        · refine ⟨⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h13, h14, h15, rfl, hkept, hal,
            hlim1, hdd, hlim, hr13, ham, hh32, hcc, hhd, hcut, hacc, hwA, hnw, hstk, hiok, hd64⟩, hrdi0, hrsi⟩, hv,
            ?_, ?_, hOK⟩
          · rw [lwE_go hcF, hrun]
            simp only [BitVec.toNat_setWidth]
            rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
          · simp only [BitVec.toNat_setWidth]; lia
        · simp only [Mem5, Pushed5, LSCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          rw [← hbx, ← hbp, ← h12, ← h14, ← h15, ht]
          xnormt
          rw [rLett_join _ h48 hd64]
          xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGo
