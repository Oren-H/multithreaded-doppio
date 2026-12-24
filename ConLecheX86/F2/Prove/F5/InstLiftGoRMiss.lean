import ConLecheX86.Prove.F5.InstLiftGoRMiss
import ConLecheX86.F2.Prove.F5.InstLiftGoRBvar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

/-- The text's range read of a viewed node `f`: the header's `lbr`, below `2^16`. -/
theorem ig_range {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {f : Nat} {v : NodeE}
    (hv : st.viewE? f = some v) (hf : f < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD (BitVec.ofNat 64 f).toNat 0#32 >>> 16))) =
      BitVec.ofNat 64 (st.lbr f) ∧ st.lbr f < 2 ^ 16 := by
  have hr : ConLecheX86.Prove.Store.fld (hdrAt img.us f) 16 16 = st.lbr f := Walk.LiftGo.range_half hok hv
  have hfn : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  simp only [ConLecheX86.Prove.Store.fld, hdrAt] at hr
  have hlt : st.lbr f < 2 ^ 16 := by rw [← hr]; exact Nat.mod_lt _ (by decide)
  refine ⟨?_, hlt⟩
  apply BitVec.eq_of_toNat_eq
  rw [hfn, show (0#32 : BitVec 32) = 0 from rfl]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hr ⊢
  lia

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V) (pl : BitVec 64)
    (R : SepProp) (ra : Int64) (t : MachineData) (cal : Callees V mk dd) :
    (cuts V mk dd x pl R ra t).Region (OutW V mk dd x R ra t) .miss := by
  xenter hk
  obtain ⟨⟨hF, hdi, hsi, hbx, hbp, h12⟩, hdx, hcx, hrax, v, hv, hn1⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hlim1, hlimr, hlim48, hh32, hc, hhd, hcut, hacc, hwA, hnw,
    hstk, hiok, hd64, htop, hcs, hracc, hargs, hacc0⟩ := id hF
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]; simp
  obtain ⟨-, hvok, -, -, -, -, -, -, hwl, -, hmo, hsl, -, -⟩ := id hargs
  obtain ⟨-, hvacc, -, -⟩ := id hacc0
  obtain ⟨hrs, hws⟩ := il_stack_top hstk (n := 40) (by lia)
  rw [ht] at hrs hws
  obtain ⟨-, hfw, hnl, -⟩ := Walk.LiftGo.node_words hiok hv
  have hws32 : x.img.us.length ≤ 2 ^ 32 := hiok.arena.len ▸ hiok.wf2.cap_le
  obtain ⟨-, hh3, -⟩ := kid_facts2 hiok hhd
  have hw2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by
    have : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hh3
    rw [hdi]; lia
  rw [← h14] at hacc
  rw [← h15] at hacc
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id hacc
  simp only [Mem0, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [ht, ig_region5 _ (by lia) hd64, ← h14, ← h15]
  as_aux_lemma =>
    xrun hk
    ·
      have hn5 := il_tag_not hiok hv (n := 5) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      as_aux_lemma =>
        xcut .notapp
        · exact ⟨il_frame hc (by rw [ht]) h13 h14 h15 hdf hkept hal hlim1 hargs hacc0 hstk hd64, hdi, hsi, hbx,
            hbp, h12, hrax, v, hv, hn1, hn5⟩
        · simp only [Mem2, Pushed2, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [ht, ig_region3 _ (by lia) hd64, ← h14, ← h15, ← hdx, ← hcx]
          xsep hm
    ·
      have h5 := il_tag_is hiok hv (n := 5) (by lia) (by rw [← il_tag_hdr, ← hrax]; assumption)
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp [tagOf] at h5 ⊢
      have hfa : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := by rw [hdi]; exact hfw.1
      obtain ⟨kf, ka⟩ := Walk.kids_app hiok.wf hv
      obtain ⟨-, hfl, hf32⟩ := kid_facts2 hiok kf
      obtain ⟨-, hal', ha32⟩ := kid_facts2 hiok ka
      have hrdi' : BitVec.setWidth 64 (BitVec.ofNat 32 f) = BitVec.ofNat 64 f := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      rw [hfa, hrdi']
      have hfn : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      have hfl' : (BitVec.ofNat 64 f).toNat < x.img.us.length := by rw [hfn]; lia
      obtain ⟨vf, hvf⟩ := view_of_isSome kf
      obtain ⟨hrng, hlb⟩ := ig_range hiok hvf hf32
      have hlbN : (BitVec.ofNat 64 (x.st.lbr f)).toNat = x.st.lbr f := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      have hrd := il_ret_rd (ht ▸ hstk : StackAt dd s.regs.rsp.toBitVec)
      xrun hk
      ·
        have hle : s.regs.rsi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32
            (BitVec.setWidth 16 (x.img.us.getD (BitVec.ofNat 64 f).toNat 0#32 >>> 16)))) = false := by assumption
        rw [hrng] at hle
        have hcf : lbrCut x.st f (cOf t) = true := by
          rw [LiftGo.cut_iff hc]
          have := il_ult_false hle
          rw [hlbN, hsi] at this
          simp only [cOf, decide_eq_true_eq]; exact this
        as_aux_lemma =>
          xcut (.appF f a (LS.ofArgs x))
          · exact ⟨⟨il_frame hc (by rw [ht]) h13 h14 h15 hdf hkept hal hlim1 hargs hacc0 hstk hd64, by rw [hdi],
              by rw [hsi]⟩, hv, by rw [hfn, ilwE_cut hcf] <;> rfl, by rw [hfn]; exact hf32,
              ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hwl, hmo, hsl, fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩⟩
          · simp only [Mem5, Pushed5, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            rw [ht, ← h14, ← h15, ← hdx, ← hcx, ← hbx, ← hbp, ← h12]
            xsep hm
      ·
        have hgt : s.regs.rsi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32
            (BitVec.setWidth 16 (x.img.us.getD (BitVec.ofNat 64 f).toNat 0#32 >>> 16)))) = true := by assumption
        rw [hrng] at hgt
        have hcf : lbrCut x.st f (cOf t) = false := by
          rw [LiftGo.cut_iff hc]
          simp only [BitVec.ult, decide_eq_true_eq, hlbN] at hgt
          rw [hsi] at hgt
          simp only [cOf, decide_eq_false_iff_not, Nat.not_le]; exact hgt
        have h48 : 48 ≤ dd := by lia
        rw [ig_go_room _ h48 hd64]
        refine wpS_callD ?htgt (cal.go h48) (x := x) (F := ?F) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
        case htgt => xtgt
        case F => exact ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
        case hd => lia
        case hmem =>
          simp only [instLiftGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, ILCells,
            ILRange, StoreCells2, HotCellsApp2, HotCells]
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          xent
        case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [← ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => exact hdf
        case hacc => exact ⟨hacc, by rw [h14]; exact hvacc, ⟨hwA.1, by rw [h14]; exact hwA.2⟩, hracc⟩
        case hstk =>
          show StackAt (dd - 48) (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact ig_call48 (by rw [show dd - 48 + 48 = dd by lia, ← ht]; exact hstk) (by lia)
        case hargs =>
          simp only [instLiftGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hiok, hvok, by rw [hfn]; exact hf32, by rw [hfn]; exact kf, by rw [hsi]; exact Or.inl hc,
            by rw [hfn, hsi]; exact hcf, htop, hcs, hwl, hnw, hmo, hsl, hlim48, ?_⟩
          intro hl
          have e1 : (s.regs.rsp.toBitVec - 40#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
            rw [← ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [e1] at hl ⊢
          lia
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (il_go_end (GiveUpAt.trans (t := t) hends h14 h15 hkept)
            (ig_any_absorb (ig_any_absorb (ig_any_absorb (ig_any_absorb (ig_any_absorb (ig_any_absorb hm'))))))
            (SepProp.entails_refl _)))
        case hway =>
          intro m' ra' st hw
          exact Runs.done (Or.inl (Or.inr (LiftOwn.up (ls := LS.ofArgs x) hw ⟨hiok, hvok, hvacc, Grow2.refl _, Ext.refl _, hwl, hmo, hsl, fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩ h48 hd64 h14 h15 hkept (by show s.regs.rsp.toBitVec - 40#64 = _; rw [ht]) hfn (by show s.regs.rsi.toBitVec.toNat = _; rw [hsi]) (frame_top ht)
            (fun _ hx2 _ e => back_app1 hv hiok.wf hx2 hcf e))))
        case hret =>
          intro s' _
          refine ig_wpS_openE fun st' => ig_wpS_openE fun img' => ig_wpS_openE fun vi' => ig_wpS_openE fun gen' =>
            ig_wpS_openE fun ws' => ig_wpS_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', hmo', hsl', hlv'⟩ := hφ
          simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun hvacc' hlv'
          rw [hfn, hsi] at hrun
          obtain ⟨hwf', hX, hdr⟩ := ilw_grows x.vs f _ x.st _ st' hiok.wf (il_vsOK hcs) kf hrun
          obtain ⟨-, -, hr32⟩ := kid_facts2 hok' hdr
          have hrdi2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
              s'.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]; lia
          xrun hk
          as_aux_lemma =>
            xcut (.appF f a ⟨st', img', vi', gen', ws'⟩)
            · exact ⟨⟨il_frame hc (by rw [ht]) h13 h14 h15 rfl hkept hal hlim1 hargs hacc0 hstk hd64, by rw [hdi],
                by rw [hsi]⟩, hv, by rw [hrdi2, ilwE_go hcf]; exact hrun, by rw [hrdi2]; exact hr32,
                ⟨hok', hvok', by rw [← h14]; exact hvacc', hgr, hX, hlen', hmo', hsl', hlv'⟩⟩
            · simp only [Mem5, Pushed5, LSCells, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
              rw [ht, ig_go_room _ h48 hd64, ← h14, ← h15, ← hdx, ← hcx, ← hbx, ← hbp, ← h12]
              simp only [StoreCells2, HotCellsApp2, HotCells, ILCells, ILRange] at hm ⊢
              xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
