import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Prove.Walk.LiftGoRMiss
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Ln
export ConLecheX86.F2.Prove.Walk.LiftGo (rMiss_tag)
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64)
    (hc : Callees V mk dd) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hge, i, hv⟩ := hpre
  obtain ⟨hok, hvok, h13, ham, hh32, hhd, hc0, hcut, hnw, hmemo, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.bvar i) := by rw [hrdi]; exact hv
  obtain ⟨hci, hi16⟩ := bvar_lt hok.wf hv' hcut hc0
  obtain ⟨-, hfo, hspan, -⟩ := node_words hok hv'
  have hfo' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfo.1
  have hspan' : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := hspan
  have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hge
  have hdd' := hdd hge'
  have hmk : mk ≤ dd := by lia
  have hbv := Contract.Meets.mono_room hc.bvar hmk hd64
  have hix : (s.regs.r13.toBitVec + u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat = i + x.amount := by
    rw [hfo', BitVec.toNat_add, BitVec.toNat_ofNat, h13, Nat.mod_eq_of_lt (by lia : i < 2 ^ 64)]
    lia
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc' hmemo
  have hlw : lw x.amount (hOf t) (cOf t) x.st = x.st.mkBVar2 (i + x.amount) := by
    have hcc : cOf t ≤ i := by rw [show cOf t = s.regs.rsi.toBitVec.toNat by rw [hsi]]; exact hci
    exact lw_bvar hv hcc
  rw [lnGoC_pre]
  simp only [LnCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xnormt
  as_aux_lemma =>
    xrun hk
    refine exit_runs (fun m hm' => ?_)
    refine jmp_tail hbv (C := lnGoC V mk dd) (x := x) (R := R) (ra := ra) (t := t)
      (y := (⟨x.st, x.img, x.vi⟩ : MkArgs2 V))
      (F := ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ Wn.NumCells s.regs.r14.toBitVec x.nst)
      ?hsp ?hsv ?hkp ?hdf ?hal ?hd ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends (fun _ hst => Or.inl (Or.inl hst))
    case hsp => exact hsp
    case hsv => exact ⟨hbx, hbp, h12, h13', h14, h15⟩
    case hkp => exact hkept
    case hdf => exact hdf
    case hal => exact hal
    case hd => lia
    case hargs => exact ⟨hok, hvok, trivial⟩
    case hacc => exact ⟨hacc, hvacc, trivial⟩
    case hstk => exact hstk
    case hm =>
      dsimp only
      simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, MachineData.noMem, StoreCells2, HotCellsApp2, HotCells,
        sepConj_emp]
      xsep hm'
    case hpost =>
      intro u
      simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, sepExists_sepConj]
      refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun hφ => ?_
      obtain ⟨hmk, hok', hvok', hvacc2, hgr, -⟩ := hφ
      rw [hix] at hmk
      have hX : Ext x.st st' := (ConLecheX86.Link.mkBVar2_spec hok.wf hmk).2.1
      have hrun : lw x.amount (hOf t) (cOf t) x.st = some (u.regs.rax.toBitVec.toNat, st') := by rw [hlw]; exact hmk
      rw [h14] at hvacc2
      have hls := LS.OK.after_mk hE hX hok' hvok' hvacc2 hgr
      refine entails_trans ?_ (post_of (mk := mk) (dd := dd) (t := t) (st := u) st' img' vi' x.nst
        ⟨hrun, hls.img, hls.vok, hls.vacc, hls.grow, hls.memo⟩)
      simp only [StoreCells2, HotCellsApp2, HotCells, LnCells, sepConj_emp]
      rw [← h14, ← h15]
      xent
    case hends =>
      intro a u h
      obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := h
      exact ⟨by rw [ha]; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64)
    (hc : Callees V mk dd) (x : LnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region (LnPost V mk dd x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hge, hrdx, hrcx, hal8, hnb⟩ := hpre
  obtain ⟨hok, hvok, h13, ham, hh32, hhd, hc0, hcut, hnw, hmemo, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hge
  have hdd' := hdd hge'
  have h48 : 48 ≤ dd := by lia
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc' hmemo
  have hal_t : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hsp]; exact hal
  have hdd_t : t.regs.rsp.toBitVec.toNat + 48 + mk ≤ dd + x.lim.toNat := by rw [← hsp]; exact hdd'
  have hr13_t : t.regs.r13.toBitVec.toNat = x.amount := by rw [← h13']; exact h13
  have hh32_t : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [← hdi]; exact hh32
  have hc_t : t.regs.rsi.toBitVec.toNat < satLbr := by rw [← hsi]; exact hc0
  have hhd_t : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome := by rw [← hdi]; exact hhd
  have hcut_t : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = false := by
    rw [← hdi, ← hsi]; exact hcut
  have hacc_t : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := by rw [← h14, ← h15]; exact hacc
  have hwA_t : Wn.NumAcc t.regs.r14.toBitVec := by rw [← h14]; exact hwA
  have hstk_t : StackOK dd t := by show StackAt dd t.regs.rsp.toBitVec; rw [← hsp]; exact hstk
  obtain ⟨v, hv⟩ := view_of_isSome hhd_t
  have htag := rMiss_tag hok hv
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
  rw [lnGoC_pre]
  simp only [LnCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, rMiss_split _ (by lia) hd64, rMiss_rest _ h48 hd64]
  xnormt
  have hax : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf (.e v)) := hal8.trans htag
  by_cases h5 : tagOf (.e v) = 5
  · obtain ⟨f, a, rfl⟩ := rMiss_v5 h5
    have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.app f a) := by rw [hdi]; exact hv
    obtain ⟨-, hfo, hspan, -⟩ := node_words hok hv'
    have hfo' : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 f := hfo.1
    have hspan' : s.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hspan
    have hka := kids_app hok.wf hv'
    obtain ⟨-, hfl3, hf32⟩ := kid_facts2 hok hka.1
    have hfl := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (n := f) (by decide : 0 < 3)) hfl3
    obtain ⟨vf, hvf⟩ := view_of_isSome hka.1
    have hlbr := range_half hok hvf
    have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f :=
      ConLecheX86.F2.Prove.F5.HLB.unit_val hfo' hf32
    have hlbrv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
        0#32 >>> 16)))).toNat = x.st.lbr f := by
      rw [hlo, ConLecheX86.F2.Prove.F5.HLB.rng64u]; exact hlbr
    rw [h5] at hax
    have hFr : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 → s'.regs.r13 = s.regs.r13 →
        s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
        Frame mk dd x t 40 s' := by
      intro s' e1 e2 e3 e4 e5 e6
      exact ⟨by rw [e1, hsp], e2.trans h13', e3.trans h14, e4.trans h15, e5, kept_trans hkept e6, hal_t, hge,
        hdd_t, hlim, hr13_t, ham, hh32_t, hc_t, hhd_t, hcut_t, hacc_t, hwA_t, hnw, hstk_t, hok, hd64⟩
    as_aux_lemma =>
      xrun hk
      ·
        rename_i _ hjbe
        have hle : x.st.lbr f ≤ cOf t := by
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hjbe
          rw [hlbrv, hrsi] at hjbe
          exact hjbe
        have hcT : lbrCut x.st f (cOf t) = true := by rw [cut_iff hc_t]; exact decide_eq_true hle
        xcut (.appF f a (LS.ofArgs x))
        · refine ⟨⟨hFr _ rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩, hrdi, hrsi⟩, hv, ?_, ?_, hE⟩
          · rw [hlo]; exact lwE_cut hcT
          · rw [hlo]; exact hf32
        · simp only [Mem5, Pushed5, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [← hsp, rMiss_split48 _ h48 hd64, ← hrdx, ← hrcx, ← hbx, ← hbp, ← h12, ← h14, ← h15]
          xnormt
          xsep hm
      ·
        rename_i _ hjbe
        have hlt : s.regs.rsi.toBitVec.toNat < x.st.lbr f := by
          simp only [BitVec.ult, decide_eq_true_eq] at hjbe
          rw [hlbrv] at hjbe
          exact hjbe
        have hcF : lbrCut x.st f s.regs.rsi.toBitVec.toNat = false := by
          rw [cut_iff hc0]; exact decide_eq_false (Nat.not_le.mpr hlt)
        have hcF' : lbrCut x.st f (cOf t) = false := by rw [← hrsi]; exact hcF
        refine Whole.wpS_callHeW (x := (LnArgs.sub x (LS.ofArgs x))) (F := ?F) (by xtgt) (hc.go h48) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
        case F =>
          exact ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
        case hd => lia
        case hmem =>
          simp only [lnGoC, LnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            LnCells, StoreCells2, HotCellsApp2, HotCells]
          xnormt
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => exact hdf
        case hargs =>
          simp only [lnGoC, LnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hok, hvok, h13, ham, by rw [hlo]; exact hf32, by rw [hlo]; exact hka.1, hc0, by rw [hlo]; exact hcF,
            hnw, hmemo, hlim, ?_⟩
          intro _
          have e : (s.regs.rsp.toBitVec - 40#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 48 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [e]
          lia
        case hacc =>
          simp only [lnGoC, LnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hacc, hvacc, hwA⟩
        case hstk =>
          show StackAt (dd - 48) (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact rMiss_stk hstk (by lia)
        case hend =>
          intro ra' a' s2 hends hm'
          exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
        case hway =>
          intro m' ra' st' hw
          exact Runs.done (Or.inl (Or.inr (kid_way hw hE h14 h15 (by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp]) h48 hd64 (a := s.regs.rdx.toBitVec) (b := s.regs.rcx.toBitVec) (c := s.regs.rbx.toBitVec) (d := s.regs.rbp.toBitVec) (e := s.regs.r12.toBitVec)
            (by unfold Five; rw [← hsp]; xent)
            (fun _ hl => by dsimp only [LS.ofArgs] at hl; rw [hlo, hrsi] at hl; exact left_app1 hv (kids_lt hok.wf hv f (by simp [Node.kids])) (kids_lt hok.wf hv a (by simp [Node.kids])) hcF' hka.1 hl))))
        case hret =>
          intro s2 _
          refine rBvar_openE fun st' => rBvar_openE fun img' => rBvar_openE fun vi' => rBvar_openE fun nst' =>
            rBvar_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc2, hgr', hmemo'⟩ := hφ
          simp only [LnArgs.sub, LS.ofArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc2 hmemo' hgr'
          rw [hlo] at hrun
          rw [h14] at hvacc2
          obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hka.1 hrun hok' hvok' hvacc2 hgr' hmemo'
          have hr32 := (kid_facts2 hok' hdr).2.2
          simp only [LnArgs.sub, LnCells, callEntry, Reg64s.get64, Reg64s.set64]
          xrun hk
          xcut (.appF f a ⟨st', img', vi', nst'⟩)
          · refine ⟨⟨hFr _ rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hrdi, hrsi⟩, hv, ?_, ?_, hOK⟩
            · rw [lwE_go hcF', ← hrsi, hrun]
              simp only [BitVec.toNat_setWidth]
              rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
            · simp only [BitVec.toNat_setWidth]; lia
          · simp only [Mem5, Pushed5, LSCells, LnCells]
            rw [← hsp, rMiss_split48 _ h48 hd64, ← hrdx, ← hrcx, ← hbx, ← hbp, ← h12, ← h14, ← h15]
            xnormt
            xsep hm
  · have hnot : ∀ v', x.st.viewE? (hOf t) = some v' → tagOf (.e v') ≠ 1 ∧ tagOf (.e v') ≠ 5 := by
      intro v' hv''
      have e : v' = v := by rw [hv] at hv''; exact (Option.some.inj hv'').symm
      subst e
      refine ⟨fun h1 => ?_, h5⟩
      obtain ⟨i, rfl⟩ := (rMiss_tag1 _).mp h1
      exact hnb i hv
    as_aux_lemma =>
      xstep 10
      ·
        xcut .notapp
        · exact ⟨⟨by show s.regs.rsp.toBitVec - 16#64 = _; rw [hsp], h13', h14, h15, hdf, hkept, hal_t, hge,
            hdd_t, hlim, hr13_t, ham, hh32_t, hc_t, hhd_t, hcut_t, hacc_t, hwA_t, hnw, hstk_t, hok, hd64⟩,
            hdi, hsi, hbx, hbp, h12, hal8, hge, hnot⟩
        · simp only [Mem2, Pushed2, LSCells, LnCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [← hsp, rMiss_rest _ h48 hd64, ← hrdx, ← hrcx, ← h14, ← h15]
          xnormt
          xsep hm
      ·
        rename_i he
        rw [hax] at he
        exact absurd (rMiss_tag_eq (by decide) he) h5

end ConLecheX86.F2.Prove.Walk.Ln
