import ConLecheX86.F2.Prove.Walk.CtxGoRMiss
import ConLecheX86.F2.Prove.Walk.CtxGnCuts
import ConLecheX86.F2.Prove.Walk.CtxGnC
import ConLecheX86.Prove.Walk.AbsGoRMiss
import ConLecheX86.F2.Prove.Walk.CtxGnStep
import ConLecheX86.F2.Prove.Walk.CtxGnBack
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGnCode

open ConLecheX86.F2.Prove.Walk.CtxGo (clE_go clE_cut clE_old cl_leaf cl_fvar_in cl_fvar_far cl_fvar_out cl_app_run cl_lam_run cl_forallE_run cl_letE_run cl_proj_run cl_app_same cl_lam_same
  cl_forallE_same cl_letE_same cl_proj_same internE2_self)
open ConLecheX86.F2.Prove.Walk.CtxGo (clE_grows' low_lt ClP.mono)

open ConLecheX86.F2.Prove.Walk.CtxGo (rMiss_tag8 rMiss_tag rMiss_fvt32 rMiss_cut rMiss_rest3 rMiss_split32 rMiss_stk32)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code_gn k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64)
    (hc : Callees V mk dd) (x : GnArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x pl R ra t).Region (GnOut V mk dd x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hrdx, hrcx, hal8, hnf⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc0, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc' hlen hmemo hst hk32.2.plc
  rw [ctxGnC_pre]
  simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xnormt
  as_aux_lemma =>
    xstep 3
    ·
      xend
      exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by ((repeat refine af_cons ?_); exact af_base _))
    have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
      rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
    have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hge
    have hdd' := hdd hge'
    have h48 : 48 ≤ dd := by lia
    have h32 : 32 ≤ dd := by lia
    have hal_t : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hsp]; exact hal
    have hdd_t : t.regs.rsp.toBitVec.toNat + 48 + mk ≤ dd + x.lim.toNat := by rw [← hsp]; exact hdd'
    have hr13_t : t.regs.r13.toBitVec.toNat = x.d + x.vs.length * 2 ^ 32 := by rw [← h13']; exact h13
    have hk32_t : x.vs.length < 2 ^ 32 ∧ Nest x.toCtxArgs t.regs.r14.toBitVec t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat := by rw [← h14, ← hdi, ← hsi]; exact hk32
    have hh32_t : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [← hdi]; exact hh32
    have hc_t : t.regs.rsi.toBitVec.toNat < 65534 := by rw [← hsi]; exact hc0
    have hhd_t : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome := by rw [← hdi]; exact hhd
    have hcut_t : fvCut x.st t.regs.rdi.toBitVec.toNat = false := by rw [← hdi]; exact hcut
    have hacc_t : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := by rw [← h14, ← h15]; exact hacc
    have hwA_t : WrOK x.wbase (8 * aWords) ∧ WrOK (t.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) := by rw [← h14]; exact hwA
    have hstk_t : StackOK dd t := by show StackAt dd t.regs.rsp.toBitVec; rw [← hsp]; exact hstk
    obtain ⟨v, hv⟩ := view_of_isSome hhd_t
    have htag := rMiss_tag hok hv
    obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
    rw [rMiss_split _ (by lia) hd64, rMiss_rest3 _ h32 hd64]
    xnormt
    have hax : BitVec.setWidth 8 s.regs.rax.toBitVec = BitVec.ofNat 8 (tagOf (.e v)) := hal8.trans htag
    by_cases h5 : tagOf (.e v) = 5
    · obtain ⟨f, a, rfl⟩ := rMiss_v5 h5
      have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.app f a) := by rw [hdi]; exact hv
      obtain ⟨-, hfo, hspan, -⟩ := node_words hok hv'
      have hfo' : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f := hfo.1
      have hspan' : s.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := by
        simp only [Node.units, Node.small, Node.words] at hspan; simpa using hspan
      have hka := kids_app hok.wf hv'
      obtain ⟨-, hfl, hf32⟩ := kid_facts2 hok hka.1
      have ha32 := (kid_facts2 hok hka.2).2.2
      obtain ⟨vf, hvf⟩ := view_of_isSome hka.1
      have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f :=
        unit_val hfo' hf32
      have hfvv : (x.img.us.getD
          (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
          0#32 &&& 256#32 = 0#32) ↔ fvCut x.st f = true := by
        rw [hlo]; exact rMiss_cut hok hvf
      rw [h5] at hax
      have hFr : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → s'.regs.r13 = s.regs.r13 →
          s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
          Frame mk dd x t 24 s' := by
        intro s' e1 e2 e3 e4 e5 e6
        exact ⟨by rw [e1, hsp], e2.trans h13', e3.trans h14, e4.trans h15, e5, kept_trans hkept e6, hal_t, hge,
          hdd_t, hlim, hr13_t, hd32, hk32_t, hh32_t, hc_t, hhd_t, hcut_t, hacc_t, hwA_t, hnw, hstk_t, hok, hd64⟩
      xrun hk
      ·
        have hlow : f < x.low.toNat := low_lt hlo ‹_›
        xcut (.appF f a (LS.ofArgs x))
        · refine ⟨⟨hFr _ rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩, hbx, hbp⟩, hv, ?_, ?_, hE⟩
          · rw [hlo]; exact clE_old hk32.2.low hlow
          · rw [hlo]; exact hf32
        · simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [← hsp, rMiss_split32 _ h32 hd64, ← hrdx, ← hrcx, ← h12, ← h14, ← h15]
          xnormt
          xsep hm
      ·
        rename_i _ hje
        have hcT : fvCut x.st f = true := hfvv.mp hje
        xcut (.appF f a (LS.ofArgs x))
        · refine ⟨⟨hFr _ rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩, hbx, hbp⟩, hv, ?_, ?_, hE⟩
          · rw [hlo]; exact clE_cut hcT
          · rw [hlo]; exact hf32
        · simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [← hsp, rMiss_split32 _ h32 hd64, ← hrdx, ← hrcx, ← h12, ← h14, ← h15]
          xnormt
          xsep hm
      ·
        rename_i _ hje
        have hcF : fvCut x.st f = false := by
          cases hcf : fvCut x.st f
          · rfl
          · rw [hfvv.mpr hcf] at hje
            exact absurd hje (by decide)
        refine wpS_callGn (x := (GnArgs.sub x (LS.ofArgs x))) (F := ?FR) (by xtgt) (hc.go32 h32) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
        case FR =>
          exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
        case hd => lia
        case hmem =>
          simp only [ctxGnC, gnC, GnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          xnormt
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => exact hdf
        case hargs =>
          simp only [ctxGnC, gnC, GnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hok, hvok, h13, hd32, ⟨hk32.1, by rw [hlo]; exact hk32.2.subN hE (hk32.2.view hv') (by simp [Node.kids]) ((kids_app hk32.2.bok.wf (hk32.2.view hv')).1) (Nat.le_succ _)⟩, by rw [hlo]; exact hf32, by rw [hlo]; exact hka.1, hc0,
            by rw [hlo]; exact hcF, hlen, hnw, hmemo, hst, ⟨hlim.1, hlim.2.1, by lia⟩, ?_⟩
          intro _
          have e : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [e]
          lia
        case hacc =>
          simp only [ctxGnC, gnC, GnArgs.sub, LS.ofArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hacc, hvacc, hwA⟩
        case hstk =>
          show StackAt (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8)
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact rMiss_stk32 hstk (by lia)
        case hway =>
          intro m ra' st hX
          refine Runs.done (Or.inl (Or.inr (hX.up (R := R) (ra := ra) hE h13' h14 h15 (fun st1 hb => ?_) ?_)))
          · have hb' : ClBack x.d x.vs (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat s.regs.rsi.toBitVec.toNat x.st st1 := hb
            rw [hlo, hrsi] at hb'
            exact ClBack.app1 hv (kids_lt hok.wf hv f (by simp [Node.kids])) (hb'.enter hka.1 hcF)
          · exact bytes3' h32 hd64 (by rw [hsp]) (by rw [hsp]) (by rw [hsp]) (by rw [hsp]) (by show s.regs.rsp.toBitVec - 24#64 - 8 = _; rw [← hsp]; bv_omega)
        case hend =>
          intro ra' a' s2 hends hm'
          exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
        case hret =>
          intro s2 _
          refine rMiss_openE fun st' => rMiss_openE fun img' => rMiss_openE fun vi' => rMiss_openE fun gen' => rMiss_openE fun ws' => rMiss_openE fun pw' => rMiss_openE fun c' =>
            rMiss_pure fun hφ => ?_
          obtain ⟨hrun, hok', hvok', hvacc2, hgr', hlen', hmemo', hst', hlive', hptop', hplc'⟩ := hφ
          simp only [GnArgs.sub, LS.ofArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc2 hlive' hmemo' hgr'
          rw [hlo] at hrun
          rw [h14] at hvacc2
          obtain ⟨hOK, hdr, hX⟩ := LS.OK.after_go hE hka.1 hrun hok' hvok' hvacc2 hgr' hlen' hmemo' hst' hlive' hptop' hplc'
          have hr32 := (kid_facts2 hok' hdr).2.2
          simp only [GnArgs.sub, CxCells, LiftCells, callEntry, Reg64s.get64, Reg64s.set64]
          xrun hk
          xcut (.appF f a ⟨st', img', vi', ws', pw', gen', c'⟩)
          · refine ⟨⟨hFr _ rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hbx, hbp⟩, hv, ?_, ?_, hOK⟩
            · rw [← hrsi, clE_go_of (st := x.st) hE.img.wf hka.1 hcF hrun]
              simp only [BitVec.toNat_setWidth]
              rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
            · simp only [BitVec.toNat_setWidth]; lia
          · simp only [Mem3, Pushed3, LSCells, CxCells, LiftCells]
            rw [← hsp, rMiss_split32 _ h32 hd64, ← hrdx, ← hrcx, ← h12, ← h14, ← h15]
            xnormt
            xsep hm
    · have hnot : ∀ v', x.st.viewE? (hOf t) = some v' → tagOf (.e v') ≠ 2 ∧ tagOf (.e v') ≠ 5 := by
        intro v' hv''
        have e : v' = v := by rw [hv] at hv''; exact (Option.some.inj hv'').symm
        subst e
        refine ⟨fun h2 => ?_, h5⟩
        obtain ⟨i, ty, rfl⟩ := (rMiss_tag2 _).mp h2
        exact hnf i ty hv
      xrun hk
      ·
        xcut .notapp
        · exact ⟨⟨by show s.regs.rsp.toBitVec - 16#64 = _; rw [hsp], h13', h14, h15, hdf, hkept, hal_t, hge,
            hdd_t, hlim, hr13_t, hd32, hk32_t, hh32_t, hc_t, hhd_t, hcut_t, hacc_t, hwA_t, hnw, hstk_t, hok, hd64⟩,
            hdi, hsi, hbx, hbp, h12, hal8, hge, hnot⟩
        · simp only [Mem2, Pushed2, LSCells, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, LS.ofArgs]
          rw [← hsp, rMiss_rest3 _ h32 hd64, ← hrdx, ← hrcx, ← h14, ← h15]
          xnormt
          xsep hm
      ·
        rename_i he
        rw [hax] at he
        exact absurd (rMiss_tag_eq (by decide) he) h5

end ConLecheX86.F2.Prove.Walk.CtxGn
