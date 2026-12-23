import ConLecheX86.F2.Prove.F11.FvAtMBase
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.Rfv.FvAtM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace

theorem grow_tr {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.tabs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2.tabs
  exact ⟨h2.len.trans h1.len, fun j hj => (h2.old j (Nat.lt_of_lt_of_le hj h1.top)).trans (h1.old j hj),
    Nat.le_trans h1.top h2.top, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩⟩

theorem kept_tr {a b c : MachineData} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_erase {k : Nat} (hk : XInfixAt fvCode k) (V : Tables2) (dm dd : Nat) (hc : RfvCallees V dm)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (hF : x.F = .erase) :
    (cuts V dm dd x R ra t).Region ((fvAtC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, ⟨hent, hi32⟩, hacc, hstk, hd64⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hsA, hvA, hr56, hw532, hr928, hwA⟩ := hacc
  refine wpS_open3 (rc_open hF (erase_open _)) fun w hw => ?_
  obtain ⟨a1, a2, a3, a4⟩ := w
  simp only [EraseCells]
  rw [← h14, ← h15, ← hbx]
  rw [← hbx] at hw
  have hret := StackOK.ret hstk hd64
  simp only [WalkCells]
  have hl5 : [2#64, a1, a2, a3, a4].length = 5 := rfl
  have hsav : Kraken.X64.SysV.SavedRegs t s := ⟨hbx, hbp, h12, h13, h14, h15⟩
  xstep 3
  · xend
    exact fv_exh (dm := dm) (dd := dd) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have hdd : 48 + dm ≤ dd := by
      have := hent.2.2.2.2.2.2.2.2.2.2 hg; omega
    have hlz := hc.lzero.mono_room (d' := dd - 16) (by omega) (by omega)
    have hso := hc.sort.mono_room (d' := dd - 16) (by omega) (by omega)
    have hfv := hc.fvar.mono_room (d' := dd - 16) (by omega) (by omega)
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have hst16 : StackAt (dd - 16) (s.regs.rsp.toBitVec - 16#64) := stack16 hstk (by omega) hd64
    have hal0 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by bv_omega
    obtain ⟨hok0, hv0, -, -, -, hwl, -, hmemo, hstamps, -⟩ := hent
    have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := StackOK.rd hstk hd64 (j := 8) (n := 8) (by omega) (by omega)
    have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := StackOK.wr hstk hd64 (j := 8) (n := 8) (by omega) (by omega)
    rw [grant_pad s.regs.rsp.toBitVec (by omega) hd64]
    xrun hk
    all_goals first | (exfalso; simp (config := {decide := true}) only [List.getD_cons_zero] at *; done) | skip
    xcallHe hlz with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F1)
    case hd => omega
    case hmem =>
      simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e1]
      xent
    case hal => exact hal0
    case hdf => exact hdf
    case hacc => exact ⟨hsA, hvA, trivial⟩
    case hstk => show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8); rw [e1]; exact hst16
    case hargs => exact ⟨hok0, hv0, trivial⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
      subst ha
      exact Runs.done (Or.inl (Or.inr ⟨⟨GiveUp.exhausted, e14.trans h14, e15.trans h15, edf, kept_tr hkept ek⟩,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s1 _
      refine wpS_open3x (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hm1, hok1, hv1, hva1, hgr1, -⟩ := hφ
      obtain ⟨hwf1, hx1, hd1⟩ := ConLecheX86.Link.mkLZero2_spec_WF2 hok0.wf2 hm1
      have hd1' : st1.decodeL s1.regs.rax.toBitVec.toNat = some .zero := hd1
      have h1lt : s1.regs.rax.toBitVec.toNat < 2 ^ 32 := lt32L hok1 (by rw [hd1']; rfl)
      have hz1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
          s1.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]
      xrun hk
      xcallHe hso with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkSortVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [e1]
        xent
      case hal => exact hal0
      case hdf => rfl
      case hacc => exact ⟨StoreAcc2.of_grow hsA hgr1, hva1, trivial⟩
      case hstk => show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8); rw [e1]; exact hst16
      case hargs =>
        refine ⟨hok1, hv1, ?_⟩
        show (st1.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat).isSome = true
        rw [hz1, hd1']; rfl
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
        subst ha
        exact Runs.done (Or.inl (Or.inr ⟨⟨GiveUp.exhausted, e14.trans h14, e15.trans h15, edf, kept_tr hkept ek⟩,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s2 _
        refine wpS_open3x (fun st2 img2 vi2 hφ => ?_)
        obtain ⟨hm2, hok2, hv2, hva2, hgr2, -⟩ := hφ
        have hm2' : st1.mkSort2 s1.regs.rax.toBitVec.toNat = some (s2.regs.rax.toBitVec.toNat, st2) := by
          rw [← hz1]; exact hm2
        obtain ⟨hwf2, hx2, hd2⟩ := ConLecheX86.Link.mkSort2_spec_WF2 hwf1 hd1' hm2'
        have h2lt : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := lt32E hok2 (by rw [hd2]; rfl)
        have hz2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat =
            s2.regs.rax.toBitVec.toNat := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h2lt, Nat.mod_eq_of_lt (by omega)]
        xrun hk
        xcallHe hfv with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
        case hd => omega
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.mkFVarVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [e1]
          xent
        case hal => exact hal0
        case hdf => rfl
        case hacc => exact ⟨StoreAcc2.of_grow (StoreAcc2.of_grow hsA hgr1) hgr2, hva2, trivial⟩
        case hstk => show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8); rw [e1]; exact hst16
        case hargs =>
          refine ⟨hok2, hv2, ?_⟩
          show (st2.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat).isSome = true
          rw [hz2, hd2]; rfl
        case hend =>
          intro ra' a' s' hends hm'
          obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
          subst ha
          exact Runs.done (Or.inl (Or.inr ⟨⟨GiveUp.exhausted, e14.trans h14, e15.trans h15, edf,
            kept_tr hkept ek⟩, any_of (by xent) hm'⟩))
        case hret =>
          intro s3 _
          refine wpS_open3x (fun st3 img3 vi3 hφ => ?_)
          obtain ⟨hm3, hok3, hv3, hva3, hgr3, -⟩ := hφ
          have hm3' : st2.mkFVar2 s.regs.rdi.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
              some (s3.regs.rax.toBitVec.toNat, st3) := by
            rw [← hz2]; exact hm3
          obtain ⟨hwf3, hx3, -⟩ := ConLecheX86.Link.mkFVar2_spec_WF2 hwf2 hd2 hm3'
          xrun hk
          xend
          have hm1' : x.st.mkLZero2 = some (s1.regs.rax.toBitVec.toNat, st1) := hm1
          have hva3' : V.acc t.regs.r14.toBitVec vi3 := by rw [← h14]; exact hva3
          have hxall : x.st.Ext st3 := (hx1.trans hx2).trans hx3
          rw [hbx] at hw
          rw [h14, h15, hbx, hsp] at hm
          refine fv_ret hd64 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | exact hdf | rfl) hsav
            hkept
            (o := some s3.regs.rax.toBitVec.toNat) (st' := st3) (img' := img3) (vi' := vi3) (ws' := x.ws) ?_ rfl
            ⟨hok3, hv3, hva3', grow_tr (grow_tr hgr1 hgr2) hgr3, hwl,
              hmemo.mono (fun _ _ hp => rfvP_mono hok0.wf2 hxall hwf3 hp), hstamps,
              fun k _ _ => LiveFrom.refl k x.gen x.ws⟩ ?_
          · rw [hF, ← hdi]
            show fvAt .erase _ x.st = _
            simp only [ConLecheX86.F2.Prove.F11.Replace.RfvAux.fvAt_erase_b, hm1', Option.bind_some, hm2', hm3', Option.map_some]
          · show m ⊨ _
            rw [grant_pad t.regs.rsp.toBitVec (by omega) hd64]
            refine Satisfies.mono (sepConj_mono_right (sepConj_mono
              (sepConj_mono_left (pointsTo64_memRegion _ s.regs.rdi.toBitVec))
              (sepConj_mono_left (rc_close hF (erase_close (w := ⟨a1, a2, a3, a4⟩) hw))))) ?_
            simp only [WalkCells, EraseCells]
            xsep hm

end ConLecheX86.F2.Prove.F11.Rfv.FvAtM
