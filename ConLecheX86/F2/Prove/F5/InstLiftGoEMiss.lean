import ConLecheX86.F2.Prove.F5.InstLiftGoECuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

seal eKey eSlot eIx in
set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region ((instLiftGoEC V mk dd).Outcome dd x R ra t) .miss := by
  xenter hk
  obtain ⟨⟨hrsp, hdi, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hC, hdx, hcx, v, hv, hn1⟩ := hpre
  obtain ⟨hal, hargs, hacc0, hstk, hdd⟩ := id hC
  obtain ⟨hok, hvok, hrdi, hdec, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩ := id hargs
  obtain ⟨hacc, hvacc, hwacc, hracc⟩ := id hacc0
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hrsp]
  have hsp0 : s.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 40 := by rw [hrsp]
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  obtain ⟨-, hdiw, -⟩ := kid_facts2 hok hdec
  have hw1 : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    have : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hdiw
    rw [hdi]; omega
  rw [← h14, ← h15] at hacc
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  rw [ht, ← h14, ← h15]
  xrun hk
  ·
    xend
    exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (il_af_cons (il_af_cons il_af_frame))
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have hlt : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    rw [ht]; exact il_ult_false hlt
  have h40 : 40 ≤ dd := by have := hlimr hg; omega
  have hls : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc hwl hmo hsl
  obtain ⟨hrs, hws2⟩ := il_stack_top hstk (n := 40) h40
  rw [ht] at hrs hws2
  have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some v := by rw [hdi]; exact hv
  rw [ig_region5 _ h40 hdd]
  as_aux_lemma =>
    xrun hk
    ·
      have h5 := il_tag_is hok hv' (n := 5) (by omega) (by assumption)
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp [tagOf] at h5 ⊢
      xcut (.app f a)
      · exact ⟨⟨frame_of hsp0 h13 h14 h15 hdf hkept hC hg, by rw [hdi]⟩, hv⟩
      · simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, ← h14, ← h15, ← hdx, ← hcx, ← hbx, ← hbp, ← h12]
        xsep hm
    ·
      have h5 := il_tag_is hok hv' (n := 6) (by omega) (by assumption)
      obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .lam ty b := by cases v <;> simp [tagOf] at h5 ⊢
      xcut (.bin ty b)
      · exact ⟨⟨frame_of hsp0 h13 h14 h15 hdf hkept hC hg, by rw [hdi]⟩, Or.inl hv⟩
      · simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, ← h14, ← h15, ← hdx, ← hcx, ← hbx, ← hbp, ← h12]
        xsep hm
    ·
      have h5 := il_tag_is hok hv' (n := 7) (by omega) (by assumption)
      obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by cases v <;> simp [tagOf] at h5 ⊢
      xcut (.bin ty b)
      · exact ⟨⟨frame_of hsp0 h13 h14 h15 hdf hkept hC hg, by rw [hdi]⟩, Or.inr hv⟩
      · simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, ← h14, ← h15, ← hdx, ← hcx, ← hbx, ← hbp, ← h12]
        xsep hm
    ·
      have h5 := il_tag_is hok hv' (n := 8) (by omega) (by assumption)
      obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by cases v <;> simp [tagOf] at h5 ⊢
      xcut (.lett ty w b)
      · exact ⟨⟨frame_of hsp0 h13 h14 h15 hdf hkept hC hg, by rw [hdi]⟩, hv⟩
      · simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, ← h14, ← h15, ← hdx, ← hcx, ← hbx, ← hbp, ← h12]
        xsep hm
    ·
      have h5 := il_tag_is hok hv' (n := 11) (by omega) (by assumption)
      obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by cases v <;> simp [tagOf] at h5 ⊢
      xcut (.proj sn i e)
      · exact ⟨⟨frame_of hsp0 h13 h14 h15 hdf hkept hC hg, by rw [hdi]⟩, hv⟩
      · simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, ← h14, ← h15, ← hdx, ← hcx, ← hbx, ← hbp, ← h12]
        xsep hm
    ·
      have h5 := il_tag_not hok hv' (n := 5) (by omega) (by assumption)
      have h6 := il_tag_not hok hv' (n := 6) (by omega) (by assumption)
      have h7 := il_tag_not hok hv' (n := 7) (by omega) (by assumption)
      have h8 := il_tag_not hok hv' (n := 8) (by omega) (by assumption)
      have h11 := il_tag_not hok hv' (n := 11) (by omega) (by assumption)
      have hleaf := il_leaf (vs := x.vs) (c := satLbr) hv hn1 h5 h6 h7 h8 h11
      xcut (.out (hOf t) (LS.ofArgs x))
      · refine ⟨frame_of hsp0 h13 h14 h15 hdf hkept hC hg, hleaf, ?_, hrdi, hls⟩
        show _ = t.regs.rdi.toBitVec.toNat
        simp only [BitVec.toNat_setWidth]
        rw [hdi]; omega
      · simp only [Mem, Pushed, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        rw [ht, ← h14, ← h15, ← hdx, ← hcx, ← hbx, ← hbp, ← h12]
        xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
