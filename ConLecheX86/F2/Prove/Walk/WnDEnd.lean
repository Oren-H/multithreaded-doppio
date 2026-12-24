import ConLecheX86.F2.Prove.Walk.WnGAppA
import ConLecheX86.F2.Prove.Walk.WnGOut
import ConLecheX86.F2.Prove.Walk.WkPoint
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.D
open ConLecheX86.F2.Prove.Walk.Wn (IsPlace NumSt NumOK NumCells keyN Says Bnd wnWords oWn)
open ConLecheX86.F2.Prove.Walk.GoM (fold3)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem point_end (look : Wn.Look.LookRuns) {kp : Nat} (hkp : XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.code_wk_point kp) {V : Tables2} {dm dd : Nat} {x : GoMArgs V}
    {R : SepProp} {ra : Int64} {t st : MachineData} (hpl : IsPlace x.pl) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (h32 : 32 ≤ dd) {c : St V} {r : Nat} (hrun : Run x t.noMem r c.st) (hc : StOK x t.regs.r14.toBitVec c) (res : BitVec 32)
    (hres : res.toNat = r) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st)
    (hkey : st.regs.rdx.toBitVec = keyOf x t) (hax : st.regs.rax.toBitVec.toNat = r)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.put x t c res) ∗ R)) :
    Runs (Kraken.Labels.label! "wk_point") st (Post V dm dd x R ra t) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA, hwT, hwK⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrspL, hr13, hfit, hsh⟩ := id hargs
  simp only [MachineData.noMem] at hdi32 hdec hsi1 hcut hsa hva hwT hwK
  have hcp : StOK x t.regs.r14.toBitVec (St.put x t c res) := StOK.put (t := t.noMem) hc hpl hargs hrun hres
  obtain ⟨hno, hnum, hg1, hni, hold, hwi⟩ := id hcp.memo
  have hrun' : instRevGoF2 memoNever x.args x.vs.length x.vs.length t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat { st := x.st } = some (r, { st := c.st }) := by
    rw [← run_whole (args_size x ▸ Nat.le_refl _) hkn hok.wf hAD hdec hfit]; exact hrun
  have hsays : Says x.r x.args x.vs.length x.q c.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat res :=
    Says.of_run (args_size x ▸ Nat.le_refl _) (Nat.le_of_lt hsi1) hcut hok.wf hAD hdec (Bnd.mono (Nat.add_le_add_left hfit.2.1 _) hfit.1) hres hrun' hc.ok.wf hc.ext
  have heax : BitVec.setWidth 32 st.regs.rax.toBitVec = res := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hax, ← hres]; exact Nat.mod_eq_of_lt res.isLt
  refine Wn.Look.point_runs look hkp (ra := ra) (x := ⟨x.r, x.args, x.vs.length, x.q, c.st, t.regs.rdi.toBitVec.toNat, t.regs.rbp.toBitVec.toNat, (St.put x t c res).ws.nst⟩)
    (F := memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 32) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec c.img ∗ V.cells t.regs.r14.toBitVec c.vi ∗ StateCells t.regs.r14.toBitVec x.lim x.top x.k ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ c.ws.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* c.ws.ws) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c.ws.c48)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim (St.put x t c res).ws) ∗ R)
    ⟨hno, by rw [hnum]; exact hg1, by rw [hnum]; exact hwi, hdi32, hsi1, by show st.regs.rdx.toBitVec = _; rw [hkey, hnum]⟩
    ⟨by show WrOK st.regs.r14.toBitVec 4096; rw [h14]; exact hsa.state, by show ConLecheX86.Hand.Kept.WkTab.WkAcc st.regs.r14.toBitVec; rw [h14]; exact hwK⟩
    (by rw [h14]; exact hwT) hdf (by rw [heax]; exact hsays) ?_ ?_ ?_
  · have h := StackAt.mono hstk h32 hdd
    show StackAt 32 st.regs.rsp.toBitVec
    rw [hrsp]; exact h
  · rw [hrsp, h14]
    refine Satisfies.mono (Entails.of_eq ?_) hm
    simp only [cellsAt, WalkCellsM, WalkCells, OldPart]
    rw [memRegion_split_top (n := 32) h32 hdd, markLaw_st]
    show _ = _ ∗ _ ∗ (NumCells t.regs.r14.toBitVec (St.put x t c res).ws.nst ∗ _)
    generalize NumCells t.regs.r14.toBitVec (St.put x t c res).ws.nst = N0
    show ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (_ ∗ _) ∗ (StoreCells2 _ _ c.img ∗ V.cells _ c.vi ∗ StateCells _ _ _ _ ∗ ((((t.regs.r14.toBitVec + 532#64) ↦₃₂ c.ws.gen) ∗ _ ∗ (x.wbase ↦₆₄* c.ws.ws) ∗
      ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c.ws.c48)) ∗ N0) ∗ _ ∗ _) ∗ _) = _
    ac_rfl
  · intro s' v hv1 hv2 hvm hsp' hsv' hdf' hax' hm'
    have hsaved' : Kraken.X64.SysV.SavedRegs t s' := by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv'
      exact ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩
    refine go_ret (v := ra.toBitVec) hdd ⟨c.st, c.img, c.vi, x.gen, { (St.put x t c res).ws with nst := { (St.put x t c res).ws.nst with wk := v } }⟩ ?_ hdf' hsaved' Kept.intro ?_ ?_ ?_
    · rw [hsp', hrsp]
    · rw [hax', hax]; exact hrun
    · exact ⟨hcp.ok, hcp.vok, hcp.vacc, hcp.grow, hcp.wlen, ⟨⟨hno.num, hno.old, hno.len, hno.fresh, hv1⟩, hnum, hg1, hni, hold, by rw [← hnum]; exact hv2⟩, hcp.stamps, hcp.ext, hcp.args⟩
    · rw [hrsp, h14] at hm'
      refine Satisfies.mono (Entails.of_eq ?_) hm'
      simp only [cellsAt, WalkCellsM, WalkCells, OldPart]
      rw [memRegion_split_top (n := 32) (d := dd) h32 hdd, markLaw_wk hvm]
      generalize NumCells t.regs.r14.toBitVec { (St.put x t c res).ws.nst with wk := v } = N0
      show _ = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (_ ∗ _) ∗ (StoreCells2 _ _ c.img ∗ V.cells _ c.vi ∗ StateCells _ _ _ _ ∗ ((((t.regs.r14.toBitVec + 532#64) ↦₃₂ c.ws.gen) ∗ _ ∗ (x.wbase ↦₆₄* c.ws.ws) ∗
        ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c.ws.c48)) ∗ N0) ∗ _ ∗ _) ∗ _
      ac_rfl

theorem put_end (look : Wn.Look.LookRuns) {kp : Nat} (hkp : XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.code_wk_point kp) {V : Tables2} {dm dd : Nat} {x : GoMArgs V}
    {R : SepProp} {ra : Int64} {t st : MachineData} (hpl : IsPlace x.pl) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (h32 : 32 ≤ dd) (c : St V) {r : Nat} (res : BitVec 32)
    (hres : res.toNat = r) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkey : st.regs.rdx.toBitVec = keyOf x t) (hax : st.regs.rax.toBitVec.toNat = r)
    (hrun : Run x t.noMem r c.st) (hc : StOK x t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24)) ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.put x t c res) ∗ R))) :
    Runs (Kraken.Labels.label! "wk_point") st (Post V dm dd x R ra t) :=
  point_end look hkp hpl hargs hacc hstk hdd h32 hrun hc res hres hrsp hdf hsaved hkey hax
    (Satisfies.mono (sepConj_mono_right (sepConj_mono_left (fold3 (by lia) hdd))) hm)

end ConLecheX86.F2.Prove.Walk.GoN.D
