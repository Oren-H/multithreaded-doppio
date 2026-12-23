import ConLecheX86.F2.Prove.F5.InstLiftGoESlot
import ConLecheX86.F2.Prove.F7.InstSpine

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
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region ((instLiftGoEC V mk dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hdf, hC⟩ := hpre
  subst hst
  obtain ⟨hal, hargs, hacc0, hstk, hdd⟩ := id hC
  obtain ⟨hok, hvok, hrdi, hdec, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩ := id hargs
  obtain ⟨hacc, hvacc, hwacc, hracc⟩ := id hacc0
  have hwacc' : WrOK x.wbase (8 * x.ws.length) := by rw [hwl]; exact hwacc
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  obtain ⟨-, hdiw, -⟩ := kid_facts2 hok hdec
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hkey := key_eq hrdi
  simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  ·
    have ht : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 1#8 := by assumption
    obtain ⟨j, rfl⟩ := il_tag1 hok hv ht
    as_aux_lemma =>
      xcut .bvar
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hC, j, hv⟩
      · simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
        xsep hm
  ·
    have ht : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 1#8) = false := by assumption
    have hne1 := il_tag_ne1 hok hv ht
    rw [hkey, show x.wbase + ((11400714819323198485#64 * eKey s) >>> 44 &&& 18446744073709551600#64) = eSlot x s from
      eSlot_eq x s hwb]
    have hrcN : (eSlot x s).toNat + 4194304 = x.wbase.toNat + 16 * eIx s := eSlot_toNat x s hwb
    have hsl' : 2 * eIx s + 1 < aWords := eIx_lt s
    have hjl : 2 * eIx s + 1 < x.ws.length := by rw [hwl]; exact hsl'
    obtain ⟨A0, hA0e⟩ : ∃ A0, eSlot x s + 4194304#64 = A0 := ⟨_, rfl⟩
    have hrc : A0 - 4194304#64 = eSlot x s := by rw [← hA0e, BitVec.add_sub_cancel]
    have hb : x.wbase.toNat + 16 * eIx s < 2 ^ 64 := by
      have h2 := hsl'
      have h3 := hwb
      simp only [aWords, kWords] at h2 h3
      omega
    have hA0N : A0.toNat = x.wbase.toNat + 16 * eIx s := by
      rw [← hA0e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4194304 < 2 ^ 64), hrcN,
        Nat.mod_eq_of_lt hb]
    obtain ⟨ho0, ho8, ho12⟩ := il_slot_offs hA0N hwb hsl'
    rw [← hrc]
    clear hA0e hrcN hb
    have hrd0 : RdOK A0 8 := RdOK.within_wr hwacc' (by omega)
    have hrd8 : RdOK (A0 + 8#64) 4 := RdOK.within_wr hwacc' (by omega)
    have hrd12 : RdOK (A0 + 12#64) 4 := RdOK.within_wr hwacc' (by omega)
    have hrd := il_ret_rd hstk
    as_aux_lemma =>
      xrun hk
      ·
        as_aux_lemma =>
          xcut .miss
          · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hC, rfl, hrc, v, hv, hne1⟩
          · simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            xsep hm
      ·
        as_aux_lemma =>
          xcut .miss
          · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hC, rfl, hrc, v, hv, hne1⟩
          · simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            xsep hm
      ·
        have hk1 : x.ws.getD ((A0 - x.wbase).toNat / 8) 0#64 = eKey s := by assumption
        have hg1 : BitVec.setWidth 32 (x.ws.getD ((A0 + 8#64 - x.wbase).toNat / 8) 0#64) = x.gen.own := by assumption
        rw [ho0, show 16 * eIx s / 8 = 2 * eIx s by omega] at hk1
        rw [ho8, show (16 * eIx s + 8) / 8 = 2 * eIx s + 1 by omega] at hg1
        have hst := e_hit hmo hrdi hk1 hg1
        have hls : LS.OK x s.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc hwl hmo hsl
        as_aux_lemma =>
          xend
          refine go_ret (by simp) hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (by omega) ?_
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_left (post_of (ls := LS.ofArgs x) (by rw [il_res_read_at ho12]; exact hst) hls)))) ?_
          simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          xsep hm

/-- **The outcome of `inst_lift_go` at the depth `satLbr`** is `inst_lift_go_e`'s, for a machine `s` that keeps the entry's
stack pointer, callee-saved registers and argument handle. -/
theorem out_bvar {V : Tables2} {mk dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {st : MachineState} (hsp : s.regs.rsp = t.regs.rsp) (hdi : s.regs.rdi = t.regs.rdi)
    (hsi : s.regs.rsi.toBitVec.toNat = satLbr) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s)
    (h : (instLiftGoC V mk dd).Outcome dd x R ra s st) : (instLiftGoEC V mk dd).Outcome dd x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hpost : (instLiftGoC V mk dd).post x s.noMem st.data.noMem = (instLiftGoEC V mk dd).post x t.noMem st.data.noMem := by
    simp only [instLiftGoC, instLiftGoEC, MachineData.noMem]
    rw [hdi, hsi, h14, h15]
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', trivial⟩
    · rw [hrsp, hsp]
    · rw [hsp, hpost] at hm
      exact hm
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩

set_option maxHeartbeats 1000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hgo : (instLiftGoC V mk dd).Meets dd (Kraken.Labels.label! "inst_lift_go")) :
    (cuts V mk dd x R ra t).Region ((instLiftGoEC V mk dd).Outcome dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨⟨hrsp, hdi, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hal, hargs, hacc0, hstk, hdd⟩, j, hj⟩ := hpre
  obtain ⟨hok, hvok, hrdi, hdec, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩ := id hargs
  obtain ⟨hacc, hvacc, hwacc, hracc⟩ := id hacc0
  xrun hk
  refine ConLecheX86.F2.Prove.F7.IotaB.ISpine.exitS_tail hgo (x := x) (R := R) (ra := ra) (by omega) ?_ ?_ hdf ?_ ?_ ?_ ?_
  · show _ ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ILCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ ILRange s.regs.r14.toBitVec x.top x.cs) ∗ R)
    rw [hrsp, h14, h15]
    exact SepProp.entails_refl _
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; exact hal
  · simp only [instLiftGoC, MachineData.noMem]
    rw [hdi, hrsp]
    exact ⟨hok, hvok, hrdi, hdec, Or.inr ⟨by decide, j, hj⟩, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩
  · simp only [instLiftGoC, MachineData.noMem]
    rw [h14, h15]
    exact ⟨hacc, hvacc, hwacc, hracc⟩
  · show StackAt dd s.regs.rsp.toBitVec
    rw [hrsp]; exact hstk
  · intro mm st _ hout
    refine Or.inl (out_bvar ?_ ?_ ?_ ?_ ?_ hout)
    · exact hrsp
    · exact hdi
    · show (65535#64 : BitVec 64).toNat = satLbr
      decide
    · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
    · exact hkept

end ConLecheX86.F2.Prove.F5.InstLift.Go.E
