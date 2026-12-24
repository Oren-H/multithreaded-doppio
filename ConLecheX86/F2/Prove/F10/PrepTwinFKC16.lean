import ConLecheX86.F2.Prove.F10.PrepRFC16
import ConLecheX86.F2.Prove.F10.PrepCutsC16T
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

theorem r_fKT {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat} (hk : XInfixAt code k) (dh : Nat)
    (hh : (F2.Prove.F10.PrepTwinC16.hoistCK H K).Meets dh (Kraken.Labels.label! "pr_hoist"))
    (x : Args H) (R : SepProp) (ra : Int64) (t : MachineData) (cs : List (BitVec 32)) :
    (cuts dh x R ra t).Region
      ((F2.Prove.F10.PrepTwinC16.prPrepCK H K).Outcome (dh + 48) x R ra t) (.fK cs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
    ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h11, ⟨hlen, hdrop⟩, hpick, hcol, hk6⟩ := hpre
  have hS := hsa.1
  have hkl := keys_len x hkeys hpre5
  have hmn := mOf_le x hds hpre5
  have hdn := hds.size
  have hncs : x.d.n ≤ x.o.cells.length := Nat.le_trans hds.nle hcap.1
  have hFl : (cellsF x cs s.regs.rcx.toBitVec.toNat).length = x.o.cells.length := by
    rw [cellsF_length x cs _ hk6 hkl (by lia), hlen]
  have hOw : WrOK x.o.ob (4 * x.o.cells.length) := hoa
  have hOw' : WrOK s.regs.r11.toBitVec (4 * x.o.cells.length) := h11 ▸ hOw
  simp only [fr, body, StoreCells2, DeclCells, OrderCells]
  rw [← h11]
  have e4 : (s.regs.rcx.toBitVec * 4#64).toNat / 4 = s.regs.rcx.toBitVec.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32)).toNat =
      s.regs.rcx.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have ew : BitVec.setWidth 32 s.regs.rcx.toBitVec = BitVec.ofNat 32 s.regs.rcx.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hc6 : 5 ≤ cs.length := by lia
  xrun hk
  ·
    rename_i hne6
    have hk' : s.regs.rcx.toBitVec.toNat < 5 := by
      rw [ew] at hne6
      have : s.regs.rcx.toBitVec.toNat ≠ 5 := by
        intro h; rw [h] at hne6; simp at hne6
      lia
    have hrc : s.regs.rcx.toBitVec.toNat < x.o.cells.length := by lia
    xrun hk
    ·
      rename_i _ hnz
      rw [e4, cellsF_getD x cs _ hk' hkl hc6] at hnz
      have hnz' : cs.getD s.regs.rcx.toBitVec.toNat 0#32 ≠ 0#32 := by simpa using hnz
      xcut (.fK cs)
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
          ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h11, ⟨hlen, hdrop⟩, hpick, hcol, by rw [e1]; lia⟩
      · rw [e4, cellsF_getD x cs _ hk' hkl hc6, front_val_nz x cs hpick _ hk' hkl hnz',
          cellsF_set x cs _ hk' hkl hc6] at hm
        simp only [fr, body, StoreCells2, DeclCells, OrderCells]
        rw [e1, ← h11]
        xsep hm
      · rw [e1]; lia
    ·
      rename_i _ hz
      rw [e4, cellsF_getD x cs _ hk' hkl hc6] at hz
      xcut (.fK cs)
      · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
          ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h11, ⟨hlen, hdrop⟩, hpick, hcol, by rw [e1]; lia⟩
      · rw [e4, ew] at hm
        have hv : BitVec.ofNat 32 s.regs.rcx.toBitVec.toNat =
            BitVec.ofNat 32 ((frontIdx (picks x) 0).getD s.regs.rcx.toBitVec.toNat 0) :=
          congrArg _ (front_val_z x cs hpick _ hk' hkl hz)
        rw [hv] at hm
        rw [cellsF_set x cs _ hk' hkl hc6] at hm
        simp only [fr, body, StoreCells2, DeclCells, OrderCells]
        rw [e1, ← h11]
        xsep hm
      · rw [e1]; lia
  ·
    rename_i h6
    have hr6 : s.regs.rcx.toBitVec.toNat = 5 := by
      rw [ew] at h6
      have := congrArg BitVec.toNat h6
      simp only [BitVec.toNat_ofNat] at this
      lia
    rw [hr6, h11]
    have hsz : 5 + x.ds.size ≤ 2 ^ 28 := by
      have := hds.size; simp only [Array.size_append, hpre5] at this; lia
    xcallHe hh with (⟨x.st, x.img, x.pre ++ x.ds, x.d, ⟨x.o.ob, mOf x, cellsF x cs 5⟩, x.hi⟩ : HArgs H)
      (frame := F)
    case hd => lia
    case hmem =>
      simp only [F2.Prove.F10.PrepTwinC16.hoistCK, hoistC, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64, StoreCells2, DeclCells, OrderCells]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hacc =>
      refine ⟨hsa, hda, ?_, hha⟩
      show WrOK x.o.ob (4 * (cellsF x cs 5).length)
      rw [cellsF_length x cs 5 (by lia) hkl (by lia), hlen]; exact hoa
    case hstk =>
      show StackAt dh (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hsr.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; lia),
        hsw.within (by simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; lia)⟩
    case hargs =>
      refine ⟨hok, hds, hneeds, ?_, cellsF_bnd x cs hkl hpre5⟩
      show mOf x ≤ (cellsF x cs 5).length
      rw [cellsF_length x cs 5 (by lia) hkl (by lia)]; lia
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (prep_endT ha (h14'.trans h14) (h15'.trans h15) hdf'
        ⟨hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩
        (by give_mem hm')))
    case hret =>
      intro s' _
      simp only [F2.Prove.F10.PrepTwinC16.hoistCK, hoistC]
      refine wpS_open2 (fun ord hi' hφ => ?_)
      obtain ⟨hlo, hob, hord, hacc', hkeep⟩ := hφ
      xrun hk
      refine exit_end (fun m hm => ?_)
      have hprep := prep_post x cs ord hkl hpre5 hkeys hcol hsz hord
      have hacc'' : H.acc t.regs.r14.toBitVec hi' := by rw [← h14]; exact hacc'
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · apply sysv_ret_mem (by lia)
        simp only [F2.Prove.F10.PrepTwinC16.prPrepCK, ConLecheX86.F2.Prove.F10.PrepC16.prPrepC, MachineData.noMem]
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (Entails.sepExists_right ord (Entails.sepExists_right hi'
            (SepProp.pure_intro ⟨hprep, hob, hacc'', hkeep⟩)))))) ?_
        rw [hsp, grant48 _ _ hdh, ← h14, ← h15, hlo]
        rw [cellsF_drop x cs hkl hdrop] at hm
        refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec) (sepConj_mono_left
          (sepConj_mono (pointsTo64_memRegion _ t.regs.rbx.toBitVec)
            (sepConj_mono (pointsTo64_memRegion _ t.regs.rbp.toBitVec)
              (sepConj_mono (pointsTo64_memRegion _ t.regs.r12.toBitVec)
                (sepConj_mono_left (pointsTo64_memRegion _ t.regs.r13.toBitVec))))))) ?_
        xsep hm

end ConLecheX86.F2.Prove.F10.PrepareC16
