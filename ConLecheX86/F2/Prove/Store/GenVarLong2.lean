import ConLecheX86.F2.Prove.Store.GenVarCuts2
import ConLecheX86.F2.Prove.Store.FixMissRun2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_zero left_succ left_low4 left_above)

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_clong {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d j : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.clong d j) := by
  xenter hk
  obtain ⟨⟨⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩, hs, hlow, htag, hr11, hrcx,
    hjw, hkw⟩, hj0, hj4⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hwl : slotAt x d < x.g.n := x.g.way_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := hg.n_le
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hkpos := var_klen_pos hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have hci : x.img.top + 1 < x.img.us.length := by omega
  have htop := hok.top
  obtain ⟨us', hus⟩ : ∃ us', x.img.us.set (x.img.top + 1) (left d) = us' := ⟨_, rfl⟩
  have hU : Cnt x.img.us x.img.top (left d) us' := hus ▸ Cnt.of hci _
  have hul : us'.length = x.img.us.length := hU.len
  have hw0 := hkw 0 hj0
  have hcx : (s.regs.rcx.toBitVec + 4#64).toNat = genOff x.v + 1 + (j + 4) := by
    rw [BitVec.toNat_add, hrcx]
    simp only [BitVec.toNat_ofNat]
    omega
  have hdx : (s.regs.rcx.toBitVec + 8#64).toNat = genOff x.v + 1 + (j + 4) + 4 := by
    rw [BitVec.toNat_add, hrcx]
    simp only [BitVec.toNat_ofNat]
    omega
  have hcb0 := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag (j := j + 0) (by omega) (Or.inr hw0)
  have oA0 : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat = 4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0))) := off_r9 hr11 hrcx (by omega)
  have oB0 : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat = 4 * (x.img.top + 2 * (genOff x.v + 1 + (j + 0))) := off_r9 hr9 hrcx (by omega)
  have hA0 : u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0))) = u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0))) :=
    hU.u64 (by omega) (by omega)
  have hB0 : u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 0))) = u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + (j + 0))) :=
    hU.u64 (by omega) (by omega)
  have bA0 : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0)) + 1 < us'.length := by omega
  have bB0 : x.img.top + 2 * (genOff x.v + 1 + (j + 0)) + 1 < us'.length := by omega
  have rA0 : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := RdOK.within hB (by rw [oA0]; omega)
  have rB0 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := RdOK.within hB (by rw [oB0]; omega)
  have hcb1 := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag (j := j + 1) (by omega) (Or.inr hw0)
  have oA1 : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64 - s.regs.r15.toBitVec).toNat = 4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 1))) := by have h := off_disp (m := 1) hr11 hrcx (by omega); rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, h]; omega
  have oB1 : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64 - s.regs.r15.toBitVec).toNat = 4 * (x.img.top + 2 * (genOff x.v + 1 + (j + 1))) := by have h := off_disp (m := 1) hr9 hrcx (by omega); rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, h]; omega
  have hA1 : u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 1))) = u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 1))) :=
    hU.u64 (by omega) (by omega)
  have hB1 : u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 1))) = u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + (j + 1))) :=
    hU.u64 (by omega) (by omega)
  have bA1 : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 1)) + 1 < us'.length := by omega
  have bB1 : x.img.top + 2 * (genOff x.v + 1 + (j + 1)) + 1 < us'.length := by omega
  have rA1 : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64) 8 := RdOK.within hB (by rw [oA1]; omega)
  have rB1 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64) 8 := RdOK.within hB (by rw [oB1]; omega)
  have hcb2 := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag (j := j + 2) (by omega) (Or.inr hw0)
  have oA2 : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat = 4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 2))) := by have h := off_disp (m := 2) hr11 hrcx (by omega); rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl, h]; omega
  have oB2 : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat = 4 * (x.img.top + 2 * (genOff x.v + 1 + (j + 2))) := by have h := off_disp (m := 2) hr9 hrcx (by omega); rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (8 * 2) from rfl, h]; omega
  have hA2 : u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 2))) = u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 2))) :=
    hU.u64 (by omega) (by omega)
  have hB2 : u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 2))) = u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + (j + 2))) :=
    hU.u64 (by omega) (by omega)
  have bA2 : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 2)) + 1 < us'.length := by omega
  have bB2 : x.img.top + 2 * (genOff x.v + 1 + (j + 2)) + 1 < us'.length := by omega
  have rA2 : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 := RdOK.within hB (by rw [oA2]; omega)
  have rB2 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 := RdOK.within hB (by rw [oB2]; omega)
  have hcb3 := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag (j := j + 3) (by omega) (Or.inr hw0)
  have oA3 : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 24#64 - s.regs.r15.toBitVec).toNat = 4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 3))) := by have h := off_disp (m := 3) hr11 hrcx (by omega); rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl, h]; omega
  have oB3 : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 24#64 - s.regs.r15.toBitVec).toNat = 4 * (x.img.top + 2 * (genOff x.v + 1 + (j + 3))) := by have h := off_disp (m := 3) hr9 hrcx (by omega); rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 (8 * 3) from rfl, h]; omega
  have hA3 : u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 3))) = u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 3))) :=
    hU.u64 (by omega) (by omega)
  have hB3 : u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 3))) = u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + (j + 3))) :=
    hU.u64 (by omega) (by omega)
  have bA3 : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 3)) + 1 < us'.length := by omega
  have bB3 : x.img.top + 2 * (genOff x.v + 1 + (j + 3)) + 1 < us'.length := by omega
  have rA3 : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 24#64) 8 := RdOK.within hB (by rw [oA3]; omega)
  have rB3 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 + 24#64) 8 := RdOK.within hB (by rw [oB3]; omega)
  rw [hus]
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oA0 bA0) (fun rdA0 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oB0 bB0) (fun rdB0 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oA1 bA1) (fun rdA1 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oB1 bB1) (fun rdB1 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oA2 bA2) (fun rdA2 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oB2 bB2) (fun rdB2 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oA3 bA3) (fun rdA3 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oB3 bB3) (fun rdB3 => ?_)
  obtain ⟨vA0, eA0⟩ : ∃ v, v = u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0))) := ⟨_, rfl⟩
  rw [← eA0] at rdA0
  replace hA0 := eA0.trans hA0
  obtain ⟨vB0, eB0⟩ : ∃ v, v = u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 0))) := ⟨_, rfl⟩
  rw [← eB0] at rdB0
  replace hB0 := eB0.trans hB0
  obtain ⟨vA1, eA1⟩ : ∃ v, v = u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 1))) := ⟨_, rfl⟩
  rw [← eA1] at rdA1
  replace hA1 := eA1.trans hA1
  obtain ⟨vB1, eB1⟩ : ∃ v, v = u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 1))) := ⟨_, rfl⟩
  rw [← eB1] at rdB1
  replace hB1 := eB1.trans hB1
  obtain ⟨vA2, eA2⟩ : ∃ v, v = u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 2))) := ⟨_, rfl⟩
  rw [← eA2] at rdA2
  replace hA2 := eA2.trans hA2
  obtain ⟨vB2, eB2⟩ : ∃ v, v = u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 2))) := ⟨_, rfl⟩
  rw [← eB2] at rdB2
  replace hB2 := eB2.trans hB2
  obtain ⟨vA3, eA3⟩ : ∃ v, v = u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 3))) := ⟨_, rfl⟩
  rw [← eA3] at rdA3
  replace hA3 := eA3.trans hA3
  obtain ⟨vB3, eB3⟩ : ∃ v, v = u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 3))) := ⟨_, rfl⟩
  rw [← eB3] at rdB3
  replace hB3 := eB3.trans hB3
  clear eA0 oA0 bA0 eB0 oB0 bB0 eA1 oA1 bA1 eB1 oB1 bB1 eA2 oA2 bA2 eB2 oB2 bB2 eA3 oA3 bA3 eB3 oB3 bB3
  replace hroom := Keep.mk hroom
  replace hev := Keep.mk hev
  replace hrdi := Keep.mk hrdi
  replace hrsi := Keep.mk hrsi
  replace hrax := Keep.mk hrax
  replace hd := Keep.mk hd
  replace hlow := Keep.mk hlow
  replace htag := Keep.mk htag
  replace hr11 := Keep.mk hr11
  replace hrcx := Keep.mk hrcx
  replace hjw := Keep.mk hjw
  replace hs := Keep.mk hs
  replace hlenl := Keep.mk hlenl
  replace hlen32 := Keep.mk hlen32
  replace hspan := Keep.mk hspan
  replace hkpos := Keep.mk hkpos
  replace hw33 := Keep.mk hw33
  replace hu := Keep.mk hu
  replace hwl := Keep.mk hwl
  replace hslen := Keep.mk hslen
  replace htop := Keep.mk htop
  replace hr9 := Keep.mk hr9
  replace hci := Keep.mk hci
  replace hul := Keep.mk hul
  replace hn := Keep.mk hn
  replace hj0 := Keep.mk hj0
  replace hw0 := Keep.mk hw0
  replace hj4 := Keep.mk hj4
  replace hcx := Keep.mk hcx
  replace hdx := Keep.mk hdx
  replace hcb0 := Keep.mk hcb0
  replace hA0 := Keep.mk hA0
  replace hB0 := Keep.mk hB0
  replace hcb1 := Keep.mk hcb1
  replace hA1 := Keep.mk hA1
  replace hB1 := Keep.mk hB1
  replace hcb2 := Keep.mk hcb2
  replace hA2 := Keep.mk hA2
  replace hB2 := Keep.mk hB2
  replace hcb3 := Keep.mk hcb3
  replace hA3 := Keep.mk hA3
  replace hB3 := Keep.mk hB3
  xstep 4
  all_goals (rename_i hbr0; replace hbr0 := Keep.mk hbr0)
  ·
    replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
    replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hrcx := hrcx.out
    replace hjw := hjw.out; replace hs := hs.out; replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out
    replace hkpos := hkpos.out; replace hw33 := hw33.out; replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
    replace htop := htop.out; replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out
    replace hj0 := hj0.out; replace hw0 := hw0.out; replace hj4 := hj4.out; replace hcx := hcx.out; replace hdx := hdx.out
    replace hcb0 := hcb0.out; replace hA0 := hA0.out; replace hB0 := hB0.out; replace hcb1 := hcb1.out; replace hA1 := hA1.out
    replace hB1 := hB1.out; replace hcb2 := hcb2.out; replace hA2 := hA2.out; replace hB2 := hB2.out; replace hcb3 := hcb3.out
    replace hA3 := hA3.out; replace hB3 := hB3.out
    have hne := hbr0.out
    rw [hA0, hB0] at hne
    have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨j + 0, by omega, by
        intro he; rw [he] at hne; simp at hne⟩))
    clear hne
    xcut (.next d)
    · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩
    · rw [← hus, hsp, h14, h15, hr8] at hm
      simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - j)
      omega
  ·
    xstep 3
    all_goals (rename_i hbr1; replace hbr1 := Keep.mk hbr1)
    ·
      replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
      replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hrcx := hrcx.out
      replace hjw := hjw.out; replace hs := hs.out; replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out
      replace hkpos := hkpos.out; replace hw33 := hw33.out; replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
      replace htop := htop.out; replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out
      replace hj0 := hj0.out; replace hw0 := hw0.out; replace hj4 := hj4.out; replace hcx := hcx.out; replace hdx := hdx.out
      replace hcb0 := hcb0.out; replace hA0 := hA0.out; replace hB0 := hB0.out; replace hcb1 := hcb1.out; replace hA1 := hA1.out
      replace hB1 := hB1.out; replace hcb2 := hcb2.out; replace hA2 := hA2.out; replace hB2 := hB2.out; replace hcb3 := hcb3.out
      replace hA3 := hA3.out; replace hB3 := hB3.out
      have hne := hbr1.out
      rw [hA1, hB1] at hne
      have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
        GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨j + 1, by omega, by
          intro he; rw [he] at hne; simp at hne⟩))
      clear hne
      xcut (.next d)
      · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
          ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
          hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩
      · rw [← hus, hsp, h14, h15, hr8] at hm
        simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
        xsep hm
      · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - j)
        omega
    ·
      xstep 3
      all_goals (rename_i hbr2; replace hbr2 := Keep.mk hbr2)
      ·
        replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
        replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hrcx := hrcx.out
        replace hjw := hjw.out; replace hs := hs.out; replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out
        replace hkpos := hkpos.out; replace hw33 := hw33.out; replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
        replace htop := htop.out; replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out
        replace hj0 := hj0.out; replace hw0 := hw0.out; replace hj4 := hj4.out; replace hcx := hcx.out; replace hdx := hdx.out
        replace hcb0 := hcb0.out; replace hA0 := hA0.out; replace hB0 := hB0.out; replace hcb1 := hcb1.out; replace hA1 := hA1.out
        replace hB1 := hB1.out; replace hcb2 := hcb2.out; replace hA2 := hA2.out; replace hB2 := hB2.out; replace hcb3 := hcb3.out
        replace hA3 := hA3.out; replace hB3 := hB3.out
        have hne := hbr2.out
        rw [hA2, hB2] at hne
        have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
          GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨j + 2, by omega, by
            intro he; rw [he] at hne; simp at hne⟩))
        clear hne
        xcut (.next d)
        · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
            ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
            hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩
        · rw [← hus, hsp, h14, h15, hr8] at hm
          simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
          xsep hm
        · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - j)
          omega
      ·
        xstep 3
        all_goals (rename_i hbr3; replace hbr3 := Keep.mk hbr3)
        ·
          replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
          replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hrcx := hrcx.out
          replace hjw := hjw.out; replace hs := hs.out; replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out
          replace hkpos := hkpos.out; replace hw33 := hw33.out; replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
          replace htop := htop.out; replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out
          replace hj0 := hj0.out; replace hw0 := hw0.out; replace hj4 := hj4.out; replace hcx := hcx.out; replace hdx := hdx.out
          replace hcb0 := hcb0.out; replace hA0 := hA0.out; replace hB0 := hB0.out; replace hcb1 := hcb1.out; replace hA1 := hA1.out
          replace hB1 := hB1.out; replace hcb2 := hcb2.out; replace hA2 := hA2.out; replace hB2 := hB2.out; replace hcb3 := hcb3.out
          replace hA3 := hA3.out; replace hB3 := hB3.out
          have hne := hbr3.out
          rw [hA3, hB3] at hne
          have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
            GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨j + 3, by omega, by
              intro he; rw [he] at hne; simp at hne⟩))
          clear hne
          xcut (.next d)
          · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
              ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
              hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩
          · rw [← hus, hsp, h14, h15, hr8] at hm
            simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
            xsep hm
          · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - j)
            omega
        ·
          xrun hk
          all_goals
            replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
            replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hrcx := hrcx.out
            replace hjw := hjw.out; replace hs := hs.out; replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out
            replace hkpos := hkpos.out; replace hw33 := hw33.out; replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
            replace htop := htop.out; replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out
            replace hj0 := hj0.out; replace hw0 := hw0.out; replace hj4 := hj4.out; replace hcx := hcx.out; replace hdx := hdx.out
            replace hcb0 := hcb0.out; replace hA0 := hA0.out; replace hB0 := hB0.out; replace hcb1 := hcb1.out; replace hA1 := hA1.out
            replace hB1 := hB1.out; replace hcb2 := hcb2.out; replace hA2 := hA2.out; replace hB2 := hB2.out; replace hcb3 := hcb3.out
            replace hA3 := hA3.out; replace hB3 := hB3.out
            have q0 := hbr0.out
            rw [hA0, hB0] at q0
            have q1 := hbr1.out
            rw [hA1, hB1] at q1
            have q2 := hbr2.out
            rw [hA2, hB2] at q2
            have q3 := hbr3.out
            rw [hA3, hB3] at q3
            have hkw' : ∀ i, i < j + 4 → u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
                u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i)) := by
              intro i hi
              rcases Nat.lt_or_ge i j with h | h
              · exact hkw i h
              · rcases (by omega : i = j + 0 ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3) with h | h | h | h <;> rw [h]
                · exact q0.symm
                · exact q1.symm
                · exact q2.symm
                · exact q3.symm
            clear q0 q1 q2 q3 hbr0 hbr1 hbr2 hbr3
          ·
            have hge : s.regs.rdi.toBitVec.ult (s.regs.rcx.toBitVec + 8#64) = false := by with_reducible assumption
            have hj8 : genOff x.v + 1 + (j + 4) + 4 ≤ x.v.words := by
              rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hdx, hrdi] at hge
              omega
            xcut (.clong d (j + 4))
            · exact ⟨⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
              ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
              hr8, hr10, hd, hprev⟩, hrax⟩, hs, hlow, htag, hr11, hcx, by omega, hkw'⟩,
                by omega, hj8⟩
            · rw [← hus, hsp, h14, h15, hr8] at hm
              simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
              xsep hm
            · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - (j + 4)) < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - j)
              omega
          ·
            have hlt : (s.regs.rcx.toBitVec + 4#64).ult s.regs.rdi.toBitVec = true := by with_reducible assumption
            have hj5 : genOff x.v + 1 + (j + 4) < x.v.words := by
              rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx, hrdi] at hlt
              omega
            xcut (.cmp d (j + 4))
            · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
              ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
              hr8, hr10, hd, hprev⟩, hrax⟩, hs, hlow, htag, hr11, hcx, hj5, hkw'⟩
            · rw [← hus, hsp, h14, h15, hr8] at hm
              simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
              xsep hm
            · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 37 + (x.v.words - (j + 4)) < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - j)
              omega
          ·
            have hlt : (s.regs.rcx.toBitVec + 4#64).ult s.regs.rdi.toBitVec = false := by with_reducible assumption
            have hjL : j + 4 = (genKeyWords x.v).length := by
              rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hcx, hrdi] at hlt
              omega
            have hv := GenOKx.hit_var hg hok.wf2 hok.arena hp hcand hvar hfit (varBounds_of_kids hok.wf hkids) hwl hs hlow htag
              (fun i hi => hkw' i (by omega))
            xcut (.hit d)
            · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
              ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
              hr8, hr10, hd, hprev⟩, hrax⟩, hv⟩
            · rw [← hus, hsp, h14, h15, hr8] at hm
              simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
              xsep hm
            · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - j)
              omega

end ConLecheX86.F2.Prove.Store.GenVar
