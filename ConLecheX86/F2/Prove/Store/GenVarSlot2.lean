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
theorem r_tag {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.tag d) := by
  xenter hk
  obtain ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩, hr11, hlow⟩ := hpre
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
  have h9n := r9_toNat hr9 (by omega)
  have hs : x.g.slot (slotAt x d) ≠ 0#64 := slot_ne_of_lowV hvar hlow
  obtain ⟨v', hv', hin', hh1, hh32, hhtop, hhlow⟩ := hg.occupied hok.wf hwl hs
  have hw2 := gen_two_le_words v'
  have hr11n : (s.regs.r11.toBitVec >>> 32).toNat = x.g.hdl (slotAt x d) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr11]; rfl
  have hb2 : (s.regs.r11.toBitVec >>> 32).toNat < us'.length := by omega
  have hb32 : (s.regs.r11.toBitVec >>> 32).toNat < 2 ^ 32 := by omega
  have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
  have hgh : us'.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32 = x.img.us.getD (x.g.hdl (slotAt x d)) 0#32 := by
    rw [hr11n]; exact hU.ne _ (by omega)
  have hgt : us'.getD (BitVec.ofNat 64 x.img.top).toNat 0#32 = x.img.us.getD x.img.top 0#32 := by
    rw [hT]; exact hU.ne _ (by omega)
  rw [hus]
  have aT : RdOK s.regs.r9.toBitVec 1 := by rw [hr9]; exact FixRun.rd_unit0 hB (by omega)
  have aN : RdOK (s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64) 1 := FixRun.rd_unit0 hB (by omega)
  refine FixRun.wpS_rdU (FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := BitVec.ofNat 64 x.img.top) (us := us') (by xent) (by omega))
    (fun rdT => ?_)
  rw [← hr9] at rdT
  refine FixRun.wpS_rdU (FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := s.regs.r11.toBitVec >>> 32) (us := us') (by xent) (by omega))
    (fun rdN => ?_)
  xstep 5
  ·
    have htne : (BitVec.setWidth 8 (us'.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
        BitVec.setWidth 8 (us'.getD (BitVec.ofNat 64 x.img.top).toNat 0#32)) = false := by with_reducible assumption
    rw [hgh, hgt] at htne
    have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inl (fld8_neU htne)))
    xcut (.next d)
    · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩
    · rw [← hus, hsp, h14, h15, hr8] at hm
      simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 39
      omega
  ·
    have htE : BitVec.setWidth 8 (us'.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
        BitVec.setWidth 8 (us'.getD (BitVec.ofNat 64 x.img.top).toNat 0#32) := by with_reducible assumption
    rw [hgh, hgt] at htE
    have htag := fld8_eqU htE
    clear htE
    have hof := var_off hvar
    have hsh : s.regs.r11.toBitVec >>> 32 = BitVec.ofNat 64 (x.g.hdl (slotAt x d)) :=
      slot_shr32_eq (by rw [hr11]; rfl)
    have h11' : s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (x.g.hdl (slotAt x d)) * 4#64 := by rw [hsh]
    have hcb0 := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag (j := 0) (by omega) (Or.inl rfl)
    have hcx : (s.regs.rsi.toBitVec + 2#64).toNat = genOff x.v + 1 + 1 := by
      rw [BitVec.toNat_add, hrsi]
      simp only [BitVec.toNat_ofNat]
      omega
    have oA0 : (s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64 + s.regs.rsi.toBitVec * 8#64 + 8#64 -
        s.regs.r15.toBitVec).toNat = 4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0)) :=
      off_r9_8 h11' hrsi (by omega) (by omega)
    have oB0 : (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 8#64 + 8#64 - s.regs.r15.toBitVec).toNat =
        4 * (x.img.top + 2 * (genOff x.v + 1 + 0)) := off_r9_8 hr9 hrsi (by omega) (by omega)
    have hA0 : u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0)) =
        u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0)) := hU.u64 (by omega) (by omega)
    have hB0 : u64At us' (x.img.top + 2 * (genOff x.v + 1 + 0)) =
        u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + 0)) := hU.u64 (by omega) (by omega)
    have bA0 : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0) + 1 < us'.length := by omega
    have bB0 : x.img.top + 2 * (genOff x.v + 1 + 0) + 1 < us'.length := by omega
    have rA0 : RdOK (s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64 + s.regs.rsi.toBitVec * 8#64 + 8#64) 8 :=
      RdOK.within hB (by rw [oA0]; omega)
    have rB0 : RdOK (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 8#64 + 8#64) 8 := RdOK.within hB (by rw [oB0]; omega)
    refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oA0 bA0) (fun rdA0 => ?_)
    refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oB0 bB0) (fun rdB0 => ?_)
    rw [hA0] at rdA0
    rw [hB0] at rdB0
    clear oA0 oB0 hA0 hB0
    replace hroom := Keep.mk hroom
    replace hev := Keep.mk hev
    replace hrdi := Keep.mk hrdi
    replace hrsi := Keep.mk hrsi
    replace hrax := Keep.mk hrax
    replace hd := Keep.mk hd
    replace hlow := Keep.mk hlow
    replace htag := Keep.mk htag
    replace hr11 := Keep.mk hr11
    replace hs := Keep.mk hs
    replace hlenl := Keep.mk hlenl
    replace hlen32 := Keep.mk hlen32
    replace hspan := Keep.mk hspan
    replace hkpos := Keep.mk hkpos
    replace hw33 := Keep.mk hw33
    replace hu := Keep.mk hu
    replace hwl := Keep.mk hwl
    replace hslen := Keep.mk hslen
    replace hcb0 := Keep.mk hcb0
    replace htop := Keep.mk htop
    replace hr9 := Keep.mk hr9
    replace hci := Keep.mk hci
    replace hul := Keep.mk hul
    replace hn := Keep.mk hn
    replace h9n := Keep.mk h9n
    replace hv' := Keep.mk hv'
    replace hin' := Keep.mk hin'
    replace hh1 := Keep.mk hh1
    replace hh32 := Keep.mk hh32
    replace hhtop := Keep.mk hhtop
    replace hhlow := Keep.mk hhlow
    replace hw2 := Keep.mk hw2
    replace hr11n := Keep.mk hr11n
    replace hb2 := Keep.mk hb2
    replace hb32 := Keep.mk hb32
    replace hT := Keep.mk hT
    replace hgh := Keep.mk hgh
    replace hgt := Keep.mk hgt
    replace hof := Keep.mk hof
    replace hsh := Keep.mk hsh
    replace h11' := Keep.mk h11'
    replace hcx := Keep.mk hcx
    xstep 4
    all_goals (rename_i hbr; replace hbr := Keep.mk hbr)
    ·
      replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
      replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hs := hs.out
      replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out; replace hkpos := hkpos.out; replace hw33 := hw33.out
      replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out; replace hcb0 := hcb0.out; replace htop := htop.out
      replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out; replace h9n := h9n.out
      replace hv' := hv'.out; replace hin' := hin'.out; replace hh1 := hh1.out; replace hh32 := hh32.out; replace hhtop := hhtop.out
      replace hhlow := hhlow.out; replace hw2 := hw2.out; replace hr11n := hr11n.out; replace hb2 := hb2.out; replace hb32 := hb32.out
      replace hT := hT.out; replace hgh := hgh.out; replace hgt := hgt.out; replace hof := hof.out; replace hsh := hsh.out
      replace h11' := h11'.out; replace hcx := hcx.out
      have hne := hbr.out
      have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
        GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨0, hkpos, by
          intro he; rw [he] at hne; simp at hne⟩))
      clear hne hbr
      xcut (.next d)
      · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
          ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
          hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩
      · rw [← hus, hsp, h14, h15, hr8] at hm
        simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
        xsep hm
      · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 39
        omega
    ·
      xrun hk
      all_goals
        replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
        replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hs := hs.out
        replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out; replace hkpos := hkpos.out; replace hw33 := hw33.out
        replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out; replace hcb0 := hcb0.out; replace htop := htop.out
        replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out; replace h9n := h9n.out
        replace hv' := hv'.out; replace hin' := hin'.out; replace hh1 := hh1.out; replace hh32 := hh32.out; replace hhtop := hhtop.out
        replace hhlow := hhlow.out; replace hw2 := hw2.out; replace hr11n := hr11n.out; replace hb2 := hb2.out; replace hb32 := hb32.out
        replace hT := hT.out; replace hgh := hgh.out; replace hgt := hgt.out; replace hof := hof.out; replace hsh := hsh.out
        replace h11' := h11'.out; replace hcx := hcx.out
        have heq := hbr.out
        have hkw' : ∀ i, i < 1 → u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
            u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i)) := by
          intro i hi
          have : i = 0 := by omega
          rw [this]; exact heq.symm
        clear heq hbr
      ·
        have hlt : (s.regs.rsi.toBitVec + 2#64).ult s.regs.rdi.toBitVec = false := by with_reducible assumption
        have hjL : 1 = (genKeyWords x.v).length := by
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
        · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 39
          omega
      ·
        have hge : s.regs.rdi.toBitVec.ult 16#64 = false := by with_reducible assumption
        have hj5 : 16 ≤ x.v.words := by
          rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hrdi, show (16#64).toNat = 16 from rfl] at hge
          omega
        xcut (.clong d 1)
        · exact ⟨⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
          ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
          hr8, hr10, hd, hprev⟩, hrax⟩, hs, hlow, htag, h11', hcx, by omega, hkw'⟩,
            by decide, by omega⟩
        · rw [← hus, hsp, h14, h15, hr8] at hm
          simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
          xsep hm
        · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 38 + (x.v.words - 1) < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 39
          omega
      ·
        have hlt : (s.regs.rsi.toBitVec + 2#64).ult s.regs.rdi.toBitVec = true := by with_reducible assumption
        have hj1 : genOff x.v + 1 + 1 < x.v.words := by
          rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx, hrdi] at hlt
          omega
        xcut (.cmp d 1)
        · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
          ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
          hr8, hr10, hd, hprev⟩, hrax⟩, hs, hlow, htag, h11', hcx, hj1, hkw'⟩
        · rw [← hus, hsp, h14, h15, hr8] at hm
          simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
          xsep hm
        · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 37 + (x.v.words - 1) < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 39
          omega

set_option maxHeartbeats 4000000 in
theorem r_cmp {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d j : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.cmp d j) := by
  xenter hk
  obtain ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩, hs, hlow, htag, hr11, hrcx,
    hjw, hkw⟩ := hpre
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
  have hj0 : j = 0 ∨ u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0)) =
      u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + 0)) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inl h
    · exact Or.inr (hkw 0 h)
  have hcx : (s.regs.rcx.toBitVec + 1#64).toNat = genOff x.v + 1 + (j + 1) := by
    rw [BitVec.toNat_add, hrcx]
    simp only [BitVec.toNat_ofNat]
    omega
  have hcb0 := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag (j := j + 0) (by omega) hj0
  have oA0 : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat = 4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0))) := off_r9 hr11 hrcx (by omega)
  have oB0 : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat = 4 * (x.img.top + 2 * (genOff x.v + 1 + (j + 0))) := off_r9 hr9 hrcx (by omega)
  have hA0 : u64At us' (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0))) =
      u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0))) := hU.u64 (by omega) (by omega)
  have hB0 : u64At us' (x.img.top + 2 * (genOff x.v + 1 + (j + 0))) =
      u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + (j + 0))) := hU.u64 (by omega) (by omega)
  have bA0 : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (j + 0)) + 1 < us'.length := by omega
  have bB0 : x.img.top + 2 * (genOff x.v + 1 + (j + 0)) + 1 < us'.length := by omega
  have rA0 : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := RdOK.within hB (by rw [oA0]; omega)
  have rB0 : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 := RdOK.within hB (by rw [oB0]; omega)
  rw [hus]
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oA0 bA0) (fun rdA0 => ?_)
  refine FixRun.wpS_rdU (FixRun.rd_offU (by xent) oB0 bB0) (fun rdB0 => ?_)
  rw [hA0] at rdA0
  rw [hB0] at rdB0
  clear oA0 oB0 hA0 hB0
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
  replace hcx := Keep.mk hcx
  replace hj0 := Keep.mk hj0
  replace hcb0 := Keep.mk hcb0
  xstep 4
  all_goals (rename_i hbr; replace hbr := Keep.mk hbr)
  ·
    replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
    replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hrcx := hrcx.out
    replace hjw := hjw.out; replace hs := hs.out; replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out
    replace hkpos := hkpos.out; replace hw33 := hw33.out; replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
    replace htop := htop.out; replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out
    replace hcx := hcx.out; replace hj0 := hj0.out; replace hcb0 := hcb0.out
    have hne := hbr.out
    have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨j, by omega, by
        intro he; rw [he] at hne; simp at hne⟩))
    clear hne
    xcut (.next d)
    · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, hs, hnot⟩
    · rw [← hus, hsp, h14, h15, hr8] at hm
      simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 35 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 37 + (x.v.words - j)
      omega
  ·
    xrun hk
    all_goals
      replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out; replace hrax := hrax.out
      replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out; replace hr11 := hr11.out; replace hrcx := hrcx.out
      replace hjw := hjw.out; replace hs := hs.out; replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out
      replace hkpos := hkpos.out; replace hw33 := hw33.out; replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
      replace htop := htop.out; replace hr9 := hr9.out; replace hci := hci.out; replace hul := hul.out; replace hn := hn.out
      replace hcx := hcx.out; replace hj0 := hj0.out; replace hcb0 := hcb0.out
      have heq := hbr.out
      have hkw' : ∀ i, i < j + 1 → u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
          u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i)) := by
        intro i hi
        rcases Nat.lt_or_ge i j with h | h
        · exact hkw i h
        · rw [show i = j by omega]; exact heq.symm
      clear heq hbr
    ·
      have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = true := by with_reducible assumption
      have hj1 : genOff x.v + 1 + (j + 1) < x.v.words := by
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, hcx, hrdi] at hlt
        omega
      xcut (.cmp d (j + 1))
      · exact ⟨⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hd, hprev⟩, hrax⟩, hs, hlow, htag, hr11, hcx, hj1, hkw'⟩
      · rw [← hus, hsp, h14, h15, hr8] at hm
        simp only [CutMem, cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
        xsep hm
      · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 37 + (x.v.words - (j + 1)) <
          2 ^ 40 * (x.g.seqLen - d) + 2 ^ 37 + (x.v.words - j)
        omega
    ·
      have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = false := by with_reducible assumption
      have hjL : j + 1 = (genKeyWords x.v).length := by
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
      · show 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 36 < 2 ^ 40 * (x.g.seqLen - d) + 2 ^ 37 + (x.v.words - j)
        omega

set_option maxHeartbeats 4000000 in
theorem r_hit {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.hit d) := by
  xenter hk
  obtain ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩, hv⟩ := hpre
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
  obtain ⟨hh2, hhtop⟩ := GenChunkMk.gen_span2 hok.wf2 hv
  obtain ⟨i, hieq⟩ : ∃ i, slotAt x d = i := ⟨_, rfl⟩
  have hra : s.regs.rax.toBitVec.toNat = 8 * i := by rw [← hieq]; exact hrax
  have hin : i < x.g.n := by rw [← hieq]; exact hwl
  have hil : i < x.g.slots.length := by omega
  rw [hus]
  xrun hk
  xend
  have hrax' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD ((s.regs.rax.toBitVec.toNat + 4) / 8)
      0#64 >>> (8 * ((s.regs.rax.toBitVec.toNat + 4) % 8))))).toNat = x.g.hdl (slotAt x d) := by
    have h1 : (s.regs.rax.toBitVec.toNat + 4) / 8 = slotAt x d := by omega
    have h2 : (s.regs.rax.toBitVec.toNat + 4) % 8 = 4 := by omega
    rw [h1, h2]
    exact slot_hi32_toNat _
  refine var_ret x.st (cimg x d) x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, cimg_ok hok hvar hev d, hg, cimg_pay hok hp d, cimg_grow x d, rfl, rfl, ?_,
      pad_top hvar hev _, ⟨rfl, rfl⟩⟩ ?_
  · rw [intern2_hit hok.wf hv, hrax']
  · intro w _ hle
    exfalso
    have hle' : x.img.top ≤ x.g.hdl (slotAt x d) := by rw [← hrax']; exact hle
    have := Node.units_pos x.v
    simp only [Handle] at *
    omega
  · show m ⊨ _
    rw [← hus, hsp, h14, h15, hr8] at hm
    simp only [cimg, StoreCells2, HotCellsApp2, HotCells, GenCells]
    xsep hm

end ConLecheX86.F2.Prove.Store.GenVar
