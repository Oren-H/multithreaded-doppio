import ConLecheX86.F2.Prove.Walk.GoMAppALem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

open ConLecheX86.F2.Prove.Store (Behind.behind_none Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.unit_back Behind.tag_five)

set_option maxHeartbeats 16000000 in
/-- The region `appA` when the arena ends right behind the younger child. -/
theorem r_appA_new {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (f' a' : Nat)
    (hends : max f' a' + 3 = c.img.top) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appA c f' a') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hax, hcont, hf', ha', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, hr13x, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva hwW
  have hlo13 : BitVec.setWidth 32 s.regs.r13.toBitVec = x.gen := by
    rw [h13, show t.regs.r13.toBitVec = BitVec.setWidth 64 x.gen from hr13x rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := x.gen.isLt
    lia
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hf2, hfw, hf32⟩ := MkApp.kid_facts2 hc.ok hf'
  obtain ⟨ha2, haw, ha32⟩ := MkApp.kid_facts2 hc.ok ha'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hws : c.img.us.length ≤ 2 ^ 32 := hc.ok.arena.len ▸ hc.ok.wf2.cap_le
  have hpow : c.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hc.ok.tapp.lg_le
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsls := slotOf_lt (keyOf x t)
  have hAw : aWords = 2097152 := rfl
  have hKs : kSlots = 65536 := rfl
  have hJ : 2 * slotOf (keyOf x t) + 1 < c.ws.length := by
    rw [hc.wlen]; simp only [aWords, kWords, kSlots] at hsls ⊢; lia
  have hW : 16 * slotOf (keyOf x t) + 16 < 2 ^ 64 := by simp only [kSlots] at hsls; lia
  obtain ⟨Y, hY, hYe⟩ : ∃ Y : BitVec 64, Y.toNat = 16 * slotOf (keyOf x t) ∧ slotAddr x t = x.wbase + Y :=
    ⟨BitVec.ofNat 64 (16 * slotOf (keyOf x t)), by rw [BitVec.toNat_ofNat]; lia, rfl⟩
  have ho0 : (x.wbase + Y - x.wbase).toNat = 16 * slotOf (keyOf x t) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ho8 : (x.wbase + Y + 8#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ho12 : (x.wbase + Y + 12#64 - x.wbase).toNat = 16 * slotOf (keyOf x t) + 12 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have i0 : Y.toNat / 8 = 2 * slotOf (keyOf x t) := by lia
  have i8 : (Y.toNat + 8) / 8 = 2 * slotOf (keyOf x t) + 1 := by lia
  have i12 : (Y.toNat + 12) / 8 = 2 * slotOf (keyOf x t) + 1 := by lia
  have r8 : (Y.toNat + 8) % 8 = 0 := by lia
  have r12 : (Y.toNat + 12) % 8 = 4 := by lia
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [e24, e16, e8, e0, ← h14, ← h15, hYe]
  xstep 6
  have hM := Behind.max_reg hax hbx hf32 ha32
  have hkey : s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = pack f' a' := ConLecheX86.F2.Prove.Walk.GoM.key_lea hbx hax hf32 ha32
  have hAs : (s.regs.rax.toBitVec <<< 32 >>> 32).toNat = a' := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hax, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; lia
  generalize BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rax.toBitVec).ult (BitVec.setWidth 32 s.regs.rbx.toBitVec) = true
    then BitVec.setWidth 32 s.regs.rbx.toBitVec else BitVec.setWidth 32 s.regs.rax.toBitVec) = M at hM ⊢
  generalize s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = K at hkey ⊢
  generalize s.regs.rax.toBitVec <<< 32 = A0 at hAs ⊢
  have hM3 : (M + 3#64).toNat = max f' a' + 3 := by rw [BitVec.toNat_add, hM]; simp only [BitVec.toNat_ofNat]; lia
  have htopn : c.img.top < 2 ^ 64 := by have h1 := hc.ok.top; have h2 := hc.ok.wf2.top_le; have h3 := hc.ok.wf2.cap_le; lia
  xstep 3
  ·
    have hMt : M + 3#64 = BitVec.ofNat 64 c.img.top := by assumption
    have htop := hends
    rw [hMt]
    try simp only [MkApp.n_mk]
    xrun hk
    ·
      xend
      exact go_exh h14 h15 hdf (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) (by
        rw [← sepConj_assoc] at hm; exact hm)
    ·
      have hroom : (BitVec.ofNat 64 (c.img.limit - 3)).ult (BitVec.ofNat 64 c.img.top) = false := by assumption
      have htop3 : c.img.top + 3 ≤ c.img.us.length := by
        have hlimw : c.img.limit = c.img.us.length := hc.ok.limit.trans hc.ok.arena.len.symm
        have hl := hc.ok.wf2.top_le
        have hcp := hc.ok.wf2.cap_le
        have h2 := hc.ok.wf2.top_two
        have ht := hc.ok.top
        have hli := hc.ok.limit
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
        lia
      have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 c.img.top * 4#64) (4 * (c.img.us.length - c.img.top)) := by
        first
          | exact hsa'.wr.unit (by rw [BitVec.toNat_ofNat]; lia) hc.ok.floor (by lia) hws
          | (rw [h15]; exact hsa'.wr.unit (by rw [BitVec.toNat_ofNat]; lia) hc.ok.floor (by lia) hws)
      xrun hk
      xend
      have htopN : (BitVec.ofNat 64 c.img.top).toNat = c.img.top := by rw [BitVec.toNat_ofNat]; lia
      have hroom' : c.st.top + 3 ≤ c.st.cap := by rw [← hc.ok.top, ← hc.ok.arena.len]; exact htop3
      obtain ⟨st', hmk, hok'⟩ := hc.ok.new_app hf' ha' htop hroom' (MkApp.hdrApp5_ok hc.ok.arena hf' ha') (MkApp.hdrApp5_fvr _ _ _)
      have hgr := Grow2.new c.img f' a' (MkApp.hdrApp5 (c.img.us.getD f' 0) (c.img.us.getD a' 0))
      obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
      obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
      have hspec := mkApp2_spec hc.ok.wf hef hea hmk
      have hc1 := hc.maker hok' (cal.keep.app hmk hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      refine put_end (t := t) hargs hdd (by lia) _ (BitVec.setWidth 32 (BitVec.ofNat 64 c.img.top))
        (by rw [BitVec.toNat_setWidth, htopN, hc.ok.top]; exact Nat.mod_eq_of_lt (by rw [← hc.ok.top]; lia))
        (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩
        (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
        (by show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c.img.top))).toNat = _
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, htopN, hc.ok.top, Nat.mod_eq_of_lt (by rw [← hc.ok.top]; lia : c.st.top < 2 ^ 32)]
            exact Nat.mod_eq_of_lt (by rw [← hc.ok.top]; lia)) (hcont _ _ hmk) hc1 ?_
      rw [i0, i8, i12, r8, r12, hlo13, hkey, pack_loU, pack_hiU hf32, hbx, hAs, htopN, MkApp.hdr3_fold, ofNat_add_ofNat,
        ← e0, ← e16, ← e8, ← e24, h14, h15, ← hYe] at hm
      simp only [cellsAt, St.put, wPut, newImg2, HotImg.n, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
      xsep hm
  · have h0 : (M + 3#64 == BitVec.ofNat 64 c.img.top) = false := by assumption
    have h1 : M + 3#64 = BitVec.ofNat 64 c.img.top := BitVec.eq_of_toNat_eq (by
      rw [hM3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htopn, hends])
    rw [h1] at h0; simp at h0

end ConLecheX86.F2.Prove.Walk.GoM
