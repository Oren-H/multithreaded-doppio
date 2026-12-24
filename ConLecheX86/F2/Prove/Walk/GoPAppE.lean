import ConLecheX86.F2.Prove.Store.AppKey
import ConLecheX86.F2.Prove.Walk.GoPApp
import ConLecheX86.F2.Prove.Walk.GoMAppALem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

variable [XHost]

open ConLecheX86.F2.Prove.Store.MkApp (hdrApp5 hdrApp5_ok hdrApp5_fvr)
open ConLecheX86.F2.Prove.Store (Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.tag_five)
open ConLecheX86.F2.Prove.Walk.GoM (rd_two_next acc_two_next rd_tag_back acc_tag_back rd_tag_at acc_tag_at)

omit [XHost] in
theorem first_place {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {K : BitVec 64} {f w : Nat} (hkey : K = pack f w) (h3 : 3 ≤ img.us.length) :
    ∃ (D : BitVec 64) (v : BitVec 32), D = BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * K) * (BitVec.ofNat 64 img.tapp.limit).unsigned) >>> 64) ∧
      D.toNat = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq img.tapp (pack f w) 0 ∧ (D * 4#64).toNat / 4 < img.tapp.slots.length ∧
      img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32 = v ∧ v.toNat + 3 ≤ img.us.length ∧
      img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq img.tapp (pack f w) 0) = (BitVec.setWidth 64 v).toNat := by
  have hhome : ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq img.tapp (pack f w) 0 < img.tapp.n := ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq_lt _ _ _
  have hpow : img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  obtain ⟨D, hD⟩ : ∃ D : BitVec 64, D = BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * K) * (BitVec.ofNat 64 img.tapp.limit).unsigned) >>> 64) := ⟨_, rfl⟩
  have hdx : D.toNat = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq img.tapp (pack f w) 0 := by rw [hD, hkey]; exact hok.tapp.first_step _
  have hidx : (D * 4#64).toNat / 4 = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq img.tapp (pack f w) 0 := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    lia
  refine ⟨D, _, hD, hdx, by rw [hidx, hok.tapp.len]; exact hhome, rfl, ?_, ?_⟩
  · rw [hidx]; exact ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hok h3 _ hhome
  · rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat, hidx]; rfl

set_option maxHeartbeats 4000000 in
theorem r_app_e {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (x : GoPArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a w : Nat) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.app_e f a w) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hv, hsi, hax, hw32, hrunf, hruna⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl, hr12⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hf32 : f < 2 ^ 32 := by
    have : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hdi32
    lia
  obtain ⟨-, -, -, ew, hew⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hda' hruna
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsay := hsa
  rw [← h14, ← h15] at hsay
  have hS := hsay.state
  have hB := hsay.arena
  have hT := hsay.tapp
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  have hdfs : (x.st.decodeE f).isSome := by rw [hdf']; rfl
  obtain ⟨hf2, hfw, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hdfs
  have hsl := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hok (by lia)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, PlainCells]
  rw [← h14, ← h15]
  xstep 3
  have hkey : s.regs.rsi.toBitVec + s.regs.rax.toBitVec * 1073741824#64 * 4#64 = pack f w := ConLecheX86.F2.Prove.Store.AppKey.key_mul hsi hax hf32 hw32
  have hAs : ((s.regs.rax.toBitVec * 1073741824#64) >>> 30).toNat = w := ConLecheX86.F2.Prove.Store.AppKey.arg_back hax hw32
  generalize s.regs.rsi.toBitVec + s.regs.rax.toBitVec * 1073741824#64 * 4#64 = K at hkey ⊢
  generalize s.regs.rax.toBitVec * 1073741824#64 = A0 at hAs ⊢
  obtain ⟨pA, hpA⟩ : ∃ p : Prop, p = ((A0 >>> 30).toNat = w) := ⟨_, rfl⟩
  have hAq : pA := by rw [hpA]; exact hAs
  clear hAs hax
  xstep 4
  obtain ⟨D, v, hD, hdx, hb4, hvs, hv3, hslot⟩ := first_place hok hkey (by lia)
  rw [← hD]
  clear hD
  have hhome : ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq x.img.tapp (pack f w) 0 < x.img.tapp.n := ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq_lt _ _ _
  xstep 1
  have hw1 : (BitVec.setWidth 64 v).toNat + 1 + 1 < x.img.us.length := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; lia
  rw [hvs]
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rd_two_next (a := s.regs.r15.toBitVec) (C := BitVec.setWidth 64 v) (by xent) hw1) (acc_two_next hB hws hw1))
    (OpRdM.of_rm RdM.reg64) ?_
  xnorm
  xstep 1
  ·
    rename_i hne
    have hNA : ConLecheX86.F2.Prove.Store.MkApp.NotApp x.img.us (BitVec.setWidth 64 v).toNat f w := app_notApp_of_u64 hkey hf32 hw32 hne
    clear hne
    xcut (.app_en f a w)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hv, hsi, hpA ▸ hAq, hw32, hrunf, hruna, hkey, rfl, hdx,
        by show (BitVec.setWidth 64 v).toNat < 2 ^ 32; rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; exact v.isLt, hslot.symm, by rw [hslot]; exact hNA⟩
    · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, PlainCells]
      rw [← h14, ← h15]
      xsep hm
  ·
    rename_i hq
    rw [hkey] at hq
    obtain ⟨h1, h2⟩ := pack_units hq hf32 hw32
    clear hq
    rw [← hslot] at h1 h2
    have h2' : x.img.us.getD (x.img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq x.img.tapp (pack f w) 0) + 2) 0 = BitVec.ofNat 32 w := h2
    have hmk := home_hit hok hhome hf32 hw32 hf2 h1 h2'
    have hr := go_app_run hv hf ha hrunf hruna hmk
    rw [hslot] at hr
    xrun hk
    xend
    refine ret_out hdd (Mid.of x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩
      (by first | exact hkept | exact Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hr hy0 ?_
    show m ⊨ _
    simp only [MidCells, Mid.of, StoreCells2, HotCellsApp2, HotCells, PlainCells]
    rw [← hspB, ← h14, ← h15]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
