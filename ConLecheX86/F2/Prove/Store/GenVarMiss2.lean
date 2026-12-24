import ConLecheX86.F2.Prove.Store.GenVarCuts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_zero left_succ left_low4 left_above)

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hd, hprev⟩, hrax⟩, hz'⟩ := hpre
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
  have hi : s.regs.rax.toBitVec.toNat / 8 = slotAt x d := by omega
  rw [hus]
  have hT4 : WrOK (s.regs.r9.toBitVec + 4#64) 4 := by
    have ht := hok.top
    have e : s.regs.r9.toBitVec + 4#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.img.top + 4) := by
      rw [hr9, ← ConLecheX86.Prove.Store.unit_adr (i := BitVec.ofNat 64 x.img.top) (g := x.img.top) (by rw [BitVec.toNat_ofNat]; omega) 4]
    rw [e]
    exact hP.2.at (j := x.img.top) (o := 4) (n := 4) (by have := hok.floor; omega) (by omega) hlen32
  xrun hk
  ·
    xend; exact var_exh hsp h14 h15 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    xend
    have hwf := hok.wf
    have hwf2 := hok.wf2
    have ht := hok.top
    have hli := hok.limit
    have hcap := hwf2.cap_le
    have htl := hwf2.top_le
    have hlenw := hok.arena.len
    have hroom' : x.st.top + x.v.units ≤ x.st.cap := by omega
    have htop32 : x.img.top < 2 ^ 32 := by omega
    have hlim : x.g.count < x.g.limit := by
      have hl := hg.limit_lt
      have hcl := hg.limit
      rw [ult_ofNat_iff (by omega) (by omega)] at hcnt
      simpa using hcnt
    have hin := var_inGen hvar
    have habs := hg.absent hwf hin (notLet_of_var hvar) hz' (fun e he => (hprev e he).2)
    obtain ⟨st', hint, hok', hg', hp'⟩ := StoreImgOK2.miss_var hok hg hp hvar hkids hfit hcand hev habs hroom'
      (BitVec.ofNat 32 (hash32 x.v)) hz' (fun e he => (hprev e he).1) hlim
    rw [← ht] at hg'
    have hrdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.v.words := by
      apply BitVec.eq_of_toNat_eq; rw [hrdi, BitVec.toNat_ofNat]; omega
    have hraxm : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.img.top))).toNat = x.img.top := by
      rw [rax32V (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine var_ret st' (varImg2 x.img x.v (BitVec.ofNat 32 (hash32 x.v)))
      (x.g.put (slotAt x d) (slotWord x.v x.img.top))
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, hok', hg', hp', Grow2.var _ _ _, rfl, rfl, ?_, pad_top hvar hev _, ⟨rfl, rfl⟩⟩ ?_
    · rw [hint, hraxm, ht]
    · rw [hraxm]; exact fresh_var hvar hcand _
    · show m ⊨ _
      rw [idx_r9_4 hr9 (by omega), hU.put, hi, hr10, setWidth32_ofNatV (hash32_lt _), slot_orV htop32, hrdi',
        top_units hu, ofNat_add_ofNat, hsp, h14, h15, hr8] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells, GenCells, varImg2, gput_baseV, gput_lgV, gput_countV,
        gput_limitV, gput_flgV, gput_slotsV, GenImg.put_n]
      xsep hm

end ConLecheX86.F2.Prove.Store.GenVar
