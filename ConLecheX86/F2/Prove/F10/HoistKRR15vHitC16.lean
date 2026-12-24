import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F10.HoistKRR15vAC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistPUC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

/-! `r_vprobeK`, the branch class `hit` (see HoistRR15v). -/

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

set_option maxHeartbeats 20000000 in
/-- `vprobe`, the slot holds this generation (seen, or the next probe). -/
theorem x15v_hitK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (e d : Nat)
    (hSeq : im.vs.getD (probeAt g.vlg e d) 0#64 >>> 32 = BitVec.ofNat 64 (genOf x.o.m (og.tg.insert w.k (opI x og.o)))) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.vprobe g im og w e d) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨hbase, hh2t, hwk, hweq, he32, hrdx, hrax, hr10, hr8, hr9, hd, hprev⟩ := hpre
  obtain ⟨hcom, hfix, hgeo, hlen⟩ := id hbase
  obtain ⟨hrsp, h14, h15, hdf, hkept, hRd, hWr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
    hm6, hmn, hn28, htop⟩ := id hcom
  obtain ⟨⟨hgl10, hgl31, hneed⟩, hv10, hv26, hgsum⟩ := id hgeo
  obtain ⟨hlix, hlts, hlos, hlvs, hlsk, hlcs⟩ := id hlen
  obtain ⟨hfixA, hfixL, hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf78⟩ := id hfix
  obtain ⟨hf6, hf7, hf9⟩ := id hfixL
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, hstk, h21, h22, h17, hr12, hr13, hvis, h23,
    hvc, hrs, hrbx, hrbp, hcs⟩ := id hwk
  have hfwl : im.fw.length = 79 := hfix.1.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hHw : WrOK (hiOf x).hb (hxOf x) := by
    have h1 : WrOK x.hi.hb x.hi.area.length := hha.1
    have h2 : x.hi.area = List.replicate (hxOf x) 0 := hneeds.zero
    rw [h2, List.length_replicate] at h1
    exact h1
  have hvo : vOff x.o.m g + 8 * 2 ^ g.vlg ≤ hxOf x := hgsum
  have hVw : WrOK (aV x g) (8 * 2 ^ g.vlg) := by
    refine WrOK.within hHw ?_
    show ((hiOf x).hb + BitVec.ofNat 64 (vOff x.o.m g) - (hiOf x).hb).toNat + 8 * 2 ^ g.vlg ≤ hxOf x
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    exact hvo
  have hV26 : 2 ^ g.vlg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hv26
  have hP : probeAt g.vlg e d < 2 ^ g.vlg := probeAt_lt _ _ _
  have hraxN : s.regs.rax.toBitVec.toNat = probeAt g.vlg e d := by
    rw [hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hrdxN : s.regs.rdx.toBitVec.toNat = e := by
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hdecE : (x.st.decodeE e).isSome := hweq.2 e (List.mem_cons_self ..)
  obtain ⟨v, hv⟩ := dec_view hdecE
  obtain ⟨he3', he6', he8', hei, htag, hfld⟩ := arena_node hok hv
  have he3 : e + 3 ≤ x.img.us.length := he3'
  clear he3' he6' he8'
  have hrdxL : s.regs.rdx.toBitVec.toNat < x.img.us.length := by rw [hrdxN]; lia
  have hE8 : (s.regs.rdx.toBitVec * 8#64).toNat = 8 * e := by
    rw [BitVec.toNat_mul, hrdxN, BitVec.toNat_ofNat]; lia
  have hgenlt : genOf x.o.m (og.tg.insert w.k (opI x og.o)) < 2 ^ 32 := hvis.gen_lt
  have hgenpos : 1 ≤ genOf x.o.m (og.tg.insert w.k (opI x og.o)) := hvis.gen_pos
  have hvc26 : w.vcnt ≤ 2 ^ 25 :=
    Nat.le_trans hvc (Nat.pow_le_pow_right (by decide) (by lia))
  have hR0 : R0Of x g ≤ 2 ^ 32 := x15v_R0_leK x g
  have hroom0 : (dsCur x og w).length + w.ws.length ≤ R0Of x g := hstk.room
  have e5 : im.fw.getD 5 0#64 = (hiOf x).hb := hf5
  have e7 : im.fw.getD 7 0#64 = BitVec.ofNat 64 (64 - g.lg) := hf7
  have e11 : im.fw.getD 11 0#64 = BitVec.ofNat 64 (2 ^ g.vlg - 1) := hf11
  have e13 : im.fw.getD 13 0#64 = BitVec.ofNat 64 (2 ^ (g.vlg - 1)) := hf13
  have e17 : im.fw.getD 17 0#64 =
    BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length) := h17
  have e21 : im.fw.getD 21 0#64 = BitVec.ofNat 64 (dsCur x og w).length := h21
  have e22 : im.fw.getD 22 0#64 = BitVec.ofNat 64 w.ws.length := h22
  have e23 : im.fw.getD 23 0#64 = BitVec.ofNat 64 w.vcnt := h23
  have hA8 : (s.regs.rax.toBitVec * 8#64).toNat / 8 = probeAt g.vlg e d := by
    rw [BitVec.toNat_mul, hraxN, BitVec.toNat_ofNat]; lia
  have hD8 : (s.regs.rdx.toBitVec * 8#64).toNat / 8 = e := by rw [hE8]; lia
  have hr9N : s.regs.r9.toBitVec.toNat = genOf x.o.m (og.tg.insert w.k (opI x og.o)) := by
    rw [hr9, BitVec.toNat_ofNat]; lia
  have hor : s.regs.r9.toBitVec <<< 32 ||| s.regs.rdx.toBitVec =
      vEnc (genOf x.o.m (og.tg.insert w.k (opI x og.o))) e := x15v_or_shiftK hgenlt he32 hr9N hrdxN
  have hvs1 : im.vs.set ((s.regs.rax.toBitVec * 8#64).toNat / 8)
      (s.regs.r9.toBitVec <<< 32 ||| s.regs.rdx.toBitVec) =
      im.vs.set (probeAt g.vlg e d) (vEnc (genOf x.o.m (og.tg.insert w.k (opI x og.o))) e) := by
    rw [hA8, hor]
  have hfw1 : im.fw.set 23 (im.fw.getD 23 0#64 + 1#64) =
      im.fw.set 23 (BitVec.ofNat 64 (w.vcnt + 1)) := by
    rw [e23, x15v_add1K _ (by lia)]
  have hW8 : (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 8#64 + 8#64
      - s.regs.r15.toBitVec).toNat = 8 * e + 8 := by
    have ee : ∀ (P : BitVec 64),
        s.regs.r15.toBitVec + P + 8#64 - s.regs.r15.toBitVec = P + 8#64 := by
      intro P; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [ee, BitVec.toNat_add, hE8, h8]
    lia
  have hPart12 : (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 8#64 + 12#64
      - s.regs.r15.toBitVec).toNat = 8 * e + 12 := by
    have ee : ∀ (P : BitVec 64),
        s.regs.r15.toBitVec + P + 12#64 - s.regs.r15.toBitVec = P + 12#64 := by
      intro P; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h8 : (12#64 : BitVec 64).toNat = 12 := rfl
    rw [ee, BitVec.toNat_add, hE8, h8]
    lia
  have h24x : (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 8#64 + 24#64
      - s.regs.r15.toBitVec).toNat = 8 * e + 24 := by
    have ee : ∀ (P : BitVec 64),
        s.regs.r15.toBitVec + P + 24#64 - s.regs.r15.toBitVec = P + 24#64 := by
      intro P; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h8 : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [ee, BitVec.toNat_add, hE8, h8]
    lia
  have hj8 : (8 * e + 8) / 8 = e + 1 := by lia
  have hm8 : (8 * e + 8) % 8 = 0 := by lia
  have hj12 : (8 * e + 12) / 8 = e + 1 := by lia
  have hm12 : (8 * e + 12) % 8 = 4 := by lia
  have hj24 : (8 * e + 24) / 8 = e + 3 := by lia
  have hm24 : (8 * e + 24) % 8 = 0 := by lia
  have hr13H : s.regs.r13.toBitVec = (hiOf x).hb +
      BitVec.ofNat 64 (sOff x.o.m g + 4 * (R0Of x g - w.ws.length)) := by
    rw [hr13]
    show (hiOf x).hb + BitVec.ofNat 64 (sOff x.o.m g)
      + BitVec.ofNat 64 (4 * (R0Of x g - w.ws.length)) = _
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hsend : sOff x.o.m g + 4 * R0Of x g ≤ hxOf x := by
    have hg := hgeo.2.2.2
    simp only [sOff, R0Of, r10Of] at hg ⊢
    lia
  have hS : im.vs.getD (BitVec.toNat (s.regs.rax.toBitVec * 8#64) / 8) 0#64 >>> 32 = s.regs.r9.toBitVec := by
    rw [hA8, hr9]; exact hSeq
  rw [← hr8] at hVw
  simp only [fr, bodyC, areaC, StoreCells2] at hmem ⊢
  rw [← hr8] at hmem ⊢
  have E0 := fun (_ : Unit) => (⟨⟨hSeq, hx34, hweq, he32, hrdx, hrax, hr10, hr8, hr9⟩, ⟨hd, hrsp, h14, h15, hdf, hmc,
      hm6, hmn, hn28⟩, ⟨htop, hgl10, hgl31, hneed, hv10, hv26, hgsum, hlix, hlts⟩, ⟨hlos, hlsk, hlcs, hf5, hf10, hf11,
      hf12, hf13, hf14⟩, ⟨hf15, hf16, hf78, hf6, hf7, hf9, hgi, hkM, hik⟩, ⟨htgk, h21, h22, h17, hr12, hr13, h23, hvc,
      hrbx⟩, ⟨hrbp, hcs, hBw, hHw, hvo, hrdxN, hei, htag, he3⟩, ⟨hrdxL, hE8, hgenlt, hgenpos, hvc26, hR0, hroom0, e5,
      e7⟩, ⟨e11, e13, e17, e21, e22, e23, hA8, hD8, hr9N⟩, ⟨hor, hvs1, hfw1, hW8, hPart12, h24x, hj8, hm8, hj12⟩, ⟨hm12,
      hj24, hm24, hr13H, hsend⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hSeq hx34 hweq he32 hrdx hrax hr10 hr8 hr9 hd hrsp h14 h15 hdf hmc hm6 hmn hn28 htop hgl10 hgl31 hneed hv10
    hv26 hgsum hlix hlts hlos hlsk hlcs hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hf6 hf7 hf9 hgi hkM hik htgk h21
    h22 h17 hr12 hr13 h23 hvc hrbx hrbp hcs hBw hHw hvo hrdxN hei htag he3 hrdxL hE8 hgenlt hgenpos hvc26 hR0 hroom0
    e5 e7 e11 e13 e17 e21 e22 e23 hA8 hD8 hr9N hor hvs1 hfw1 hW8 hPart12 h24x hj8 hm8 hj12 hm12 hj24 hm24 hr13H hsend
  xrun hk
  all_goals obtain ⟨⟨hSeq, hx34, hweq, he32, hrdx, hrax, hr10, hr8, hr9⟩, ⟨hd, hrsp, h14, h15, hdf, hmc, hm6, hmn,
              hn28⟩, ⟨htop, hgl10, hgl31, hneed, hv10, hv26, hgsum, hlix, hlts⟩, ⟨hlos, hlsk, hlcs, hf5, hf10, hf11,
              hf12, hf13, hf14⟩, ⟨hf15, hf16, hf78, hf6, hf7, hf9, hgi, hkM, hik⟩, ⟨htgk, h21, h22, h17, hr12, hr13,
              h23, hvc, hrbx⟩, ⟨hrbp, hcs, hBw, hHw, hvo, hrdxN, hei, htag, he3⟩, ⟨hrdxL, hE8, hgenlt, hgenpos, hvc26,
              hR0, hroom0, e5, e7⟩, ⟨e11, e13, e17, e21, e22, e23, hA8, hD8, hr9N⟩, ⟨hor, hvs1, hfw1, hW8, hPart12, h24x,
              hj8, hm8, hj12⟩, ⟨hm12, hj24, hm24, hr13H, hsend⟩⟩ := E0 ()
  all_goals first | x15v_killK | skip
  ·
    rename_i hgen hkey
    rw [hA8, hr9] at hgen
    rw [hA8, hrdx] at hkey
    have hgen' : hi32 (im.vs.getD (probeAt g.vlg e d) 0)
        = genOf x.o.m (og.tg.insert w.k (opI x og.o)) := x15v_hi32K hgenlt hgen
    have hkey' : lo32 (im.vs.getD (probeAt g.vlg e d) 0) = e := x15v_lo32K he32 hkey
    have hseen : w.seen.contains e = true := by
      have hf := vis_found hvis hP hgen'
      rwa [hkey'] at hf
    xcut (.wl g im og w)
    · exact ⟨hbase, hh2t, hwk, x15v_weq_mkK hweq (x15v_wseenK x.st w.seen w.acc _ hseen)
        (x15v_weq_headK hweq).2⟩
    · simp only [fr, bodyC, areaC, StoreCells2]
      rw [← hr8]
      xnormt
      xsep hm
    · simp only [dsCur, walkM]; lia
  ·
    rename_i _ _ hgen hkey _
    rw [hA8, hr9] at hgen
    rw [hA8, hrdx] at hkey
    have hgen' : hi32 (im.vs.getD (probeAt g.vlg e d) 0)
        = genOf x.o.m (og.tg.insert w.k (opI x og.o)) := x15v_hi32K hgenlt hgen
    have hkey' : lo32 (im.vs.getD (probeAt g.vlg e d) 0) ≠ e := x15v_lo32_neK he32 hkey
    have hb : ∀ d' < d + 1, hi32 (im.vs.getD (probeAt g.vlg e d') 0)
        = genOf x.o.m (og.tg.insert w.k (opI x og.o)) := by
      intro d' hd'
      rcases Nat.lt_or_ge d' d with h | h
      · exact (hprev d' h).1
      · have he : d' = d := by lia
        rw [he]; exact hgen'
    have hle : d + 1 ≤ w.vcnt := vis_probe_le hvis (by lia) hb
    have hvlt : 2 ^ (g.vlg - 1) < 2 ^ g.vlg := Nat.pow_lt_pow_right (by decide) (by lia)
    have hd1 : d + 1 < 2 ^ g.vlg := by lia
    xcut (.vprobe g im og w e (d + 1))
    · refine ⟨hbase, hh2t, hwk, hweq, he32, hrdx, ?_, hr10, hr8, hr9, hd1, ?_⟩
      · rw [hrax, hr10, e11]; exact probeAt_next g.vlg _ _ (by lia)
      · intro d' hd'
        rcases Nat.lt_or_ge d' d with h | h
        · exact hprev d' h
        · have he : d' = d := by lia
          rw [he]; exact ⟨hgen', hkey'⟩
    · simp only [fr, bodyC, areaC, StoreCells2]
      rw [← hr8]
      xnormt
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F10.HoistC16
