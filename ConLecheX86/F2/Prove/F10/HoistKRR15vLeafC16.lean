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
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

/-! `r_vprobeK`, the branch class `leaf` (see HoistRR15v). -/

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

private theorem x15v_tagNeU (wd : BitVec 32) (c : Nat) (hc : c < 256)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 wd) == BitVec.ofNat 32 c) = false) :
    wd.toNat % 256 ≠ c := by
  intro he
  have hq : BitVec.setWidth 32 (BitVec.setWidth 8 wd) = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  simp [hq] at h

set_option hygiene false in
/-- `x15v_killK` for this class: a give-up, a slot of this generation (`hSne`), or a tag byte of unit `e`
that contradicts `hL<T>`. -/
local macro "x15v_killLU" : tactic => `(tactic| first
  | (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
  | (exfalso; have h' : im.vs.getD (BitVec.toNat (s.regs.rax.toBitVec * 8#64) / 8) 0#64 >>> 32 = s.regs.r9.toBitVec := by assumption
     rw [hA8, hr9] at h'; exact hSne h')
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 5#32 := by assumption
     rw [hrdxN] at h'; exact hL5 h')
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 4#32 := by assumption
     rw [hrdxN] at h'; exact hL4 h')
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 6#32 := by assumption
     rw [hrdxN] at h'; exact hL6 h')
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 7#32 := by assumption
     rw [hrdxN] at h'; exact hL7 h')
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 8#32 := by assumption
     rw [hrdxN] at h'; exact hL8 h')
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 11#32 := by assumption
     rw [hrdxN] at h'; exact hL11 h')
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 2#32 := by assumption
     rw [hrdxN] at h'; exact hL2 h'))

set_option maxHeartbeats 20000000 in
/-- `vprobe`, insert, a node without children the walk visits. -/
theorem x15v_leafK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (e d : Nat)
    (hSne : ¬ im.vs.getD (probeAt g.vlg e d) 0#64 >>> 32 = BitVec.ofNat 64 (genOf x.o.m (og.tg.insert w.k (opI x og.o))))
    (hL5 : ¬ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 5#32) (hL4 : ¬ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 4#32) (hL6 : ¬ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 6#32) (hL7 : ¬ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 7#32) (hL8 : ¬ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 8#32) (hL11 : ¬ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 11#32) (hL2 : ¬ BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 2#32) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.vprobe g im og w e d) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨hbase, hh2t, hwk, hweq, he32, hrdx, hrax, -, hr8, hr9, hd, hprev⟩ := hpre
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
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by x15v_omK)]
    exact hvo
  have hV26 : 2 ^ g.vlg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hv26
  have hP : probeAt g.vlg e d < 2 ^ g.vlg := probeAt_lt _ _ _
  have hraxN : s.regs.rax.toBitVec.toNat = probeAt g.vlg e d := by
    rw [hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by x15v_omK)]
  have hrdxN : s.regs.rdx.toBitVec.toNat = e := by
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by x15v_omK)]
  have hdecE : (x.st.decodeE e).isSome := hweq.2 e (List.mem_cons_self ..)
  obtain ⟨v, hv⟩ := dec_view hdecE
  obtain ⟨he3', he6', he8', hei, htag, hfld⟩ := arena_node hok hv
  have he3 : e + 3 ≤ x.img.us.length := he3'
  clear he3' he6' he8'
  have hrdxL : s.regs.rdx.toBitVec.toNat < x.img.us.length := by rw [hrdxN]; lia
  have hE8 : (s.regs.rdx.toBitVec * 8#64).toNat = 8 * e := by
    rw [BitVec.toNat_mul, hrdxN, BitVec.toNat_ofNat]; x15v_omK
  have hgenlt : genOf x.o.m (og.tg.insert w.k (opI x og.o)) < 2 ^ 32 := hvis.gen_lt
  have hgenpos : 1 ≤ genOf x.o.m (og.tg.insert w.k (opI x og.o)) := hvis.gen_pos
  have hvc26 : w.vcnt ≤ 2 ^ 25 :=
    Nat.le_trans hvc (Nat.pow_le_pow_right (by decide) (by x15v_omK))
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
    rw [BitVec.toNat_mul, hraxN, BitVec.toNat_ofNat]; x15v_omK
  have hD8 : (s.regs.rdx.toBitVec * 8#64).toNat / 8 = e := by rw [hE8]; x15v_omK
  have hr9N : s.regs.r9.toBitVec.toNat = genOf x.o.m (og.tg.insert w.k (opI x og.o)) := by
    rw [hr9, BitVec.toNat_ofNat]; x15v_omK
  have hor : s.regs.r9.toBitVec <<< 32 ||| s.regs.rdx.toBitVec =
      vEnc (genOf x.o.m (og.tg.insert w.k (opI x og.o))) e := x15v_or_shiftK hgenlt he32 hr9N hrdxN
  have hvs1 : im.vs.set ((s.regs.rax.toBitVec * 8#64).toNat / 8)
      (s.regs.r9.toBitVec <<< 32 ||| s.regs.rdx.toBitVec) =
      im.vs.set (probeAt g.vlg e d) (vEnc (genOf x.o.m (og.tg.insert w.k (opI x og.o))) e) := by
    rw [hA8, hor]
  have hfw1 : im.fw.set 23 (im.fw.getD 23 0#64 + 1#64) =
      im.fw.set 23 (BitVec.ofNat 64 (w.vcnt + 1)) := by
    rw [e23, x15v_add1K _ (by x15v_omK)]
  have hW8 : (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 8#64 + 8#64
      - s.regs.r15.toBitVec).toNat = 8 * e + 8 := by
    have ee : ∀ (P : BitVec 64),
        s.regs.r15.toBitVec + P + 8#64 - s.regs.r15.toBitVec = P + 8#64 := by
      intro P; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [ee, BitVec.toNat_add, hE8, h8]
    x15v_omK
  have hPart12 : (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 8#64 + 12#64
      - s.regs.r15.toBitVec).toNat = 8 * e + 12 := by
    have ee : ∀ (P : BitVec 64),
        s.regs.r15.toBitVec + P + 12#64 - s.regs.r15.toBitVec = P + 12#64 := by
      intro P; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h8 : (12#64 : BitVec 64).toNat = 12 := rfl
    rw [ee, BitVec.toNat_add, hE8, h8]
    x15v_omK
  have h24x : (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 8#64 + 24#64
      - s.regs.r15.toBitVec).toNat = 8 * e + 24 := by
    have ee : ∀ (P : BitVec 64),
        s.regs.r15.toBitVec + P + 24#64 - s.regs.r15.toBitVec = P + 24#64 := by
      intro P; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h8 : (24#64 : BitVec 64).toNat = 24 := rfl
    rw [ee, BitVec.toNat_add, hE8, h8]
    x15v_omK
  have hj8 : (8 * e + 8) / 8 = e + 1 := by x15v_omK
  have hm8 : (8 * e + 8) % 8 = 0 := by x15v_omK
  have hj12 : (8 * e + 12) / 8 = e + 1 := by x15v_omK
  have hm12 : (8 * e + 12) % 8 = 4 := by x15v_omK
  have hj24 : (8 * e + 24) / 8 = e + 3 := by x15v_omK
  have hm24 : (8 * e + 24) % 8 = 0 := by x15v_omK
  have hr13H : s.regs.r13.toBitVec = (hiOf x).hb +
      BitVec.ofNat 64 (sOff x.o.m g + 4 * (R0Of x g - w.ws.length)) := by
    rw [hr13]
    show (hiOf x).hb + BitVec.ofNat 64 (sOff x.o.m g)
      + BitVec.ofNat 64 (4 * (R0Of x g - w.ws.length)) = _
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hsend : sOff x.o.m g + 4 * R0Of x g ≤ hxOf x := by
    have hg := hgeo.2.2.2
    simp only [sOff, R0Of, r10Of] at hg ⊢
    x15v_omK
  have hS : im.vs.getD (BitVec.toNat (s.regs.rax.toBitVec * 8#64) / 8) 0#64 >>> 32 ≠ s.regs.r9.toBitVec := by
    rw [hA8, hr9]; exact hSne
  have hT5 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 5#32 := by
    rw [hrdxN]; exact hL5
  have hT4 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 4#32 := by
    rw [hrdxN]; exact hL4
  have hT6 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 6#32 := by
    rw [hrdxN]; exact hL6
  have hT7 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 7#32 := by
    rw [hrdxN]; exact hL7
  have hT8 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 8#32 := by
    rw [hrdxN]; exact hL8
  have hT11 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 11#32 := by
    rw [hrdxN]; exact hL11
  have hT2 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 2#32 := by
    rw [hrdxN]; exact hL2
  rw [← hr8] at hVw
  simp only [fr, bodyC, areaC, StoreCells2] at hmem ⊢
  rw [← hr8] at hmem ⊢
  have E0 := fun (_ : Unit) => (⟨⟨hSne, hL5, hL4, hL6, hL7, hL8, hL11, hL2, hx34⟩, ⟨hweq, he32, hrdx, hrax, hr8, hr9,
      hd, hrsp, h14⟩, ⟨h15, hdf, hmc, hm6, hmn, hn28, htop, hgl10, hgl31⟩, ⟨hneed, hv10, hv26, hgsum, hlix, hlts,
      hlos, hlsk, hlcs⟩, ⟨hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf78⟩, ⟨hf6, hf7, hf9, hgi, hkM, hik, htgk,
      h21, h22⟩, ⟨h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hHw⟩, ⟨hvo, hei, htag, hE8, hgenlt, hgenpos, hvc26, hR0,
      hroom0⟩, ⟨e5, e7, e11, e13, e17, e21, e22, e23, hA8⟩, ⟨hD8, hr9N, hor, hvs1, hfw1, hW8, hPart12, h24x, hj8⟩, ⟨hm8,
      hj12, hm12, hj24, hm24, hr13H, hsend⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hSne hL5 hL4 hL6 hL7 hL8 hL11 hL2 hx34 hweq he32 hrdx hrax hr8 hr9 hd hrsp h14 h15 hdf hmc hm6 hmn hn28 htop
    hgl10 hgl31 hneed hv10 hv26 hgsum hlix hlts hlos hlsk hlcs hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hf6 hf7 hf9
    hgi hkM hik htgk h21 h22 h17 hr12 hr13 h23 hvc hrbx hrbp hcs hHw hvo hei htag hE8 hgenlt hgenpos hvc26 hR0 hroom0
    e5 e7 e11 e13 e17 e21 e22 e23 hA8 hD8 hr9N hor hvs1 hfw1 hW8 hPart12 h24x hj8 hm8 hj12 hm12 hj24 hm24 hr13H hsend
  xrun hk
  all_goals obtain ⟨⟨hSne, hL5, hL4, hL6, hL7, hL8, hL11, hL2, hx34⟩, ⟨hweq, he32, hrdx, hrax, hr8, hr9, hd, hrsp,
              h14⟩, ⟨h15, hdf, hmc, hm6, hmn, hn28, htop, hgl10, hgl31⟩, ⟨hneed, hv10, hv26, hgsum, hlix, hlts, hlos,
              hlsk, hlcs⟩, ⟨hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf78⟩, ⟨hf6, hf7, hf9, hgi, hkM, hik, htgk,
              h21, h22⟩, ⟨h17, hr12, hr13, h23, hvc, hrbx, hrbp, hcs, hHw⟩, ⟨hvo, hei, htag, hE8, hgenlt, hgenpos,
              hvc26, hR0, hroom0⟩, ⟨e5, e7, e11, e13, e17, e21, e22, e23, hA8⟩, ⟨hD8, hr9N, hor, hvs1, hfw1, hW8,
              hPart12, h24x, hj8⟩, ⟨hm8, hj12, hm12, hj24, hm24, hr13H, hsend⟩⟩ := E0 ()
  all_goals first | x15v_killLU | skip
  ·
    rename_i _ _ hne hlim _ _ _ t5 t4 t6 t7 t8 t11 t2
    rw [hA8, hr9] at hne
    have hgenne := x15v_hi32_neK hgenlt hne
    obtain ⟨hsf, hvis'⟩ := x15v_insK hvis he32 hprev hgenne
    have hvcnt1 : w.vcnt + 1 ≤ 2 ^ (g.vlg - 1) := by
      have hq := x15v_beq_falseK hlim
      rw [e23, e13, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hq
      have hp2 : (2 : Nat) ^ (g.vlg - 1) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by x15v_omK)
      x15v_omK
    rw [hrdxN] at t5 t4 t6 t7 t8 t11 t2
    have k5 : tagOf (.e v) ≠ 5 := by rw [← htag]; exact x15v_tagNeU _ 5 (by decide) t5
    have k4 : tagOf (.e v) ≠ 4 := by rw [← htag]; exact x15v_tagNeU _ 4 (by decide) t4
    have k6 : tagOf (.e v) ≠ 6 := by rw [← htag]; exact x15v_tagNeU _ 6 (by decide) t6
    have k7 : tagOf (.e v) ≠ 7 := by rw [← htag]; exact x15v_tagNeU _ 7 (by decide) t7
    have k8 : tagOf (.e v) ≠ 8 := by rw [← htag]; exact x15v_tagNeU _ 8 (by decide) t8
    have k11 : tagOf (.e v) ≠ 11 := by rw [← htag]; exact x15v_tagNeU _ 11 (by decide) t11
    have k2 : tagOf (.e v) ≠ 2 := by rw [← htag]; exact x15v_tagNeU _ 2 (by decide) t2
    rw [hvs1, hfw1]
    xcut (.wl g (x15v_wfK im (im.fw.set 23 (BitVec.ofNat 64 (w.vcnt + 1)))
      (im.vs.set (probeAt g.vlg e d) (vEnc (genOf x.o.m (og.tg.insert w.k (opI x og.o))) e))
      im.sk) og { w with seen := w.seen.insert e, ws := w.ws, vcnt := w.vcnt + 1 })
    · refine ⟨⟨hcom, x15v_fixCK hfix (by simp [List.length_set]) ?_, hgeo,
        x15v_lenCK hlen rfl rfl rfl (by simp [List.length_set]) rfl rfl⟩,
        x15v_h2TK hh2t rfl ?_,
        x15v_wk_mkK hwk rfl rfl ?_ hstk
          (by show (im.fw.set 23 _).getD 21 0 = _; rw [x15v_gs1K _ _ (by decide)]; exact h21)
          (by show (im.fw.set 23 _).getD 22 0 = _; rw [x15v_gs1K _ _ (by decide)]; exact h22)
          (by show (im.fw.set 23 _).getD 17 0 = _; rw [x15v_gs1K _ _ (by decide)]; exact h17)
          rfl hr13 hvis' ?_ hvcnt1 rfl rfl,
        x15v_weq_mkK hweq (x15v_wleafK x.st w.seen w.acc _ hsf hv ⟨k4, k5, k6, k7, k8, k11, k2⟩)
          (x15v_weq_headK hweq).2⟩
      · intro j _ _ _ hj23; exact x15v_gs1K _ _ hj23
      · intro j _ _ _ hj23; exact x15v_gs1K _ _ hj23
      · intro j _ _ _ hj23; exact x15v_gs1K _ _ hj23
      · show (im.fw.set 23 _).getD 23 0 = _
        rw [x15v_gs_selfK _ _ (by x15v_omK)]
    · simp only [fr, bodyC, areaC, StoreCells2]
      rw [← hr8]
      xnormt
      xsep hm
    · simp only [dsCur, walkM]
      have hvlt : w.vcnt < 2 ^ g.vlg := by
        have hp2 : (2 : Nat) ^ (g.vlg - 1) < 2 ^ g.vlg := Nat.pow_lt_pow_right (by decide) (by x15v_omK)
        x15v_omK
      x15v_omK

end ConLecheX86.F2.Prove.F10.HoistC16
