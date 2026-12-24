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
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

/-! `r_vprobeK`, the branch class `app` (see HoistRR15v). -/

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

/-- `movl c(%r15,%rdx,4), %eax`: the unit, zero-extended. -/
theorem x15v_ext32UApp (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 20000000 in
/-- `vprobe`, insert, an application (tag 5). -/
theorem x15v_appK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (e d : Nat)
    (hSne : ¬ im.vs.getD (probeAt g.vlg e d) 0#64 >>> 32 = BitVec.ofNat 64 (genOf x.o.m (og.tg.insert w.k (opI x og.o)))) (hT : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 5#32) :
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
  have hTt : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 5#32 := by
    rw [hrdxN]; exact hT
  have hT4 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 4#32 := by
    rw [hTt]; decide
  have hT6 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 6#32 := by
    rw [hTt]; decide
  have hT7 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 7#32 := by
    rw [hTt]; decide
  have hT8 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 8#32 := by
    rw [hTt]; decide
  have hT11 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 11#32 := by
    rw [hTt]; decide
  have hT2 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 2#32 := by
    rw [hTt]; decide
  rw [← hr8] at hVw
  simp only [fr, bodyC, areaC, StoreCells2] at hmem ⊢
  rw [← hr8] at hmem ⊢
  have E0 := fun (_ : Unit) => (⟨⟨hSne, hT, hx34, hweq, he32, hrdx, hrax, hr8, hr9⟩, ⟨hd, hrsp, h14, h15, hdf, hmc,
      hm6, hmn, hn28⟩, ⟨htop, hgl10, hgl31, hneed, hv10, hv26, hgsum, hlix, hlts⟩, ⟨hlos, hlsk, hlcs, hf5, hf10, hf11,
      hf12, hf13, hf14⟩, ⟨hf15, hf16, hf78, hf6, hf7, hf9, hgi, hkM, hik⟩, ⟨htgk, h21, h22, h17, hr12, hr13, h23, hvc,
      hrbx⟩, ⟨hrbp, hcs, hHw, hvo, hei, htag, hgenlt, hgenpos, hvc26⟩, ⟨hR0, hroom0, e5, e7, e11, e13, e17, e21, e22⟩,
      ⟨e23, hA8, hr9N, hor, hvs1, hfw1, hr13H, hsend⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _))
  clear hSne hT hx34 hweq he32 hrdx hrax hr8 hr9 hd hrsp h14 h15 hdf hmc hm6 hmn hn28 htop hgl10 hgl31 hneed hv10 hv26
    hgsum hlix hlts hlos hlsk hlcs hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hf6 hf7 hf9 hgi hkM hik htgk h21 h22
    h17 hr12 hr13 h23 hvc hrbx hrbp hcs hHw hvo hei htag hgenlt hgenpos hvc26 hR0 hroom0 e5 e7 e11 e13 e17 e21 e22 e23
    hA8 hr9N hor hvs1 hfw1 hr13H hsend
  xrun hk
  all_goals obtain ⟨⟨hSne, hT, hx34, hweq, he32, hrdx, hrax, hr8, hr9⟩, ⟨hd, hrsp, h14, h15, hdf, hmc, hm6, hmn,
              hn28⟩, ⟨htop, hgl10, hgl31, hneed, hv10, hv26, hgsum, hlix, hlts⟩, ⟨hlos, hlsk, hlcs, hf5, hf10, hf11,
              hf12, hf13, hf14⟩, ⟨hf15, hf16, hf78, hf6, hf7, hf9, hgi, hkM, hik⟩, ⟨htgk, h21, h22, h17, hr12, hr13,
              h23, hvc, hrbx⟩, ⟨hrbp, hcs, hHw, hvo, hei, htag, hgenlt, hgenpos, hvc26⟩, ⟨hR0, hroom0, e5, e7, e11,
              e13, e17, e21, e22⟩, ⟨e23, hA8, hr9N, hor, hvs1, hfw1, hr13H, hsend⟩⟩ := E0 ()
  all_goals first | x15v_killK | skip
  ·
    rename_i _ _ hne hlim _ _ _ t5 hroom
    rw [hA8, hr9] at hne
    have hgenne := x15v_hi32_neK hgenlt hne
    obtain ⟨hsf, hvis'⟩ := x15v_insK hvis he32 hprev hgenne
    have hvcnt1 : w.vcnt + 1 ≤ 2 ^ (g.vlg - 1) := by
      have hq := x15v_beq_falseK hlim
      rw [e23, e13, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hq
      have hp2 : (2 : Nat) ^ (g.vlg - 1) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by x15v_omK)
      x15v_omK
    rw [hrdxN] at t5
    have k5 : tagOf (.e v) = 5 := by rw [← htag]; exact x15v_tagEUK _ 5 (by decide) t5
    obtain ⟨f, a, rfl⟩ := x15v_v_appK k5
    obtain ⟨hf, ha, hdf', hda'⟩ := dec_app hdecE hv
    obtain ⟨hfa, hfb⟩ : x.img.us.getD (e + 1) 0#32 = BitVec.ofNat 32 f ∧
        x.img.us.getD (e + 2) 0#32 = BitVec.ofNat 32 a := hfld
    have hroom2 : 2 ≤ R0Of x g - (dsCur x og w).length - w.ws.length := by
      have hq := x15v_ult_falseK hroom
      rw [x15v_gsB1K _ _ (show (17 : Nat) ≠ 23 by decide), e17] at hq
      simp only [BitVec.toNat_ofNat] at hq
      x15v_omK
    have ha4 : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat
        = 4 * (R0Of x g - w.ws.length) - 4 := by
      rw [hr13]; exact x15v_toNat4K (aS x g) _ (by x15v_omK) (by x15v_omK)
    have ha8 : (s.regs.r13.toBitVec - 8#64 - aS x g).toNat
        = 4 * (R0Of x g - w.ws.length) - 8 := by
      rw [hr13]; exact x15v_toNat8K (aS x g) _ (by x15v_omK) (by x15v_omK)
    have hw4 : WrOK (s.regs.r13.toBitVec - 4#64) 4 := by
      refine WrOK.within hHw ?_
      rw [hr13H, x15v_toNat4K _ _ (by x15v_omK) (by x15v_omK)]
      x15v_omK
    have hw8 : WrOK (s.regs.r13.toBitVec - 8#64) 4 := by
      refine WrOK.within hHw ?_
      rw [hr13H, x15v_toNat8K _ _ (by x15v_omK) (by x15v_omK)]
      x15v_omK
    obtain ⟨nQ, hnQ⟩ : ∃ n, R0Of x g = w.ws.length + n + 2 := ⟨R0Of x g - w.ws.length - 2, by x15v_omK⟩
    have hq4 : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat = 4 * (nQ + 1) := by rw [ha4]; x15v_omK
    have hq8 : (s.regs.r13.toBitVec - 8#64 - aS x g).toNat = 4 * nQ := by rw [ha8]; x15v_omK
    have hroomQ : (dsCur x og w).length + w.ws.length + 2 ≤ R0Of x g := by x15v_omK
    clear ha4 ha8 hroom2
    xrunH hk
    have hroom2 : 2 ≤ R0Of x g - (dsCur x og w).length - w.ws.length := by x15v_omK
    have ha4 : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat
        = 4 * (R0Of x g - w.ws.length) - 4 := by rw [hq4]; x15v_omK
    have ha8 : (s.regs.r13.toBitVec - 8#64 - aS x g).toNat
        = 4 * (R0Of x g - w.ws.length) - 8 := by rw [hq8]; x15v_omK
    clear hq4 hq8 hroomQ
    rw [hvs1, hfw1]
    have g17 : ∀ A : BitVec 64, (im.fw.set 23 A).getD 17 0#64 = im.fw.getD 17 0#64 :=
      fun A => x15v_gsB1K _ _ (by decide)
    have g22 : ∀ A B : BitVec 64, ((im.fw.set 23 A).set 17 B).getD 22 0#64 = im.fw.getD 22 0#64 :=
      fun A B => by
        rw [x15v_gsBK _ _ (show (17 : Nat) ≠ 22 by decide),
          x15v_gsB1K _ _ (show (22 : Nat) ≠ 23 by decide)]
    have g7 : ∀ A : BitVec 64, (im.fw.set 23 A).getD 7 0#64 = im.fw.getD 7 0#64 :=
      fun A => x15v_gsB1K _ _ (by decide)
    have g5 : ∀ A : BitVec 64, (im.fw.set 23 A).getD 5 0#64 = im.fw.getD 5 0#64 :=
      fun A => x15v_gsB1K _ _ (by decide)
    simp only [g17, g22, g7, g5]
    simp only [hrdxN, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, hfa, hfb,
      x15v_ext32UApp f (by x15v_omK), x15v_ext32UApp a (by x15v_omK),
      x15v_st32K f (by x15v_omK), x15v_st32K a (by x15v_omK), ha4, ha8,
      show 4 * (R0Of x g - w.ws.length) - 4 = 4 * (R0Of x g - w.ws.length - 1) by x15v_omK,
      show 4 * (R0Of x g - w.ws.length) - 8 = 4 * (R0Of x g - w.ws.length - 2) by x15v_omK,
      x15v_div4K]
    rw [e17, e22, x15v_sub2'K _ (by x15v_omK) (by x15v_omK), x15v_add2K _ (by x15v_omK)]
    rw [hr13, x15v_r13s8K (aS x g) _ (by x15v_omK) (by x15v_omK)]
    have hstk2 : StkOK (R0Of x g)
        ((im.sk.set (R0Of x g - w.ws.length - 1) (BitVec.ofNat 32 a)).set
          (R0Of x g - w.ws.length - 2) (BitVec.ofNat 32 f)) (dsCur x og w) (f :: a :: w.ws) := by
      have h1 := stk_pushW hstk (by x15v_omK) (show a < 2 ^ 32 by x15v_omK)
      have h2 := stk_pushW h1 (by simp only [List.length_cons]; try x15v_omK) (show f < 2 ^ 32 by x15v_omK)
      simpa only [List.length_cons,
        show R0Of x g - (w.ws.length + 1) - 1 = R0Of x g - w.ws.length - 2 by x15v_omK] using h2
    xcut (.wl g (x15v_wfK im
      (((im.fw.set 23 (BitVec.ofNat 64 (w.vcnt + 1))).set 17
        (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 2))).set 22
        (BitVec.ofNat 64 (w.ws.length + 2)))
      (im.vs.set (probeAt g.vlg e d) (vEnc (genOf x.o.m (og.tg.insert w.k (opI x og.o))) e))
      ((im.sk.set (R0Of x g - w.ws.length - 1) (BitVec.ofNat 32 a)).set
        (R0Of x g - w.ws.length - 2) (BitVec.ofNat 32 f)))
      og { w with seen := w.seen.insert e, ws := f :: a :: w.ws, vcnt := w.vcnt + 1 })
    · refine ⟨⟨hcom, x15v_fixCK hfix (by simp [List.length_set]) ?_, hgeo,
        x15v_lenCK hlen rfl rfl rfl (by simp [List.length_set]) (by simp [List.length_set]) rfl⟩,
        x15v_h2TK hh2t rfl ?_,
        x15v_wk_mkK hwk rfl rfl ?_ hstk2 ?_ ?_ ?_ rfl ?_ hvis' ?_ hvcnt1 rfl rfl,
        x15v_weq_mkK hweq (x15v_wappK x.st w.seen w.acc _ hsf hv hf ha) ?_⟩
      · intro j hj17 _ hj22 hj23; exact x15v_gs3K _ _ _ _ hj17 hj22 hj23
      · intro j hj17 _ hj22 hj23; exact x15v_gs3K _ _ _ _ hj17 hj22 hj23
      · intro j hj17 _ hj22 hj23; exact x15v_gs3K _ _ _ _ hj17 hj22 hj23
      · show (((im.fw.set 23 _).set 17 _).set 22 _).getD 21 0 = _
        rw [x15v_gsK _ _ (show (22 : Nat) ≠ 21 by decide),
          x15v_gsK _ _ (show (17 : Nat) ≠ 21 by decide),
          x15v_gsK _ _ (show (23 : Nat) ≠ 21 by decide)]
        exact h21
      · have hq : (f :: a :: w.ws).length = w.ws.length + 2 := by
          simp only [List.length_cons]; try x15v_omK
        rw [hq]
        show (((im.fw.set 23 _).set 17 _).set 22 _).getD 22 0 = _
        rw [x15v_gs_selfK _ _ (by simp only [List.length_set]; x15v_omK)]
      · have hq : R0Of x g - (dsCur x og w).length - (f :: a :: w.ws).length
            = R0Of x g - (dsCur x og w).length - w.ws.length - 2 := by
          simp only [List.length_cons]; try x15v_omK
        rw [hq]
        show (((im.fw.set 23 _).set 17 _).set 22 _).getD 17 0 = _
        rw [x15v_gsK _ _ (show (22 : Nat) ≠ 17 by decide),
          x15v_gs_selfK _ _ (by simp only [List.length_set]; x15v_omK)]
      · have hq : R0Of x g - (f :: a :: w.ws).length = R0Of x g - w.ws.length - 2 := by
          simp only [List.length_cons]; try x15v_omK
        rw [hq]
      · show (((im.fw.set 23 _).set 17 _).set 22 _).getD 23 0 = _
        rw [x15v_gsK _ _ (show (22 : Nat) ≠ 23 by decide),
          x15v_gsK _ _ (show (17 : Nat) ≠ 23 by decide),
          x15v_gs_selfK _ _ (by x15v_omK)]
      · intro hh hmem
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact hdf'
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact hda'
        · exact (x15v_weq_headK hweq).2 hh hmem
    · simp only [fr, bodyC, areaC, StoreCells2]
      rw [← hr8]
      xnormt
      xsep hm
    · simp only [dsCur, walkM, List.length_cons]
      have hvlt : w.vcnt < 2 ^ g.vlg := by
        have hp2 : (2 : Nat) ^ (g.vlg - 1) < 2 ^ g.vlg := Nat.pow_lt_pow_right (by decide) (by x15v_omK)
        x15v_omK
      x15v_omK

end ConLecheX86.F2.Prove.F10.HoistC16
