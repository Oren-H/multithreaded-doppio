import ConLecheX86.F2.Prove.F10.HoistKRR15vAC16
import ConLecheX86.F2.Prove.F10.HoistKRR15vUnitC16
import ConLecheX86.F2.Gen.HideBV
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
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

/-! `r_vprobeK`, the branch class `let` (see HoistRR15v). -/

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
/-- `vprobe`, insert, a let (tag 8). -/
theorem x15v_letK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (e d : Nat)
    (hSne : ¬ im.vs.getD (probeAt g.vlg e d) 0#64 >>> 32 = BitVec.ofNat 64 (genOf x.o.m (og.tg.insert w.k (opI x og.o)))) (hT : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD e 0#32)) = 8#32) :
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
  have hkT : tagOf (.e v) = 8 := by rw [← htag]; exact x15v_tagUK _ 8 (by decide) hT
  have he6 : e + 6 ≤ x.img.us.length := he6' (by rw [hkT]; decide)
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
  have hTt : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 8#32 := by
    rw [hrdxN]; exact hT
  have hT5 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 5#32 := by
    rw [hTt]; decide
  have hT4 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 4#32 := by
    rw [hTt]; decide
  have hT6 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 6#32 := by
    rw [hTt]; decide
  have hT7 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) ≠ 7#32 := by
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
      hrbx⟩, ⟨hrbp, hcs, hHw, hvo, hei, htag, hkT, hgenlt, hgenpos⟩, ⟨hvc26, hR0, hroom0, e5, e7, e11, e13, e17, e21⟩,
      ⟨e22, e23, hA8, hr9N, hor, hvs1, hfw1, hr13H, hsend⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      ∧ _))
  clear hSne hT hx34 hweq he32 hrdx hrax hr8 hr9 hd hrsp h14 h15 hdf hmc hm6 hmn hn28 htop hgl10 hgl31 hneed hv10 hv26
    hgsum hlix hlts hlos hlsk hlcs hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hf6 hf7 hf9 hgi hkM hik htgk h21 h22
    h17 hr12 hr13 h23 hvc hrbx hrbp hcs hHw hvo hei htag hkT hgenlt hgenpos hvc26 hR0 hroom0 e5 e7 e11 e13 e17 e21 e22
    e23 hA8 hr9N hor hvs1 hfw1 hr13H hsend
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame
    (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (s.regs.r8.toBitVec ↦₆₄* im.vs) ∗
      (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us))
    (by xent) (fun F0 hF0 => ?_)
  xrun hk
  all_goals subst hF0
  all_goals refine match E0 () with
    | ⟨⟨hSne, hT, hx34, hweq, he32, hrdx, hrax, hr8, hr9⟩, ⟨hd, hrsp, h14, h15, hdf, hmc, hm6, hmn,
              hn28⟩, ⟨htop, hgl10, hgl31, hneed, hv10, hv26, hgsum, hlix, hlts⟩, ⟨hlos, hlsk, hlcs, hf5, hf10, hf11,
              hf12, hf13, hf14⟩, ⟨hf15, hf16, hf78, hf6, hf7, hf9, hgi, hkM, hik⟩, ⟨htgk, h21, h22, h17, hr12, hr13,
              h23, hvc, hrbx⟩, ⟨hrbp, hcs, hHw, hvo, hei, htag, hkT, hgenlt, hgenpos⟩, ⟨hvc26, hR0, hroom0, e5, e7,
              e11, e13, e17, e21⟩, ⟨e22, e23, hA8, hr9N, hor, hvs1, hfw1, hr13H, hsend⟩⟩ => ?_
  all_goals first | x15v_killUK | skip
  ·
    rename_i _ _ hne hlim _ _ _ t5 t4 t6 t7 t8 hroom
    rw [hA8, hr9] at hne
    have hgenne := x15v_hi32_neK hgenlt hne
    obtain ⟨hsf, hvis'⟩ := x15v_insK hvis he32 hprev hgenne
    have hvcnt1 : w.vcnt + 1 ≤ 2 ^ (g.vlg - 1) := by
      have hq := x15v_beq_falseK hlim
      rw [e23, e13, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hq
      have hp2 : (2 : Nat) ^ (g.vlg - 1) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by x15v_omK)
      x15v_omK
    obtain ⟨ty, vv, b, rfl⟩ := x15v_v_letK hkT
    obtain ⟨hlt, hlv, hlb, hdt2, hdv2, hdb2⟩ := dec_let hdecE hv
    have hfld1 : u64At x.img.us (e + 2) = pack ty vv := hfld.1
    have hfld3 : u64At x.img.us (e + 6) = pack b 0 := hfld.2
    have hu2 : x.img.us.getD (e + 2) 0#32 = BitVec.ofNat 32 ty := x15v_uloK hfld1
    have hu3 : x.img.us.getD (e + 2 + 1) 0#32 = BitVec.ofNat 32 vv :=
      x15v_uhiK (show ty < 2 ^ 32 by x15v_omK) hfld1
    have hu3' : x.img.us.getD (e + 3) 0#32 = BitVec.ofNat 32 vv := hu3
    have hu6 : x.img.us.getD (e + 6) 0#32 = BitVec.ofNat 32 b := x15v_uloK hfld3
    have he8 : e + 8 ≤ x.img.us.length := (arena_node hok hv).2.2.1 (Or.inr (Or.inl hkT))
    have hroom3 : 3 ≤ R0Of x g - (dsCur x og w).length - w.ws.length := by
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
    have ha12 : (s.regs.r13.toBitVec - 12#64 - aS x g).toNat
        = 4 * (R0Of x g - w.ws.length) - 12 := by
      rw [hr13]; exact x15v_toNat12K (aS x g) _ (by x15v_omK) (by x15v_omK)
    have hw4 : WrOK (s.regs.r13.toBitVec - 4#64) 4 := by
      refine WrOK.within hHw ?_
      rw [hr13H, x15v_toNat4K _ _ (by x15v_omK) (by x15v_omK)]
      x15v_omK
    have hw8 : WrOK (s.regs.r13.toBitVec - 8#64) 4 := by
      refine WrOK.within hHw ?_
      rw [hr13H, x15v_toNat8K _ _ (by x15v_omK) (by x15v_omK)]
      x15v_omK
    have hw12 : WrOK (s.regs.r13.toBitVec - 12#64) 4 := by
      refine WrOK.within hHw ?_
      rw [hr13H, x15v_toNat12K _ _ (by x15v_omK) (by x15v_omK)]
      x15v_omK
    obtain ⟨n, hn⟩ : ∃ n, n + w.ws.length = R0Of x g := ⟨R0Of x g - w.ws.length, by x15v_omK⟩
    have hq4 : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat + 4 = 4 * n := by x15v_omK
    have hq8 : (s.regs.r13.toBitVec - 8#64 - aS x g).toNat + 8 = 4 * n := by x15v_omK
    have hq12 : (s.regs.r13.toBitVec - 12#64 - aS x g).toNat + 12 = 4 * n := by x15v_omK
    have hroomN : (dsCur x og w).length + w.ws.length + 3 ≤ R0Of x g := by x15v_omK
    clear ha4 ha8 ha12 hroom3
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame
      (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk))
      (by xent) (fun F0 hF0 => ?_)
    xrunH hk
    all_goals subst hF0
    have ha4 : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat = 4 * (R0Of x g - w.ws.length) - 4 := by x15v_omK
    have ha8 : (s.regs.r13.toBitVec - 8#64 - aS x g).toNat = 4 * (R0Of x g - w.ws.length) - 8 := by x15v_omK
    have ha12 : (s.regs.r13.toBitVec - 12#64 - aS x g).toNat = 4 * (R0Of x g - w.ws.length) - 12 := by x15v_omK
    have hroom3 : 3 ≤ R0Of x g - (dsCur x og w).length - w.ws.length := by x15v_omK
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
    simp only [hrdxN, hu2, hu3', hu6,
      x15v_zextK (show ty < 2 ^ 32 by x15v_omK), x15v_zextK (show vv < 2 ^ 32 by x15v_omK),
      x15v_zextK (show b < 2 ^ 32 by x15v_omK),
      x15v_st32K ty (by x15v_omK), x15v_st32K vv (by x15v_omK), x15v_st32K b (by x15v_omK), ha4, ha8, ha12,
      show 4 * (R0Of x g - w.ws.length) - 4 = 4 * (R0Of x g - w.ws.length - 1) by x15v_omK,
      show 4 * (R0Of x g - w.ws.length) - 8 = 4 * (R0Of x g - w.ws.length - 2) by x15v_omK,
      show 4 * (R0Of x g - w.ws.length) - 12 = 4 * (R0Of x g - w.ws.length - 3) by x15v_omK,
      x15v_div4K]
    try simp only [x15v_st32_unitK (show ty < 2 ^ 32 by x15v_omK), x15v_st32_unitK (show vv < 2 ^ 32 by x15v_omK),
      x15v_st32_unitK (show b < 2 ^ 32 by x15v_omK)]
    rw [e17, e22, x15v_sub3'K _ (by x15v_omK) (by x15v_omK), x15v_add3K _ (by x15v_omK)]
    rw [hr13, x15v_r13s12K (aS x g) _ (by x15v_omK) (by x15v_omK)]
    have hstk2 : StkOK (R0Of x g)
        (((im.sk.set (R0Of x g - w.ws.length - 1) (BitVec.ofNat 32 b)).set
          (R0Of x g - w.ws.length - 2) (BitVec.ofNat 32 vv)).set
          (R0Of x g - w.ws.length - 3) (BitVec.ofNat 32 ty))
        (dsCur x og w) (ty :: vv :: b :: w.ws) := by
      have h1 := stk_pushW hstk (by x15v_omK) (show b < 2 ^ 32 by x15v_omK)
      have h2 := stk_pushW h1 (by simp only [List.length_cons]; try x15v_omK) (show vv < 2 ^ 32 by x15v_omK)
      have h3 := stk_pushW h2 (by simp only [List.length_cons]; try x15v_omK) (show ty < 2 ^ 32 by x15v_omK)
      simpa only [List.length_cons,
        show R0Of x g - (w.ws.length + 1) - 1 = R0Of x g - w.ws.length - 2 by x15v_omK,
        show R0Of x g - (w.ws.length + 1 + 1) - 1 = R0Of x g - w.ws.length - 3 by x15v_omK]
        using h3
    xcut (.wl g (x15v_wfK im
      (((im.fw.set 23 (BitVec.ofNat 64 (w.vcnt + 1))).set 17
        (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 3))).set 22
        (BitVec.ofNat 64 (w.ws.length + 3)))
      (im.vs.set (probeAt g.vlg e d) (vEnc (genOf x.o.m (og.tg.insert w.k (opI x og.o))) e))
      (((im.sk.set (R0Of x g - w.ws.length - 1) (BitVec.ofNat 32 b)).set
        (R0Of x g - w.ws.length - 2) (BitVec.ofNat 32 vv)).set
        (R0Of x g - w.ws.length - 3) (BitVec.ofNat 32 ty)))
      og { w with seen := w.seen.insert e, ws := ty :: vv :: b :: w.ws, vcnt := w.vcnt + 1 })
    · refine ⟨⟨hcom, x15v_fixCK hfix (by simp [List.length_set]) ?_, hgeo,
        x15v_lenCK hlen rfl rfl rfl (by simp [List.length_set]) (by simp [List.length_set]) rfl⟩,
        x15v_h2TK hh2t rfl ?_,
        x15v_wk_mkK hwk rfl rfl ?_ hstk2 ?_ ?_ ?_ rfl ?_ hvis' ?_ hvcnt1 rfl rfl,
        x15v_weq_mkK hweq (x15v_wletK x.st w.seen w.acc _ hsf hv hlt hlv hlb) ?_⟩
      · intro j hj17 _ hj22 hj23; exact x15v_gs3K _ _ _ _ hj17 hj22 hj23
      · intro j hj17 _ hj22 hj23; exact x15v_gs3K _ _ _ _ hj17 hj22 hj23
      · intro j hj17 _ hj22 hj23; exact x15v_gs3K _ _ _ _ hj17 hj22 hj23
      · show (((im.fw.set 23 _).set 17 _).set 22 _).getD 21 0 = _
        rw [x15v_gsK _ _ (show (22 : Nat) ≠ 21 by decide),
          x15v_gsK _ _ (show (17 : Nat) ≠ 21 by decide),
          x15v_gsK _ _ (show (23 : Nat) ≠ 21 by decide)]
        exact h21
      · have hq : (ty :: vv :: b :: w.ws).length = w.ws.length + 3 := by
          simp only [List.length_cons]; try x15v_omK
        rw [hq]
        show (((im.fw.set 23 _).set 17 _).set 22 _).getD 22 0 = _
        rw [x15v_gs_selfK _ _ (by simp only [List.length_set]; x15v_omK)]
      · have hq : R0Of x g - (dsCur x og w).length - (ty :: vv :: b :: w.ws).length
            = R0Of x g - (dsCur x og w).length - w.ws.length - 3 := by
          simp only [List.length_cons]; try x15v_omK
        rw [hq]
        show (((im.fw.set 23 _).set 17 _).set 22 _).getD 17 0 = _
        rw [x15v_gsK _ _ (show (22 : Nat) ≠ 17 by decide),
          x15v_gs_selfK _ _ (by simp only [List.length_set]; x15v_omK)]
      · have hq : R0Of x g - (ty :: vv :: b :: w.ws).length
            = R0Of x g - w.ws.length - 3 := by
          simp only [List.length_cons]; try x15v_omK
        rw [hq]
      · show (((im.fw.set 23 _).set 17 _).set 22 _).getD 23 0 = _
        rw [x15v_gsK _ _ (show (22 : Nat) ≠ 23 by decide),
          x15v_gsK _ _ (show (17 : Nat) ≠ 23 by decide),
          x15v_gs_selfK _ _ (by x15v_omK)]
      · intro hh hmem
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact hdt2
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact hdv2
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact hdb2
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
