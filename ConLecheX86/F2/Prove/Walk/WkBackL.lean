import ConLecheX86.F2.Prove.Walk.WkBack
import ConLecheX86.F2.Prove.Walk.WkBackLC
import ConLecheX86.F2.Prove.Walk.WkWalkLr
import ConLecheX86.F2.Prove.Walk.LrBase
import ConLecheX86.F2.Prove.Walk.InstRevStable
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c.ILPTop (wpS_open1 wpS_pure1)
open ConLecheX86.Hand.Kept.WkTab (DoorW doorWords doorCellsE door_in door_acc WkAcc)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.WkBackCode
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells numW numW_toNat keyN Backed BackEnd doorAt clearC oWn wnWords OldOK nextNum NumRose)

def LrArgs.again {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (c : LSt V Λ) (n : NumSt) : LrArgs V Λ :=
  { x with st := c.st, img := c.img, vi := c.vi, ws := { c.ws with nst := n }, gen := BitVec.ofNat 32 n.num, li := c.li }

def keepL {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (B S : BitVec 64) (c : LSt V Λ) : SepProp :=
  StoreCells2 B S c.img ∗ V.cells S c.vi ∗ GoN.StateCells S x.lim x.top x.k ∗
    (((S + 532#64) ↦₃₂ c.ws.gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* c.ws.ws) ∗ ((S + 3840#64) ↦₆₄ c.ws.c48)) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs

theorem lrCellsW_split {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (B S : BitVec 64) (c : LSt V Λ) :
    lrCellsW x B S c = NumCells S c.ws.nst ∗ (Λ.cells B S c.li ∗ keepL x B S c) := by
  unfold lrCellsW keepL GoN.OldPart
  generalize GoN.StateCells S x.lim x.top x.k = A
  generalize NumCells S c.ws.nst = N
  ac_rfl

theorem again_split {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (B S : BitVec 64) (c : LSt V Λ) (n : NumSt) :
    lrCellsW (x.again c n) B S (LSt.init (x.again c n)) = NumCells S n ∗ (Λ.cells B S c.li ∗ keepL x B S c) :=
  lrCellsW_split (x.again c n) B S (LSt.init (x.again c n))

theorem key_num {N : Nat} (h : N < 2 ^ 16) : BitVec.setWidth 64 (numW N) <<< 32 = keyN 0 0 N := by
  apply BitVec.eq_of_toNat_eq
  unfold Wn.keyN Wn.keyD
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, numW_toNat h, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  lia

theorem gen_num {n : NumSt} (h : NumOK n) : (BitVec.ofNat 32 n.num).toNat = n.num := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans h.num (by decide))

section
variable [XHost] {V : Tables2} {Λ : LvSide}

omit [XHost] in
theorem LPre.again {x : LrArgs V Λ} {t t' : MachineData} (h : LPre x t) {B S : BitVec 64} {c : LSt V Λ} (hc : LOK x B S c) {n : NumSt} (hn : Backed c.ws.nst n)
    (h12 : t'.regs.r12.toBitVec = t.regs.r12.toBitVec) (hbp : t'.regs.rbp.toBitVec = t.regs.rbp.toBitVec) : LPre (x.again c n) t' where
  ok := hc.ok
  vok := hc.vok
  args := hc.args
  closed j w hj := closed_later h hc.ext j w hj
  kn := h.kn
  kok := h.kok
  top := h.top
  wlen := hc.wlen
  wbase := h.wbase
  memo := by
    have e : (x.again c n).gen.toNat = n.num := gen_num hn.ok
    refine ⟨hn.ok, e.symm, by rw [e]; exact hn.one, by rw [e]; exact hn.inv _ _ _ _ _, fun ho => absurd ho (Nat.ne_of_lt hn.old), by rw [e]; exact hn.wk _ _ _ _ _⟩
  stamps := hc.stamps
  lok := hc.lok
  r12 := h12.trans h.r12
  q := h.q
  fits := by rw [hbp]; exact h.fits

omit [XHost] in
theorem LOK.of_again {x : LrArgs V Λ} {B S : BitVec 64} {c c' : LSt V Λ} {n : NumSt} (hc : LOK x B S c) (h : LOK (x.again c n) B S c') : LOK (x.at c'.ws.nst.num) B S c' :=
  have h' := h.at_num
  ⟨h'.ok, h'.vok, h'.vacc, ConLecheX86.F2.Prove.Walk.GoM.grow_trans hc.grow h'.grow, h'.wlen, h'.memo, h'.stamps, Ext.trans hc.ext h'.ext, h'.args, h'.lok, h'.lacc⟩

theorem LAcc.again {x : LrArgs V Λ} {t t' : MachineData} (h : LAcc x t) {c : LSt V Λ} (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) {n : NumSt}
    (h14 : t'.regs.r14.toBitVec = t.regs.r14.toBitVec) (h15 : t'.regs.r15.toBitVec = t.regs.r15.toBitVec) : LAcc (x.again c n) t' := by
  unfold LAcc
  rw [h14, h15]
  exact ⟨h.1.of_grow hc.grow, hc.vacc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hc.lacc⟩

def lcuts (S B : BitVec 64) (dd : Nat) (c : NumSt) (n : NumSt) (d : DoorW) (e : BitVec 32) (F : SepProp) : Cuts Unit where
  lab _ := "wk_back__num"
  pre _ s := s.regs.rsp.toBitVec = d.sp ∧ s.regs.r13.toBitVec = BitVec.setWidth 64 (numW c.num) ∧ s.regs.r14.toBitVec = S ∧ s.regs.r15.toBitVec = B ∧ s.df = false
  mem _ _ := Satisfies (memRegion (d.sp - BitVec.ofNat 64 dd) dd ∗ (NumCells S n ∗ (doorAt S d e ∗ F)))
  meas _ _ := 0

def beside (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) (c : LSt V Λ) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec c.li ∗ keepL x t.regs.r15.toBitVec t.regs.r14.toBitVec c) ∗ R

omit [XHost] in
theorem below16 (r : BitVec 64) {dd : Nat} (h : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  have h1 := memRegion_split_top (d := dd) (n := 8) (r := r) (by lia) hd
  have h2 := memRegion_split_top (d := dd - 8) (n := 8) (r := r - 8#64) (by lia) (by lia)
  have e1 : r - BitVec.ofNat 64 dd = r - 8#64 - BitVec.ofNat 64 (dd - 8) := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : r - 8#64 - BitVec.ofNat 64 (dd - 8) = r - 16#64 - BitVec.ofNat 64 (dd - 16) := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1] at h1 ⊢; rw [e2] at h1 h2; rw [e2]
  rw [h1, h2, show r - 8#64 - 8#64 = r - 16#64 by rw [BitVec.sub_sub]; rfl, show dd - 8 - 8 = dd - 16 by lia]

def numTail (S : BitVec 64) (n : NumSt) : SepProp :=
  ((S + 3644#64) ↦₃₂ numW n.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* n.wn) ∗ ConLecheX86.Hand.Kept.WkTab.WkCells S n.wk

def doorTail (S : BitVec 64) (d : DoorW) (e : BitVec 32) : SepProp :=
  (((S + 3920#64) ↦₆₄ d.sp) ∗ ((S + 3992#64) ↦₆₄ d.bx) ∗ ((S + 4008#64) ↦₆₄ d.c12) ∗ ((S + 4016#64) ↦₃₂ d.nd) ∗ ((S + 4024#64) ↦₆₄ d.bp)) ∗ ((S + 4020#64) ↦₃₂ e)

omit [XHost] in
theorem doorAt_split (S : BitVec 64) (d : DoorW) (e : BitVec 32) : doorAt S d e = ((S + 3928#64) ↦₃₂ d.d) ∗ doorTail S d e := by
  unfold doorAt doorWords doorTail
  ac_rfl

omit [XHost] in
theorem door_give (S : BitVec 64) (d : DoorW) (e : BitVec 32) : ((S + 3928#64) ↦₃₂ d.d) ∗ doorTail S d e ⊢ doorCellsE S e := by
  rw [← doorAt_split]
  exact sepConj_mono_left (door_in S d)

omit [XHost] in
theorem post_again {x : LrArgs V Λ} {t s : MachineData} {en : BitVec 32} {c c' : LSt V Λ} {n : NumSt} {f : Store → Option (Handle × Store)} (hx : x.gen.toNat = x.ws.nst.num) (he : en.toNat ≤ 1)
    (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c) (hn : Backed c.ws.nst n) (hgo : f c.st = f x.st)
    (h : (f c.st = some (s.regs.rax.toBitVec.toNat, c'.st) ∧ Fix f c'.st s.regs.rax.toBitVec.toNat ∧ (c'.st.decodeE s.regs.rax.toBitVec.toNat).isSome ∧ LOK (x.again c n) t.regs.r15.toBitVec t.regs.r14.toBitVec c')) :
    lrCellsW (x.again c n) t.regs.r15.toBitVec t.regs.r14.toBitVec c' ⊢ LPostD en x f t s := by
  refine Entails.sepExists_right c' (pure_intro ⟨⟨hgo.symm.trans h.1, h.2.1, h.2.2.1, hc.of_again h.2.2.2⟩, Or.inr ⟨fun e => ?_, ?_⟩⟩)
  · rw [e] at he; exact absurd he (by decide)
  · have h1 : c'.ws.nst.num = (BitVec.ofNat 32 n.num).toNat := h.2.2.2.memo.2.1
    have h2 : c.ws.nst.num = x.gen.toNat := hc.memo.2.1
    rw [h1, gen_num hn.ok, hn.num, h2, hx]

set_option maxHeartbeats 4000000 in
theorem r_again {k : Nat} (hk : XInfixAt code_wk_back k) {en : BitVec 32} {dm dd : Nat} (hold : (lrWC V Λ dm (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_lr_was"))
    (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) (w : DoorW) (hargs : (lrDC V Λ en dm dd).args x t.noMem) (hacc : (lrDC V Λ en dm dd).acc x t.noMem) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : LSt V Λ) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c)
    (hgo : go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat c.st = go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat x.st)
    (n : NumSt) (hn : Backed c.ws.nst n) (he : en.toNat ≤ 1) (i : Unit) :
    (lcuts t.regs.r14.toBitVec t.regs.r15.toBitVec dd c.ws.nst n (doorAtL t w) en (beside x R ra t c)).Region ((lrDC V Λ en dm dd).Outcome dd x (doorCellsE t.regs.r14.toBitVec en ∗ R) ra t) i := by
  xenter hk
  obtain ⟨hsp, h13, h14, h15, hdfs⟩ := hpre
  obtain ⟨⟨hP, hdi, hdE, hlp, hbl, hcut, hr13, hlim, hlrsp, hroom⟩, hl32, hdm, hdmr, hbp0, h12, hpin, hng⟩ := id hargs
  obtain ⟨haccW, hrd8, hrd40⟩ := id hacc
  obtain ⟨G, hG⟩ := hpin c.li
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact haccW.1.1
  obtain ⟨w1, w2, w3, w4, w5, -, -⟩ := door_acc hwS
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := hsp.symm
  have hG' : Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec c.li = ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ G := by
    rw [← hsp', ← show t.regs.r12.toBitVec = t.regs.rsp.toBitVec + 8#64 from h12]; exact hG
  obtain ⟨KP, hKP⟩ : ∃ K, K = keepL x t.regs.r15.toBitVec t.regs.r14.toBitVec c := ⟨_, rfl⟩
  obtain ⟨DT, hDT⟩ : ∃ K, K = doorTail s.regs.r14.toBitVec (doorAtL t w) en := ⟨_, rfl⟩
  obtain ⟨NT, hNT⟩ : ∃ K, K = numTail s.regs.r14.toBitVec n := ⟨_, rfl⟩
  obtain ⟨RM, hRM⟩ : ∃ K, K = memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) := ⟨_, rfl⟩
  rw [h14] at hDT hNT
  refine wpS_conseq (M' := Satisfies ((memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8) ∗ (((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n.num) ∗
    ((s.regs.r14.toBitVec + 3928#64) ↦₃₂ 4294967295#32) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbx.toBitVec)) ∗
    (RM ∗ NT ∗ DT ∗ G ∗ KP ∗ R))) (fun m hm => Satisfies.mono (Entails.of_eq ?_) hm) ?_
  · show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ _ = _
    rw [below16 _ (by lia) hdd, doorAt_split, ← hDT, h14, hRM, ← hsp']
    unfold beside
    rw [hG', ← hKP, ← hsp', show NumCells t.regs.r14.toBitVec n = ((t.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n.num) ∗ NT by rw [hNT]; rfl]
    show _ ∗ (_ ∗ ((_ ↦₃₂ 4294967295#32) ∗ DT) ∗ _) = _
    ac_rfl
  have k1 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [← hsp']; exact StackOK.wr hstk hdd (j := 8) (n := 8) (by lia) (by lia)
  have k2 : RdOK s.regs.rsp.toBitVec 8 := by rw [← hsp']; exact StackOK.ret hstk hdd
  have k3 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← hsp']; exact hrd8
  have k4 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := by rw [← hsp']; exact hrd40
  xrun hk
  have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by rw [BitVec.sub_sub]; rfl
  xcallHe hold with (x.again c n) (frame := Fw)
  case Fw =>
    exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec <<< 32) ∗ ((s.regs.r14.toBitVec + 3928#64) ↦₃₂ 4294967295#32) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ DT ∗ R
  case hd => lia
  case hmem =>
    rw [show ∀ u : MachineData, (lrWC V Λ dm (dd - 16)).pre (x.again c n) u = lrCellsW (x.again c n) u.regs.r15.toBitVec u.regs.r14.toBitVec (LSt.init (x.again c n)) from fun _ => rfl]
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [again_split, h14, h15, hG', ← hKP, show NumCells t.regs.r14.toBitVec n = ((t.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n.num) ∗ NT by rw [hNT]; rfl, e16, ← hRM]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    rw [← hsp', BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
  case hdf => exact hdfs
  case hargs =>
    have hrs : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by
      rw [e16, ← hsp', BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; have : dm + 16 ≤ t.regs.rsp.toBitVec.toNat := hdmr; lia
    have hsm : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome = true := by rw [show x.st.decodeE t.regs.rdi.toBitVec.toNat = _ from hdE]; rfl
    have hl32' : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 32 := hl32
    have hdmr' : dm + 16 ≤ t.regs.rsp.toBitVec.toNat := hdmr
    have hroom' : t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat := hroom
    refine ⟨hP.again hc hn ?_ hbp0.symm, hdi, decodeE_ext hc.ext hdE, (ConLecheX86.Hand.Lx.hasLP_ext_dec hc.ext hsm).trans hlp, show 0 < satLbr by decide, ?_, ?_, hlim, ?_, ?_⟩
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.r12.toBitVec
      rw [← hsp']; exact h12.symm
    · show lbrCut c.st t.regs.rdi.toBitVec.toNat (0#64).toNat = false
      rw [← hbp0]; exact (lbrCut_ext hc.ext hdE _).trans hcut
    · show BitVec.setWidth 64 (numW n.num) <<< 32 = keyN 0 0 (BitVec.ofNat 32 n.num).toNat
      rw [gen_num hn.ok]; exact key_num hn.ok.num
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat + 48
      rw [hrs]; lia
    · show (s.regs.rsp.toBitVec - 8#64 - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
      rw [hrs]; lia
  case hacc => exact LAcc.again (t := t.noMem) haccW hc h14 h15
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
    have g1 := hstk.1.sub 0 (dd - 16 + 8) (by lia)
    have g2 := hstk.2.sub 0 (dd - 16 + 8) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 dd + BitVec.ofNat 64 0 = t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (dd - 16) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at g1 g2
    rw [e16, ← hsp']
    exact ⟨g1, g2⟩
  case hret =>
    intro s' _
    rw [show ∀ u v : MachineData, (lrWC V Λ dm (dd - 16)).post (x.again c n) u v = LPostW (x.again c n) (go Λ.ks Λ.us x.args x.vs.length x.k u.regs.rdi.toBitVec.toNat u.regs.rbp.toBitVec.toNat) u v from fun _ _ => rfl]
    simp only [LPostW]
    rw [← sepConj_assoc]
    refine wpS_open1 fun c' => wpS_pure1 fun hφ => ?_
    obtain ⟨hφ, -⟩ := hφ
    rw [sepConj_assoc]
    show wpS _ _ _ _ (Satisfies (_ ∗ _ ∗ (lrCellsW (x.again c n) s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ _)))
    obtain ⟨CW, hCW⟩ : ∃ K, K = lrCellsW (x.again c n) s.regs.r15.toBitVec s.regs.r14.toBitVec c' := ⟨_, rfl⟩
    rw [← hCW]
    simp only [Reg64s.get64]
    rw [e16, ← hRM]
    xrun hk
    xend
    have hpost : ∀ u : MachineData, u.regs.rax = s'.regs.rax → CW ⊢ LPostD en x (go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat) t u := fun u hu => by
      rw [hCW, h14, h15]
      refine post_again hP.memo.2.1.symm he hc hn hgo ?_
      rw [hu, show t.regs.rbp.toBitVec = 0#64 from hbp0, ← h14, ← h15]
      exact hφ
    have hdoor : ((s.regs.r14.toBitVec + 3928#64) ↦₃₂ 4294967295#32) ∗ DT ⊢ doorCellsE t.regs.r14.toBitVec en := by
      rw [hDT, h14]; exact door_give t.regs.r14.toBitVec (doorAtL t w) en
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, UInt64.toBitVec_inj.mp hbp0.symm, UInt64.toBitVec_inj.mp ?_, UInt64.toBitVec_inj.mp ?_, UInt64.toBitVec_inj.mp h14, UInt64.toBitVec_inj.mp h15⟩, ?_⟩, Kept.intro, trivial⟩
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp']
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.r12.toBitVec
      rw [← hsp']; exact h12.symm
    · show s.regs.r13.toBitVec <<< 32 = t.regs.r13.toBitVec
      rw [h13, key_num hc.memo.1.num, show c.ws.nst.num = x.gen.toNat from hc.memo.2.1, show t.regs.r13.toBitVec = _ from hr13, show t.noMem.regs.rbp.toBitVec = 0#64 from hbp0]
      rfl
    · apply sysv_ret_mem (Nat.le_of_lt hdd)
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      show _ ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((LPostD en x _ t _ ∗ ((t.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec)) ∗ (doorCellsE t.regs.r14.toBitVec en ∗ R)))
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono (sepConj_mono_left (hpost _ rfl)) (sepConj_mono_left hdoor)))) ?_
      rw [below16 _ (by lia) hdd, hsp', ← hRM]
      xsep hm
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, h14', h15', hdf', -⟩ := hends
    refine Runs.done (Or.inl (Or.inr ⟨⟨hg, h14'.trans (UInt64.toBitVec_inj.mp h14), h15'.trans (UInt64.toBitVec_inj.mp h15), hdf', Kept.intro⟩, Satisfies.mono ?_ hm'⟩))
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono (entails_anyHeap (anyHeap ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec <<< 32) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec)))
      (sepConj_mono_left (door_give t.regs.r14.toBitVec (doorAtL t w) en)))
    rw [← hDT, ← h14]
    show _ = _ ∗ (((s.regs.r14.toBitVec + 3928#64) ↦₃₂ 4294967295#32) ∗ DT) ∗ R
    ac_rfl

theorem wkBackL_meets {k : Nat} (hk : XInfixAt code_wk_back k) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) {dm : Nat} (h16 : 16 ≤ dm)
    (hold : ∀ dd, (lrWC V Λ dm dd).Meets dd (Kraken.Labels.label! "inst_lr_was")) (en : BitVec 32) (dd : Nat) : WkBackL V Λ en dm dd := by
  intro x R ra t w s hargs hacc hstk hdd hal hb
  obtain ⟨hpc, h14, h15, hdf, c, hc, hgo, hm⟩ := hb
  have hdm : dm + 16 ≤ dd := hargs.2.2.1
  have hc' : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c := hc.of_marked
  have haccW : LAcc x t.noMem := hacc.1
  have h14' : s.data.regs.r14.toBitVec = t.regs.r14.toBitVec := congrArg UInt64.toBitVec h14
  have h15' : s.data.regs.r15.toBitVec = t.regs.r15.toBitVec := congrArg UInt64.toBitVec h15
  have hrun := Wn.back_runs (S := t.regs.r14.toBitVec) (B := t.regs.r15.toBitVec) (dd := dd) (c := c.ws.nst) (d := doorAtL t w) (e := en) (F := beside x R ra t c) hk hcl haccW.1.1 haccW.2.2.2.2.1.2 haccW.2.2.2.2.1.1
    hargs.2.2.2.2.2.2.2 hc'.memo.1 (by lia) hdd hal hstk h14' h15' hdf (by
      refine Satisfies.mono ?_ hm
      rw [show lrCells (x.marked x.ws.nst.wk.mark) t.regs.r15.toBitVec t.regs.r14.toBitVec c = _ from lrCells_law x _ _ _ c]
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pure_elim fun _ => Entails.refl _)))) ?_
      rw [lrCellsW_split]
      refine Entails.of_eq ?_
      unfold beside doorAt
      ac_rfl)
  refine eventually_trans _ _ _ _ hrun fun st h => ?_
  rcases h with ⟨hp, k14, k15, kdf, km⟩ | ⟨n, hn, he, hp, ksp, k13, k14, k15, kdf, km⟩
  · refine Runs.done (pc := st.pc) (s := st.data) (Or.inr ⟨⟨hp ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted, UInt64.toBitVec_inj.mp k14, UInt64.toBitVec_inj.mp k15, kdf, Kept.intro⟩, Satisfies.mono ?_ km⟩)
    unfold beside
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono (entails_anyHeap (anyHeap ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
      (Λ.cells t.regs.r15.toBitVec t.regs.r14.toBitVec c.li ∗ keepL x t.regs.r15.toBitVec t.regs.r14.toBitVec c))) (sepConj_mono_left (sepConj_mono_left (door_in t.regs.r14.toBitVec (doorAtL t w)))))
    unfold doorAt
    ac_rfl
  · have hr : Runs (Kraken.Labels.label! "wk_back__num") st.data ((lrDC V Λ en dm dd).Outcome dd x (doorCellsE t.regs.r14.toBitVec en ∗ R) ra t) := (lcuts t.regs.r14.toBitVec t.regs.r15.toBitVec dd c.ws.nst n (doorAtL t w) en (beside x R ra t c)).runs_label
      (fun i => r_again hk (hold (dd - 16)) x R ra t w hargs hacc hstk hdd hal c hc' hgo n hn he i) () rfl (s := st.data) ⟨ksp, k13, k14, k15, kdf⟩ km
    rw [← hp] at hr
    exact hr

end

end ConLecheX86.F2.Prove.Walk.Lr
