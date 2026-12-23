import ConLecheX86.F2.Prove.Walk.LiftGoStep
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.Prove.Walk.LiftGoREntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LiftCode

/-- The tag byte of a viewed node's header is its tag. -/
theorem entry_hdr_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : fld (hdrAt img.us h) 0 8 = tagOf (.e v) := by
  obtain ⟨⟨res, hh⟩, -⟩ := node_words hok hv
  exact hh.tag

theorem tag_byte2 (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = fld (hdrAt us j) 0 8 := by
  rw [fld_hdrAt_tag]; simp [BitVec.toNat_setWidth]

theorem entry_tag1 (v : NodeE) : tagOf (.e v) = 1 ↔ ∃ i, v = .bvar i := by
  cases v <;> simp [tagOf]

/-- Every remainder of the memory gives way to `anyHeap ∗ R`. -/
macro "xaf2" : tactic => `(tactic| ((repeat refine af_cons ?_); exact af_base _))

/-- The slot address of the text without the kind's offset (`((key * HC) >> 44) & -16` plus the area's address):
with kind 3's offset it is the area's byte `16 j`, `j = kslot 3 (slotOf key)`, with no wrap. -/
theorem slot_addr0 (wbase key : BitVec 64) (hw : wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    (wbase + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64)).toNat + 3145728 =
      wbase.toNat + 16 * kslot liftKind (slotOf key) := by
  have hs := slotOf_lt key
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold slotOf WHC
    rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]
  have hw' := wbase.isLt
  unfold kslot liftKind at *
  simp only [kSlots, aWords, kWords] at *
  rw [BitVec.toNat_add, e1]
  omega

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (x : LiftArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region ((liftGoC V mk dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk⟩ := hpre
  obtain ⟨hok, hvok, h13, ham, hh32, hhd, hc, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  rw [liftGoC_pre]
  simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hc32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [satLbr] at hc; omega
  have hkey : (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) = keyOf t := by
    rw [key_or hh32 hc32, keyOf, hdi, hsi]
  have hrcx : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
      18446744073709551600#64)).toNat + 3145728 = x.wbase.toNat + 16 * slotIx t := by
    rw [slot_addr0 _ _ hnw, hkey]; rfl
  have hslot : 2 * slotIx t + 1 < x.ws.length := by
    have := slotOf_lt (keyOf t)
    rw [hlen]; unfold slotIx kslot liftKind; simp only [kSlots, aWords, kWords] at *; omega
  have hwA2 : WrOK x.wbase 16777216 := hwA
  have hlen2 : x.ws.length = 2097152 := hlen
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  obtain ⟨v, hv⟩ := view_of_isSome hhd
  have hhl : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    obtain ⟨-, -, hu, -⟩ := LiftGo.node_words hok hv
    have := Node.units_pos (.e v); simp only [Handle] at hu; omega
  have htag : fld (hdrAt x.img.us s.regs.rdi.toBitVec.toNat) 0 8 = tagOf (.e v) := entry_hdr_tag hok hv
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf2)
    ·
      have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
        have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
        rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; omega
      have h1 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 1#8 := by assumption
      have hb : ∃ i, x.st.viewE? (hOf t) = some (.bvar i) := by
        have e := congrArg BitVec.toNat h1
        rw [tag_byte2, htag] at e
        obtain ⟨i, rfl⟩ := (entry_tag1 v).mp e
        exact ⟨i, by rw [← hrdi]; exact hv⟩
      xcut .bvar
      · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hge, hb⟩
      · rw [liftGoC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; exact hm
    ·
      have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
        have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
        rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; omega
      have hnb : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 1#8) = false →
          ∀ i, x.st.viewE? (hOf t) ≠ some (.bvar i) := by
        intro h1 i hi
        rw [← hrdi, hv] at hi
        cases hi
        have e : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).toNat = 1 := by
          rw [tag_byte2, htag]; rfl
        have e' : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 1#8 := BitVec.eq_of_toNat_eq e
        rw [e'] at h1; exact absurd h1 (by decide)
      have hnb' := hnb (by assumption)
      have hrcS : (slotAddr x t).toNat + 3145728 = x.wbase.toNat + 16 * slotIx t := by
        have := slotOf_lt (keyOf t)
        unfold slotAddr slotIx kslot liftKind at *
        simp only [kSlots, aWords, kWords] at *
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hrcA : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
          18446744073709551600#64)) = slotAddr x t := BitVec.eq_of_toNat_eq (Nat.add_right_cancel (hrcx.trans hrcS.symm))
      clear hrcS
      obtain ⟨A0, hA0e⟩ : ∃ A0, (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
          18446744073709551600#64)) + 3145728#64 = A0 := ⟨_, rfl⟩
      have hX : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
          18446744073709551600#64)) = A0 - 3145728#64 := by rw [← hA0e, BitVec.add_sub_cancel]
      have hA0c : A0 - 3145728#64 = slotAddr x t := by rw [← hX]; exact hrcA
      have hb : x.wbase.toNat + 16 * slotIx t < 2 ^ 64 := by
        have h2 := hslot
        have h3 := hnw
        rw [hlen] at h2
        simp only [ConLecheX86.Prove.Walk.aWords, ConLecheX86.Prove.Walk.kWords] at h2 h3
        omega
      have hrA0 : A0.toNat = x.wbase.toNat + 16 * slotIx t := by
        rw [← hA0e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 3145728 < 2 ^ 64), hrcx,
          Nat.mod_eq_of_lt hb]
      obtain ⟨ho0, ho8, ho12⟩ := slot_offs hrA0 hnw (by rw [← hlen]; exact hslot)
      rw [hX]
      clear hX hA0e hrcA hrcx hb
      generalize (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) = ky at hkey ⊢
      generalize hj : slotIx t = j at hrA0 ho0 ho8 ho12 hslot
      clear hrA0
      have hrcB : True ∧ A0 - 3145728#64 = slotAddr x t := ⟨trivial, hA0c⟩
      clear hA0c
      have hrd16 : RdOK A0 16 := RdOK.within_wr hwA2 (by omega)
      have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
        have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
        exact this
      xnormt
      xstep
      ·
        xcut .miss
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hge, hkey, hrcB.2,
            by show (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 = _; rw [hrdi], hnb'⟩
        · rw [liftGoC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      ·
        xcut .miss
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hge, hkey, hrcB.2,
            by show (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 = _; rw [hrdi], hnb'⟩
        · rw [liftGoC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; xsep hm
      ·
        xend
        have hkw : x.ws.getD ((A0 - x.wbase).toNat / 8) 0#64 = ky := by assumption
        have hgw : BitVec.setWidth 32 (x.ws.getD ((A0 + 8#64 - x.wbase).toNat / 8) 0#64) = x.gen := by assumption
        rw [ho0, hkey] at hkw
        rw [ho8] at hgw
        have i0 : 16 * j / 8 = 2 * j := by omega
        have i8 : (16 * j + 8) / 8 = 2 * j + 1 := by omega
        rw [i0] at hkw
        rw [i8] at hgw
        have hlive := memo_hit hmemo (slotOf_lt (keyOf t)) (key := keyOf t)
          (by show x.ws.getD (2 * slotIx t) 0#64 = keyOf t; rw [hj]; exact hkw)
          (by show (x.ws.getD (2 * slotIx t + 1) 0#64).setWidth 32 = x.gen; rw [hj]; exact hgw)
        have hh32t : hOf t < 2 ^ 32 := by rw [← hrdi]; exact hh32
        have hc16 : cOf t < 2 ^ 16 := by
          have h := hc; simp only [satLbr] at h; rw [hsi] at h; unfold cOf; omega
        have hrun := hlive (hOf t) (cOf t) hh32t hc16 rfl
        unfold Stable at hrun
        have hres : (BitVec.setWidth 64 (BitVec.setWidth 32
            (x.ws.getD ((A0 + 12#64 - x.wbase).toNat / 8) 0#64 >>> (8 * ((A0 + 12#64 - x.wbase).toNat % 8))))).toNat =
            (wRes x.ws (kslot liftKind (slotOf (keyOf t)))).toNat := by
          rw [ho12, show (16 * j + 12) / 8 = 2 * j + 1 by omega, show (16 * j + 12) % 8 = 4 by omega]
          unfold wRes; rw [← hj]; rfl
        refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by omega) ?_
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
            ⟨by rw [hres]; exact hrun, hok, hvok, (by rw [← h14]; exact hvacc), Grow2.refl _, hlen, hmemo, hst,
              fun k _ _ => LiveKept.refl k x.gen x.ws⟩)))) ?_
        rw [← hsp]
        simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15]
        exact hm

end ConLecheX86.F2.Prove.Walk.LiftGo
