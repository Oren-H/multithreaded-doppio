import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.F11.G0.FvarGoC
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.Prove.F11.G0.FvarGo
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.Prove.F11.MentionsAny
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP nKey nRes numW wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns putK wpS_ask0 wpS_putK wpS_lookK)

variable [XHost]

omit [XHost] in
theorem sw32_64 (u : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := u.isLt; omega

omit [XHost] in
/-- `testl $256` on the header unit not zero: the bit F_FVAR is set. -/
theorem bit8_set32 {u : BitVec 32} (h : (u &&& 256#32 == 0#32) = false) : fld (BitVec.setWidth 64 u) 8 1 = 1 :=
  ConLecheX86.Prove.F11.G0.FvarGo.bit8_set (by rw [sw32_64]; exact h)

omit [XHost] in
/-- `testl $256` on the header unit zero: the bit F_FVAR is clear. -/
theorem bit8_clr32 {u : BitVec 32} (h : u &&& 256#32 = 0#32) : fld (BitVec.setWidth 64 u) 8 1 ≠ 1 :=
  ConLecheX86.Prove.F11.G0.FvarGo.bit8_clr (by rw [sw32_64]; exact h)

omit [XHost] in
/-- `cmpb $c, %al` equal: the tag byte is `c`. -/
theorem tag_eq32 {u : BitVec 32} {c : Nat} (h : BitVec.setWidth 8 u = BitVec.ofNat 8 c) :
    u.toNat % 256 = c % 256 := by
  have := congrArg BitVec.toNat h
  simpa [BitVec.toNat_setWidth] using this

omit [XHost] in
/-- `cmpb $c, %al` not equal: the tag byte is not `c`. -/
theorem tag_ne32 {u : BitVec 32} {c : Nat} (h : (BitVec.setWidth 8 u == BitVec.ofNat 8 c) = false) :
    u.toNat % 256 ≠ c % 256 := by
  intro he
  have : BitVec.setWidth 8 u = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, he]
  simp [this] at h

omit [XHost] in
theorem lp_of_tag {v : NodeE} {c : Nat} (h : tagOf (.e v) = c) (hc : c = 8 ∨ c = 11) : IsLP v := by
  subst h
  cases v <;> simp [tagOf, IsLP] at hc ⊢

omit [XHost] in
theorem c3_of_tag {v : NodeE} {c : Nat} (h : tagOf (.e v) = c) (hc : c = 5 ∨ c = 6 ∨ c = 7) : IsC3 v := by
  subst h
  cases v <;> simp [tagOf, IsC3] at hc ⊢

omit [XHost] in
/-- An expression node takes at least 3 units. -/
theorem units_e_ge (v : NodeE) : 3 ≤ (Node.e v).units := by
  unfold Node.units; split
  · omega
  · have := words_e_ge v; omega

omit [XHost] in
/-- The index unit of an fvar node (`movl 8(%r15,%rdi,4), %eax`: unit `h + 2`, the low half of word 1;
`addq $1, %rax`): the index + 1. -/
theorem fvar_rax {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h i ty : Nat}
    (hv : st.viewE? h = some (.fvar i ty)) :
    (BitVec.setWidth 64 (us.getD (h + 2) 0#32) + 1#64).toNat = fvP st h := by
  have hf : u64At us (h + 2) = pack i ty := viewE_fields har hv
  have hi := fvar_idx_lt hwf.toWF hv
  have hty : @LE.le Nat _ (ty + 3) h := (echildF hwf.toWF hv).2
  obtain ⟨-, hs2⟩ := viewE_span hwf har hv
  have hs2' : h + (Node.e (.fvar i ty)).units ≤ us.length := hs2
  have hcap := hwf.cap_le
  have hl := har.len
  have hty32 : ty < 2 ^ 32 := by simp only [Handle] at *; omega
  have hlo := (u64At_pack hf hi hty32).1
  rw [fvP_fvar hv, BitVec.toNat_add, unit_val hlo hi, show (1#64 : BitVec 64).toNat = 1 from rfl]
  omega

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region (Fin n x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk⟩ := id hargs
  obtain ⟨hB, hS4, hNA, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS4
  rw [← h15] at hB
  rw [← hrdi] at hn h32 hve
  have hlen := har.len
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hve
  have hspan := viewE_span hwf har hv
  have hw3 := units_e_ge v
  have hs2' : s.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by omega
  have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.ws.length := by omega
  have htag : (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32).toNat % 256 = tagOf (.e v) := viewE_tag har hv
  have hfvi : fld (BitVec.setWidth 64 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32)) 8 1 = 1 ↔
      x.st.hasFV s.regs.rdi.toBitVec.toNat = true := ConLecheX86.F2.Prove.F11.G0.Fvar.fvbit_iff har hv
  have h56 : RdOK (s.regs.r14.toBitVec + 56#64) 8 := RdOK.of_wr (hS4.sub 56 8 (by decide))
  simp only [EarlyMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := hsp ▸ hal
  xrun hk
  ·
    xend
    exact out_exh (n := n) h14 h15 hdf hkept (any_of (by xent) hm)
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hc3 := c3_of_tag hc (by decide)
    xcutm (Cut.c3 v)
    · rw [cuts_pre_c3]
      refine ⟨?_, hc3⟩
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, hrdi ▸ hv, hc3.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
    · rw [cuts_mem_c3]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 3 < 4
      decide
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 6#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hc3 := c3_of_tag hc (by decide)
    xcutm (Cut.c3 v)
    · rw [cuts_pre_c3]
      refine ⟨?_, hc3⟩
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, hrdi ▸ hv, hc3.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
    · rw [cuts_mem_c3]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 3 < 4
      decide
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 7#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hc3 := c3_of_tag hc (by decide)
    xcutm (Cut.c3 v)
    · rw [cuts_pre_c3]
      refine ⟨?_, hc3⟩
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, hrdi ▸ hv, hc3.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
    · rw [cuts_mem_c3]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 3 < 4
      decide
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 8#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hlp := lp_of_tag hc (by decide)
    xcutm (Cut.memo v)
    · rw [cuts_pre_memo]
      refine ⟨?_, ?hdr, hlp⟩
      case hdr => unfold Hdr; xnormt; rw [hrdi]
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, hrdi ▸ hv, hlp.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
    · rw [cuts_mem_memo]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 3 < 4
      decide
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 11#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hlp := lp_of_tag hc (by decide)
    xcutm (Cut.memo v)
    · rw [cuts_pre_memo]
      refine ⟨?_, ?hdr, hlp⟩
      case hdr => unfold Hdr; xnormt; rw [hrdi]
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, hrdi ▸ hv, hlp.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
    · rw [cuts_mem_memo]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 3 < 4
      decide
  ·
    have hb := bit8_clr32 ‹x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32›
    have hz : fvP x.st s.regs.rdi.toBitVec.toNat = 0 := by
      rw [fvP_zero_iff hwf.toWF _ hve]
      cases e : x.st.hasFV s.regs.rdi.toBitVec.toNat
      · rfl
      · exact absurd (hfvi.2 e) hb
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.c ?_ ?_ ?_ ?_ (KAfter.refl hwk.1) ?_ hm
    · xnormt; rw [hsp]
    · fxn hdf
    · fxn hsaved
    · fxn hkept
    · xnormt; rw [← hrdi, hz]
  ·
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8›
    rw [htag] at hc
    obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp [tagOf] at hc)
    have hr := fvar_rax hwf har hv
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.c ?_ ?_ ?_ ?_ (KAfter.refl hwk.1) ?_ hm
    · xnormt; rw [hsp]
    · fxn hdf
    · fxn hsaved
    · fxn hkept
    · xnormt; rw [← hrdi, hr]
  ·
    have n2 := tag_ne32 ‹(BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) == 2#8) = false›
    have n5 := tag_ne32 ‹(BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) == 5#8) = false›
    have n6 := tag_ne32 ‹(BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) == 6#8) = false›
    have n7 := tag_ne32 ‹(BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) == 7#8) = false›
    have n8 := tag_ne32 ‹(BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) == 8#8) = false›
    have n11 := tag_ne32 ‹(BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) == 11#8) = false›
    rw [htag] at n2 n5 n6 n7 n8 n11
    have hz := leaf_zero hv rfl n2 n5 n6 n7 n8 n11
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.c ?_ ?_ ?_ ?_ (KAfter.refl hwk.1) ?_ hm
    · xnormt; rw [hsp]
    · fxn hdf
    · fxn hsaved
    · fxn hkept
    · xnormt; rw [← hrdi, hz]

omit [XHost] in
theorem area_top24 (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - BitVec.ofNat 64 24) 24 ∗ (memRegion (r - 32#64) 8 ∗ memRegion lo ((r - 32#64).toNat - lo.toNat)) := by
  have e : memRegion (r - BitVec.ofNat 64 24) 24 = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8) := by
    rw [memRegion_split_top (r := r) (n := 8) (d := 24) (by decide) (by decide), show r - BitVec.ofNat 64 24 = r - 8#64 - BitVec.ofNat 64 16 by bv_omega,
      show (24 - 8 : Nat) = 16 from rfl, memRegion_split_top (r := r - 8#64) (n := 8) (d := 16) (by decide) (by decide), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by bv_omega,
      show r - 8#64 - BitVec.ofNat 64 16 = r - 24#64 by bv_omega]
  rw [area_top4 lo r h, e]
  simp only [sepConj_assoc]

omit [XHost] in
theorem low_zext (r : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 r) = r := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := r.isLt; omega

abbrev keyA (x : KWalk) (t : MachineData) : BitVec 64 := keyP t.regs.rdi.toBitVec.toNat 0 x.c.num

set_option maxHeartbeats 4000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (look : KLookRuns) (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : NodeE) :
    (cuts n x R ra t).Region (Fin n x R ra t) (.memo v) := by
  xenter hk
  obtain ⟨hpr, hhd, hlp⟩ := hpre
  unfold Probe at hpr
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hE, hrR, hv, hcomp, hfv⟩ := id hpr
  obtain ⟨hal, hargs, hacc, hg⟩ := id hE
  obtain ⟨hwf, har, hn, h32, hve, hwk⟩ := id hargs
  obtain ⟨hB, hS4, hNA, hSA⟩ := id hacc
  obtain ⟨hmm, hslack⟩ := id hwk
  obtain ⟨hwT, -, hwW⟩ := id hNA
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS4 hwT hwW
  rw [← h15] at hB
  have h0 : fvP x.st t.regs.rdi.toBitVec.toNat ≠ 0 := fun e => by
    rw [(fvP_zero_iff hwf.toWF _ hve).1 e] at hfv; exact absurd hfv (by decide)
  have hle := fvP_le hwf.toWF t.regs.rdi.toBitVec.toNat
  have hlen := har.len
  have hspan := viewE_span hwf har hv
  have hw3 := units_e_ge v
  have hs2' : t.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by rw [hrdi]; omega
  have hS3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr (hS4.sub 3640 4 (by decide))
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; omega
  have hst24 : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    have hg := hSA.guard (slack := 24) (by rw [← hsp]; omega)
    rw [← hsp] at hg
    exact ⟨hg.1.within (by bv_omega), hg.2.within (by bv_omega)⟩
  have hko := ConLecheX86.F2.Prove.Walk.Wn.keyP_of h32 (Nat.zero_le 65535) hmm.pos hmm.ok.num
  simp only [EarlyMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_ask0 (c := x.c) (e := t.regs.rdi.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmm.ok hmm.pos ?hdi h32 hS3640 hwT ?hF ?_
  case hdi => rw [hrdi]
  case hF => xent
  intro j hj
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyA x t := ⟨_, rfl⟩
  rw [show keyP t.regs.rdi.toBitVec.toNat 0 x.c.num = K from hK.symm]
  xstep 1
  ·
    xcutm (Cut.miss x.c (.own j) v)
    · rw [cuts_pre_miss]
      exact ⟨hpr, hhd, hlp, rfl, KAfter.refl hmm, hj⟩
    · rw [cuts_mem_miss]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 2 < 3
      decide
  xstep 1
  ·
    xrun hk
    rw [area_top24 x.lo s.regs.rsp.toBitVec hlo32]
    refine wpS_lookK look (Q := FvQ x.st x.c.num) (N := x.c.num) (k := K) (c := x.c) (i := .own j) (F := ?F) hmm (by rw [hK]; exact hko.1) rfl hj rfl hS4 hwW hdf hst24 ?hP ?_
    case hP => xent
    intro q hq s' w hm' hmk hsp' hsv' hdf' hdi' hdx' hor hmem
    obtain ⟨hbx', hbp', h12', h13', h14', h15'⟩ := id hsv'
    simp only at hbx' hbp' h12' h13' h14' h15' hsp' hdi' hdx'
    have haf : KAfter (FvQ x.st x.c.num) x.c { x.c with wk := w } := ⟨hm', rfl, hmk⟩
    have hrR' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hsp']; exact hrR
    have hB' : RdOK s'.regs.r15.toBitVec (4 * x.ws.length) := by rw [h15']; exact hB
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hq hmem ?_
    simp only
    rw [← h14', ← h15', ← hsp']
    rcases hor with ⟨r, hr, hr0, hQ⟩ | ⟨h00, i', hi', hcx'⟩
    ·
      have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by
        rw [hr, low_zext, beq_eq_false_iff_ne]; exact hr0
      have hP1 : FvP x.st t.regs.rdi.toBitVec.toNat 0 r := Says.get (hK ▸ hQ) h32 (Nat.zero_le _)
      xrun hk
      xend
      refine go_ret { x.c with wk := w } ?_ hdf' ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ Kept.intro haf ?_ ?_
      · show s'.regs.rsp.toBitVec + 8#64 = _
        rw [hsp', hsp]
      · exact hbx'.trans hbx
      · exact hbp'.trans hbp
      · exact h12'.trans h12
      · exact h13'.trans h13
      · exact h14'.trans h14
      · exact h15'.trans h15
      · show s'.regs.rax.toBitVec.toNat = _
        rw [hr]; exact back_look hP1 hr0 hle
      · rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32)]
        rw [h14', h15', hsp', h14, h15, hsp] at hm
        simp only [KWalkCells]
        xsep hm
    ·
      have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = true := by rw [h00]; rfl
      have hdi2 : s'.regs.rdi = s.regs.rdi := hdi'
      have hix' : s'.regs.rdi.toBitVec.toNat < x.ws.length := by rw [hdi2]; exact hix
      xstep 2
      · have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [hz] at hb; exact absurd hb (by decide)
      refine wpS_fullWay (c := { x.c with wk := w }) (F := ?Fu) (S := s'.regs.r14.toBitVec) rfl (by rw [h14']; exact hS4) ?hFu (fun f => ?_) (fun f => ?_)
      case hFu => xent
      ·
        refine own_exit (x := x) (R := R) (ra := ra) (c := { x.c with wk := w }) (fun st h => Or.inl (Or.inr h)) (h14'.trans h14) (h15'.trans h15) hdf' Kept.intro haf ?_
        rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32)]
        simp only [KWalkCells]
        rw [h14', h15', hsp', h14, h15, hsp]
        xent
      xrun hk
      xcutm (Cut.miss { x.c with wk := w } i' v)
      · rw [cuts_pre_miss]
        refine ⟨?_, ?_, hlp, hcx', haf, hi'⟩
        · refine ⟨hsp'.trans hsp, hdi'.trans hrdi, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13, h14'.trans h14, h15'.trans h15⟩, hdf', Kept.intro, hE, hrR', hv, hcomp, hfv⟩
        · unfold Hdr; xnormt; rw [hdi2, hrdi]
      · rw [cuts_mem_miss]
        simp only [EarlyMem, KWalkCells]
        rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32), memRegion_zero, SepProp.emp_sepConj]
        rw [h14', h15', hsp', h14, h15, hsp] at hm
        xsep hm
      · show 2 < 3
        decide
  ·
    have hke : nKey x.c.wn j = K := by
      have h1 : (nKey x.c.wn j).ult K = false := by assumption
      have h2 : K.ult (nKey x.c.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    refine wpS_nload (c := x.c) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmm.ok.len hj rfl hwT ?hF ?_
    case hF => xent
    have hP1 : FvP x.st t.regs.rdi.toBitVec.toNat 0 (nRes x.c.wn j) := Says.get (hmm.hit hj (hke.trans hK)) h32 (Nat.zero_le _)
    generalize nRes x.c.wn j = r at hP1 ⊢
    xrun hk
    xend
    refine go_ret x.c ?_ hdf hsaved hkept (KAfter.refl hmm) ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · exact back_hit hP1 h0 hle
    · rw [h14, h15, hsp] at hm
      simp only [KWalkCells]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_c3 {k : Nat} (hk : XInfixAt code k) (look : KLookRuns) (n : Nat) (x : KWalk) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : NodeE) :
    (cuts n x R ra t).Region (Fin n x R ra t) (.c3 v) := by
  xenter hk
  obtain ⟨hpr, hc3⟩ := hpre
  unfold Probe at hpr
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hE, hrR, hv, hcomp, hfv⟩ := id hpr
  obtain ⟨hal, hargs, hacc, hg⟩ := id hE
  obtain ⟨hwf, har, hn, h32, hve, hwk⟩ := id hargs
  obtain ⟨hB, hS4, hNA, hSA⟩ := id hacc
  obtain ⟨hmm, hslack⟩ := id hwk
  obtain ⟨hwT, -, hwW⟩ := id hNA
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS4 hwT hwW
  rw [← h15] at hB
  have h0 : fvP x.st t.regs.rdi.toBitVec.toNat ≠ 0 := fun e => by
    rw [(fvP_zero_iff hwf.toWF _ hve).1 e] at hfv; exact absurd hfv (by decide)
  have hle := fvP_le hwf.toWF t.regs.rdi.toBitVec.toNat
  have hlen := har.len
  have hspan := viewE_span hwf har hv
  have hw3 := units_e_ge v
  have hs2' : t.regs.rdi.toBitVec.toNat + (Node.e v).units ≤ x.ws.length := hspan.2
  have hix : s.regs.rdi.toBitVec.toNat < x.ws.length := by rw [hrdi]; omega
  have hS3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr (hS4.sub 3640 4 (by decide))
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; omega
  have hst24 : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    have hg := hSA.guard (slack := 24) (by rw [← hsp]; omega)
    rw [← hsp] at hg
    exact ⟨hg.1.within (by bv_omega), hg.2.within (by bv_omega)⟩
  have hko := ConLecheX86.F2.Prove.Walk.Wn.keyP_of h32 (Nat.zero_le 65535) hmm.pos hmm.ok.num
  simp only [EarlyMem, KWalkCells]
  rw [← h14, ← h15, ← hsp]
  xstep 1
  refine wpS_ask0 (c := x.c) (e := t.regs.rdi.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmm.ok hmm.pos ?hdi h32 hS3640 hwT ?hF ?_
  case hdi => rw [hrdi]
  case hF => xent
  intro j hj
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyA x t := ⟨_, rfl⟩
  rw [show keyP t.regs.rdi.toBitVec.toNat 0 x.c.num = K from hK.symm]
  xstep 1
  ·
    xcutm (Cut.m3 x.c (.own j) v)
    · rw [cuts_pre_m3]
      exact ⟨hpr, hc3, rfl, KAfter.refl hmm, hj⟩
    · rw [cuts_mem_m3]
      simp only [EarlyMem, KWalkCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · show 2 < 3
      decide
  xstep 1
  ·
    xrun hk
    rw [area_top24 x.lo s.regs.rsp.toBitVec hlo32]
    refine wpS_lookK look (Q := FvQ x.st x.c.num) (N := x.c.num) (k := K) (c := x.c) (i := .own j) (F := ?F) hmm (by rw [hK]; exact hko.1) rfl hj rfl hS4 hwW hdf hst24 ?hP ?_
    case hP => xent
    intro q hq s' w hm' hmk hsp' hsv' hdf' hdi' hdx' hor hmem
    obtain ⟨hbx', hbp', h12', h13', h14', h15'⟩ := id hsv'
    simp only at hbx' hbp' h12' h13' h14' h15' hsp' hdi' hdx'
    have haf : KAfter (FvQ x.st x.c.num) x.c { x.c with wk := w } := ⟨hm', rfl, hmk⟩
    have hrR' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hsp']; exact hrR
    have hB' : RdOK s'.regs.r15.toBitVec (4 * x.ws.length) := by rw [h15']; exact hB
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hq hmem ?_
    simp only
    rw [← h14', ← h15', ← hsp']
    rcases hor with ⟨r, hr, hr0, hQ⟩ | ⟨h00, i', hi', hcx'⟩
    ·
      have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by
        rw [hr, low_zext, beq_eq_false_iff_ne]; exact hr0
      have hP1 : FvP x.st t.regs.rdi.toBitVec.toNat 0 r := Says.get (hK ▸ hQ) h32 (Nat.zero_le _)
      xrun hk
      xend
      refine go_ret { x.c with wk := w } ?_ hdf' ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ Kept.intro haf ?_ ?_
      · show s'.regs.rsp.toBitVec + 8#64 = _
        rw [hsp', hsp]
      · exact hbx'.trans hbx
      · exact hbp'.trans hbp
      · exact h12'.trans h12
      · exact h13'.trans h13
      · exact h14'.trans h14
      · exact h15'.trans h15
      · show s'.regs.rax.toBitVec.toNat = _
        rw [hr]; exact back_look hP1 hr0 hle
      · rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32)]
        rw [h14', h15', hsp', h14, h15, hsp] at hm
        simp only [KWalkCells]
        xsep hm
    ·
      have hz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = true := by rw [h00]; rfl
      have hdi2 : s'.regs.rdi = s.regs.rdi := hdi'
      have hix' : s'.regs.rdi.toBitVec.toNat < x.ws.length := by rw [hdi2]; exact hix
      xstep 2
      · have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [hz] at hb; exact absurd hb (by decide)
      refine wpS_fullWay (c := { x.c with wk := w }) (F := ?Fu) (S := s'.regs.r14.toBitVec) rfl (by rw [h14']; exact hS4) ?hFu (fun f => ?_) (fun f => ?_)
      case hFu => xent
      ·
        refine own_exit (x := x) (R := R) (ra := ra) (c := { x.c with wk := w }) (fun st h => Or.inl (Or.inr h)) (h14'.trans h14) (h15'.trans h15) hdf' Kept.intro haf ?_
        rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32)]
        simp only [KWalkCells]
        rw [h14', h15', hsp', h14, h15, hsp]
        xent
      xrun hk
      xcutm (Cut.m3 { x.c with wk := w } i' v)
      · rw [cuts_pre_m3]
        refine ⟨?_, hc3, hcx', haf, hi'⟩
        · refine ⟨hsp'.trans hsp, hdi'.trans hrdi, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13, h14'.trans h14, h15'.trans h15⟩, hdf', Kept.intro, hE, hrR', hv, hcomp, hfv⟩
      · rw [cuts_mem_m3]
        simp only [EarlyMem, KWalkCells]
        rw [area_top24 x.lo t.regs.rsp.toBitVec (by rw [← hsp]; exact hlo32), memRegion_zero, SepProp.emp_sepConj]
        rw [h14', h15', hsp', h14, h15, hsp] at hm
        xsep hm
      · show 2 < 3
        decide
  ·
    have hke : nKey x.c.wn j = K := by
      have h1 : (nKey x.c.wn j).ult K = false := by assumption
      have h2 : K.ult (nKey x.c.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    refine wpS_nload (c := x.c) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmm.ok.len hj rfl hwT ?hF ?_
    case hF => xent
    have hP1 : FvP x.st t.regs.rdi.toBitVec.toNat 0 (nRes x.c.wn j) := Says.get (hmm.hit hj (hke.trans hK)) h32 (Nat.zero_le _)
    generalize nRes x.c.wn j = r at hP1 ⊢
    xrun hk
    xend
    refine go_ret x.c ?_ hdf hsaved hkept (KAfter.refl hmm) ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · exact back_hit hP1 h0 hle
    · rw [h14, h15, hsp] at hm
      simp only [KWalkCells]
      xsep hm

end ConLecheX86.F2.Prove.F11.G0.FvarGo
