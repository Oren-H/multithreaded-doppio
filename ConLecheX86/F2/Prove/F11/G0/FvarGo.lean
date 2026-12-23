import ConLecheX86.F2.Prove.F11.G0.FvarGoC
import ConLecheX86.Prove.F11.G0.FvarGo
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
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
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((fvrGoC n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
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
  simp only [fvrGoC, WalkCells]
  rw [← h14, ← h15]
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
    xcut (.c3 v)
    · refine ⟨?_, hc3⟩
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, ?_, hrdi ▸ hv, hc3.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
      · xnormt; rw [hrdi]
    · simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    all_goals decide
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 6#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hc3 := c3_of_tag hc (by decide)
    xcut (.c3 v)
    · refine ⟨?_, hc3⟩
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, ?_, hrdi ▸ hv, hc3.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
      · xnormt; rw [hrdi]
    · simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    all_goals decide
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 7#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hc3 := c3_of_tag hc (by decide)
    xcut (.c3 v)
    · refine ⟨?_, hc3⟩
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, ?_, hrdi ▸ hv, hc3.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
      · xnormt; rw [hrdi]
    · simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    all_goals decide
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 8#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hlp := lp_of_tag hc (by decide)
    xcut (.memo v)
    · refine ⟨?_, hlp⟩
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, ?_, hrdi ▸ hv, hlp.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
      · xnormt; rw [hrdi]
    · simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    all_goals decide
  ·
    have hb := bit8_set32 ‹(x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 == 0#32) = false›
    have hc := tag_eq32 ‹BitVec.setWidth 8 (x.ws.getD s.regs.rdi.toBitVec.toNat 0#32) = 11#8›
    rw [htag] at hc
    have hfv := hfvi.1 hb
    have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h
    have hlp := lp_of_tag hc (by decide)
    xcut (.memo v)
    · refine ⟨?_, hlp⟩
      unfold Probe
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hal', hargs, hacc, hsp ▸ hg⟩, ?_, ?_, hrdi ▸ hv, hlp.comp, hrdi ▸ hfv⟩
      · fxn hsp
      · fxn hrdi
      · fxn hsaved
      · fxn hdf
      · fxn hkept
      · fxn hrR
      · xnormt; rw [hrdi]
    · simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    all_goals decide
  ·
    have hb := bit8_clr32 ‹x.ws.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32›
    have hz : fvP x.st s.regs.rdi.toBitVec.toNat = 0 := by
      rw [fvP_zero_iff hwf.toWF _ hve]
      cases e : x.st.hasFV s.regs.rdi.toBitVec.toNat
      · rfl
      · exact absurd (hfvi.2 e) hb
    xend
    rw [h14, h15, hsp] at hm
    refine go_ret x.mws ?_ ?_ ?_ ?_ (area_same hwk) ?_ hm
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
    refine go_ret x.mws ?_ ?_ ?_ ?_ (area_same hwk) ?_ hm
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
    refine go_ret x.mws ?_ ?_ ?_ ?_ (area_same hwk) ?_ hm
    · xnormt; rw [hsp]
    · fxn hdf
    · fxn hsaved
    · fxn hkept
    · xnormt; rw [← hrdi, hz]

theorem cuts_pre_miss (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE)
    (s : MachineData) : (cuts n x R ra t).pre (.miss v) s = (Probe n x t v s ∧ IsLP v) := rfl

theorem cuts_mem_miss (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE)
    (s : MachineData) (m : DataMem) : (cuts n x R ra t).mem (.miss v) s m =
      SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((fvrGoC n).pre x t.noMem ∗ R)) m := rfl

theorem cuts_pre_m3 (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE)
    (s : MachineData) : (cuts n x R ra t).pre (.m3 v) s = (Probe n x t v s ∧ IsC3 v) := rfl

theorem cuts_mem_m3 (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE)
    (s : MachineData) (m : DataMem) : (cuts n x R ra t).mem (.m3 v) s m =
      SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((fvrGoC n).pre x t.noMem ∗ R)) m := rfl

set_option maxHeartbeats 4000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : NodeE) :
    (cuts n x R ra t).Region ((fvrGoC n).Outcome 0 x R ra t) (.memo v) := by
  xenter hk
  obtain ⟨hpr, hlp⟩ := hpre
  unfold Probe EntryOK at hpr
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, ⟨hal, hargs, hacc, hg⟩, hrR, hrax, hv, hcomp, hfv⟩ := hpr
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  simp only [fvrGoC, WalkCells]
  rw [← h14, ← h15]
  have hsl : slotOf s.regs.rdi.toBitVec < 65536 := slotOf_lt s.regs.rdi.toBitVec
  have hml' : x.mws.length = 2097152 := hml
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  have hbx' : s.regs.rbx.toBitVec = x.wbase + 7340032#64 := by rw [hbx]; exact hrbx
  xrun hk
  rw [hbx', slot_off, slot7]
  have hJ16 : (16 * slotOf s.regs.rdi.toBitVec + 7340032) % 16 = 0 := by omega
  have hJ2 : 16 * slotOf s.regs.rdi.toBitVec + 7340032 + 16 ≤ 16777216 := by omega
  generalize hJ : 16 * slotOf s.regs.rdi.toBitVec + 7340032 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < x.mws.length := by omega
  have hj : J / 16 = kslot fvKind (slotOf s.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, fvKind]; omega
  rw [slot_split x.wbase x.mws hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by omega)]; omega)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  ·
    fcutm (Cut.miss v)
    · rw [cuts_pre_miss]
      refine ⟨?_, hlp⟩
      unfold Probe
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨hal, hargs, hacc, hg⟩, ?_, ?_, hv, hcomp, hfv⟩
      · fxs hsp
      · fxs hrdi
      · fxs hsaved.1
      · fxs hsaved.2.1
      · fxs hsaved.2.2.1
      · fxs hsaved.2.2.2.1
      · fxs hsaved.2.2.2.2.1
      · fxs hsaved.2.2.2.2.2
      · fxs hdf
      · fxs hkept.1
      · fxs hkept.2.1
      · fxs hkept.2.2.1
      · fxs hkept.2.2.2
      · fxs hrR
      · fxs hrax
    · rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl] at hm
      rw [cuts_mem_miss]
      xnormt
      simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    · show 2 < 3
      decide
  ·
    fcutm (Cut.miss v)
    · rw [cuts_pre_miss]
      refine ⟨?_, hlp⟩
      unfold Probe
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨hal, hargs, hacc, hg⟩, ?_, ?_, hv, hcomp, hfv⟩
      · fxs hsp
      · fxs hrdi
      · fxs hsaved.1
      · fxs hsaved.2.1
      · fxs hsaved.2.2.1
      · fxs hsaved.2.2.2.1
      · fxs hsaved.2.2.2.2.1
      · fxs hsaved.2.2.2.2.2
      · fxs hdf
      · fxs hkept.1
      · fxs hkept.2.1
      · fxs hkept.2.2.1
      · fxs hkept.2.2.2
      · fxs hrR
      · fxs hrax
    · rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl] at hm
      rw [cuts_mem_miss]
      xnormt
      simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    · show 2 < 3
      decide
  ·
    have hkey := ‹wKey x.mws (J / 16) = s.regs.rdi.toBitVec›
    have hgen := ‹wGen x.mws (J / 16) = x.gen›
    rw [hj] at hkey hgen
    have hh : (wRes x.mws (kslot fvKind (slotOf s.regs.rdi.toBitVec))).toNat + 1 =
        fvP x.st s.regs.rdi.toBitVec.toNat := memo_hit hmok hsl hkey hgen
    have hlt := (wRes x.mws (J / 16)).isLt
    xend
    rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl, h14, h15, hsp] at hm
    refine go_ret x.mws ?_ ?_ ?_ ?_ (area_same hwk) ?_ hm
    · xnormt; rw [hsp]
    · fxs hdf
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · fxs hsaved.1
      · fxs hsaved.2.1
      · fxs hsaved.2.2.1
      · fxs hsaved.2.2.2.1
      · fxs hsaved.2.2.2.2.1
      · fxs hsaved.2.2.2.2.2
    · refine ⟨?_, ?_, ?_, ?_⟩
      · fxs hkept.1
      · fxs hkept.2.1
      · fxs hkept.2.2.1
      · fxs hkept.2.2.2
    · xnormt
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, show (1#64 : BitVec 64).toNat = 1 from rfl, ← hrdi, ← hh, ← hj]
      omega

set_option maxHeartbeats 4000000 in
theorem r_c3 {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WalkArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : NodeE) :
    (cuts n x R ra t).Region ((fvrGoC n).Outcome 0 x R ra t) (.c3 v) := by
  xenter hk
  obtain ⟨hpr, hc3⟩ := hpre
  unfold Probe EntryOK at hpr
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, ⟨hal, hargs, hacc, hg⟩, hrR, hrax, hv, hcomp, hfv⟩ := hpr
  obtain ⟨hwf, har, hn, h32, hve, hwk, hrbx⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hml, hmok, hmst, hslack, hwb⟩ := id hwk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  simp only [fvrGoC, WalkCells]
  rw [← h14, ← h15]
  have hsl : slotOf s.regs.rdi.toBitVec < 65536 := slotOf_lt s.regs.rdi.toBitVec
  have hml' : x.mws.length = 2097152 := hml
  have hW' : WrOK x.wbase 16777216 := hW
  have hwb' : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hwb
  have hbx' : s.regs.rbx.toBitVec = x.wbase + 7340032#64 := by rw [hbx]; exact hrbx
  xrun hk
  rw [hbx', slot_off, slot7]
  have hJ16 : (16 * slotOf s.regs.rdi.toBitVec + 7340032) % 16 = 0 := by omega
  have hJ2 : 16 * slotOf s.regs.rdi.toBitVec + 7340032 + 16 ≤ 16777216 := by omega
  generalize hJ : 16 * slotOf s.regs.rdi.toBitVec + 7340032 = J at hJ16 hJ2 ⊢
  have hJl : J / 8 + 1 < x.mws.length := by omega
  have hj : J / 16 = kslot fvKind (slotOf s.regs.rdi.toBitVec) := by
    simp only [kslot, kSlots, fvKind]; omega
  rw [slot_split x.wbase x.mws hJ16 hJl]
  have hAw : WrOK (x.wbase + BitVec.ofNat 64 J) 16 := hW'.within (by rw [off_eq _ (by omega)]; omega)
  have hAr : RdOK (x.wbase + BitVec.ofNat 64 J) 16 := RdOK.of_wr hAw
  generalize hA : x.wbase + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  ·
    fcutm (Cut.m3 v)
    · rw [cuts_pre_m3]
      refine ⟨?_, hc3⟩
      unfold Probe
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨hal, hargs, hacc, hg⟩, ?_, ?_, hv, hcomp, hfv⟩
      · fxs hsp
      · fxs hrdi
      · fxs hsaved.1
      · fxs hsaved.2.1
      · fxs hsaved.2.2.1
      · fxs hsaved.2.2.2.1
      · fxs hsaved.2.2.2.2.1
      · fxs hsaved.2.2.2.2.2
      · fxs hdf
      · fxs hkept.1
      · fxs hkept.2.1
      · fxs hkept.2.2.1
      · fxs hkept.2.2.2
      · fxs hrR
      · fxs hrax
    · rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl] at hm
      rw [cuts_mem_m3]
      xnormt
      simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    · show 2 < 3
      decide
  ·
    fcutm (Cut.m3 v)
    · rw [cuts_pre_m3]
      refine ⟨?_, hc3⟩
      unfold Probe
      refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨hal, hargs, hacc, hg⟩, ?_, ?_, hv, hcomp, hfv⟩
      · fxs hsp
      · fxs hrdi
      · fxs hsaved.1
      · fxs hsaved.2.1
      · fxs hsaved.2.2.1
      · fxs hsaved.2.2.2.1
      · fxs hsaved.2.2.2.2.1
      · fxs hsaved.2.2.2.2.2
      · fxs hdf
      · fxs hkept.1
      · fxs hkept.2.1
      · fxs hkept.2.2.1
      · fxs hkept.2.2.2
      · fxs hrR
      · fxs hrax
    · rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl] at hm
      rw [cuts_mem_m3]
      xnormt
      simp only [fvrGoC, WalkCells, MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    · show 2 < 3
      decide
  ·
    have hkey := ‹wKey x.mws (J / 16) = s.regs.rdi.toBitVec›
    have hgen := ‹wGen x.mws (J / 16) = x.gen›
    rw [hj] at hkey hgen
    have hh : (wRes x.mws (kslot fvKind (slotOf s.regs.rdi.toBitVec))).toNat + 1 =
        fvP x.st s.regs.rdi.toBitVec.toNat := memo_hit hmok hsl hkey hgen
    have hlt := (wRes x.mws (J / 16)).isLt
    xend
    rw [← hA, ← slot_split x.wbase x.mws hJ16 hJl, h14, h15, hsp] at hm
    refine go_ret x.mws ?_ ?_ ?_ ?_ (area_same hwk) ?_ hm
    · xnormt; rw [hsp]
    · fxs hdf
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · fxs hsaved.1
      · fxs hsaved.2.1
      · fxs hsaved.2.2.1
      · fxs hsaved.2.2.2.1
      · fxs hsaved.2.2.2.2.1
      · fxs hsaved.2.2.2.2.2
    · refine ⟨?_, ?_, ?_, ?_⟩
      · fxs hkept.1
      · fxs hkept.2.1
      · fxs hkept.2.2.1
      · fxs hkept.2.2.2
    · xnormt
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, show (1#64 : BitVec 64).toNat = 1 from rfl, ← hrdi, ← hh, ← hj]
      omega

end ConLecheX86.F2.Prove.F11.G0.FvarGo
