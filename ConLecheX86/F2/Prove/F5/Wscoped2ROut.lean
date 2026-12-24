import ConLecheX86.F2.Prove.F5.Wscoped2Cuts
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.Wscoped2

variable [XHost]

/-! ## The stack area around the frame -/

omit [XHost] in
/-- The top 8 bytes of the stack area split off. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

omit [XHost] in
/-- **The stack area with an arm's frame split off the top**: the five words of the frame (the return cell, the
key, the slot, the saved `rbx` and `rbp`), the pad word and the callee's return cell. -/
theorem split48 {lo T : BitVec 64} (h : lo.toNat + 48 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
      memRegion (T - 48#64) 8 ∗ memRegion lo ((T - 48#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e32 : (T - 32#64).toNat = T.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e40 : (T - 40#64).toNat = T.toNat - 40 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split8 (by lia), split8 (r := T - 8#64) (by lia), show T - 8#64 - 8#64 = T - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    split8 (r := T - 16#64) (by lia), show T - 16#64 - 8#64 = T - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    split8 (r := T - 24#64) (by lia), show T - 24#64 - 8#64 = T - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    split8 (r := T - 32#64) (by lia), show T - 32#64 - 8#64 = T - 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    split8 (r := T - 40#64) (by lia), show T - 40#64 - 8#64 = T - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-! ## The return from an arm's frame -/

/-- **A return of `wscoped_go` from an arm's frame.** `r` is the stack pointer at the exit label (the entry's
`rsp - 40`); the frame's five words and the two words below them are back in the stack area, the area is `ws'`
the table is `ws'` and the answer is `b`. -/
theorem arm_ret {N : Nat} {x : WsArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (ws' : List (BitVec 64)) (b : Bool) (hr : r + 40#64 = t.regs.rsp.toBitVec)
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hlen : ws'.length = wscWords) (hok : ConLecheX86.Hand.WscTab.WscOK x.st ws')
    (hres : wscopedBW x.st (c0 t) (e0 t) = some b) (hrax : st.regs.rax.toBitVec.toNat = b.toNat)
    (hjoin : st.dmem ⊨ memRegion (r + 40#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 24#64) 8 ∗
      memRegion (r + 16#64) 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
      memRegion x.lo ((r - 8#64).toNat - x.lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗
        (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
          ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws)) ∗
        ((t.regs.r14.toBitVec + 37748736#64) ↦₆₄* ws') ∗ R)) :
    (goCn N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hres, hrax⟩⟩
  apply sysv_ret_mem (by lia)
  simp only [goCn, wscopedGoC, WsCells, WscCells, LiftCells, MachineData.noMem, BitVec.sub_zero, memRegion_zero,
    SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (Entails.sepExists_right ws'
    (SepProp.pure_intro ⟨hlen, hok⟩)))) ?_
  rw [← hr, split48 (lo := x.lo) (T := r + 40#64) (by rw [hr]; exact hlo),
    show r + 40#64 - 8#64 = r + 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r + 40#64 - 16#64 = r + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r + 40#64 - 24#64 = r + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r + 40#64 - 32#64 = r + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r + 40#64 - 40#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r + 40#64 - 48#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xsep hjoin

/-! ## `wscoped_go__out0`: the answer `false` -/

set_option maxHeartbeats 4000000 in
theorem r_out0 {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WsArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (c cur : Nat) (ws1 : List (BitVec 64)) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) (.out0 c cur ws1) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hbx, hbp, hinv, hE, hlimT, hws⟩, hans⟩ := hpre
  obtain ⟨hdc, hfvc, hcn, hW⟩ := id hinv
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen, hnw, hwl, hwok⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  obtain ⟨hrdf, hwrf⟩ := StackArea.guard (slack := 40) harea (by lia)
  have ersp : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ersp] at hrdf hwrf
  simp only [ArmMem, FM, LiftCells, WscCells]
  as_aux_lemma =>
    xrun hk
    xend
    refine arm_ret s.regs.rsp.toBitVec ws1 false hsp (by lia) ?_ hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept
      hws.len hws.ok (hW.trans hans) rfl ?_
    · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [h14, h15] at hm
      xsep hm

/-- The factors of `FM` that none of the instructions of `wscoped_go__out1` touches, as ONE frame. -/
def FRest (x : WsArgs) (R : SepProp) (r B S : BitVec 64) : SepProp :=
  memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗ memRegion x.lo ((r - 8#64).toNat - x.lo.toNat) ∗
    (X86WP.Heap.pointsToWords32 B x.img.us) ∗ LiftCells S x.lim x.gen x.wbase x.ws ∗ R

omit [XHost] in
/-- `FM` with the table in front, the frame's five words next, the rest as one frame. -/
theorem fm_front (x : WsArgs) (R : SepProp) (ra : Int64) (r B S : BitVec 64) (ws1 : List (BitVec 64))
    (key sl v1 v2 : BitVec 64) :
    FM x R ra r B S ws1 key sl v1 v2 =
      ((S + 37748736#64) ↦₆₄* ws1) ∗ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((r + 32#64) ↦₆₄ key) ∗ ((r + 24#64) ↦₆₄ sl) ∗ ((r + 16#64) ↦₆₄ v1) ∗ ((r + 8#64) ↦₆₄ v2) ∗
        FRest x R r B S := by
  simp only [FM, FRest, WscCells]
  ac_rfl

omit [XHost] in
/-- **The word written at `wscoped_go__out1` keeps the table true**: its low half is `cur` (a live handle), its
high half `c`, and the cut carries `wscopedBW x.st c cur = some true` (`WscOK.set`). -/
theorem out1_facts {x : WsArgs} {ws1 : List (BitVec 64)} {c cur : Nat} (hws : WsOK x ws1)
    (hdc : (x.st.decodeE cur).isSome) (hcur32 : cur < 2 ^ 32) (hc32 : c < 2 ^ 32)
    (hans : wscopedBW x.st c cur = some true) (r : BitVec 64) (hr : r.toNat = c) (i : Nat) :
    WsOK x (ws1.set i (r <<< 32 ||| BitVec.ofNat 64 cur)) := by
  obtain ⟨hlo, hhi⟩ := word_halves hc32 hcur32 r hr
  exact ⟨by rw [List.length_set]; exact hws.len, ConLecheX86.Hand.WscTab.WscOK.set hws.ok i
    (by rw [hlo]; exact hdc) (by rw [hlo, hhi]; exact hans)⟩

set_option maxHeartbeats 4000000 in
theorem r_out1 {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : WsArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (c cur : Nat) (ws1 : List (BitVec 64)) :
    (cuts n x R ra t).Region ((goCn (n + 1)).Outcome 0 x R ra t) (.out1 c cur ws1) := by
  xenter hk
  obtain ⟨⟨hsp, h12, h13, h14, h15, hdf, hkept, hbx, hbp, hinv, hE, hlimT, hws⟩, hans⟩ := hpre
  obtain ⟨hdc, hfvc, hcn, hW⟩ := id hinv
  obtain ⟨⟨⟨hok, hlim, hdec, hfv, hlen, hnw, hwl, hwok⟩, hlt⟩, hacc, hal⟩ := id hE
  obtain ⟨hr15, hr56, hw532, hr928, hwA, harea, hwT⟩ := id hacc
  rw [← h14] at hr56 hw532 hr928 hwT
  rw [← h15] at hr15
  obtain ⟨hrdf, hwrf⟩ := StackArea.guard (slack := 40) harea (by lia)
  have ersp : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ersp] at hrdf hwrf
  have hwT2 : WrOK (s.regs.r14.toBitVec + 37748736#64) 16777216 := hwT
  have hlen2 : ws1.length = 2097152 := hws.len
  obtain ⟨v, hv⟩ := Wscoped.viewE_of_dE hdc
  have hcur32 := (ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv).2.2.2.2
  have ho0 := slotAddr_off t.regs.r14.toBitVec cur
  have hsl := slotIx_lt cur
  unfold wscWords at hsl
  rw [← h14] at ho0
  simp only [ArmMem]
  rw [fm_front, ← h14]
  generalize slotAddr s.regs.r14.toBitVec cur = rc at ho0 ⊢
  generalize slotIx cur = j at ho0 hsl
  have hwrc : WrOK rc 8 := hwT2.within (by lia)
  xrun hk
  ·
    xend
    refine arm_ret s.regs.rsp.toBitVec ws1 true hsp (by lia) ?_ hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept
      hws.len hws.ok (hW.trans hans) rfl ?_
    · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [FRest, LiftCells] at hm
      rw [h14, h15] at hm
      xsep hm
  ·
    have hz : s.regs.rbp.toBitVec >>> 32 = 0#64 := by assumption
    have hc32 : c < 2 ^ 32 := by
      have h0 : s.regs.rbp.toBitVec.toNat >>> 32 = 0 := by rw [← BitVec.toNat_ushiftRight, hz]; rfl
      simp only [Nat.shiftRight_eq_div_pow] at h0
      have := s.regs.rbp.toBitVec.isLt
      lia
    have hf := out1_facts hws hdc hcur32 hc32 hans s.regs.rbp.toBitVec hbp j
    xend
    rw [ho0, show 8 * j / 8 = j by lia] at hm
    refine arm_ret s.regs.rsp.toBitVec (ws1.set j (s.regs.rbp.toBitVec <<< 32 ||| BitVec.ofNat 64 cur)) true
      hsp (by lia) ?_ hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept hf.len hf.ok (hW.trans hans) rfl ?_
    · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [FRest, LiftCells] at hm
      rw [h14, h15] at hm
      xsep hm

end ConLecheX86.F2.Prove.F5.Wscoped2
