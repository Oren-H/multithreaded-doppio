import ConLecheX86.F2.Prove.F9.UcOut
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import X86WP.Heap.Pick
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 (SlotRest slot_split slot_join wGen_eq wRes_eq)
open ConLecheX86.Prove.F9.Lp (stamp_lo' stamp_hi')

namespace ConLecheX86.F2.Prove.F9.Uc.R2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

/-- `slot_addr5` with the sum in the order the text leaves it (`addq %rbx, %rcx`: the base first). -/
theorem slot_addr5c (A key : BitVec 64) (hw : A.toNat + 8 * aWords ≤ 2 ^ 64) :
    (A + 5242880#64) + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) =
      A + BitVec.ofNat 64 (16 * kslot ucKind (slotOf key)) := by
  rw [BitVec.add_comm (A + 5242880#64)]; exact slot_addr5 A key hw

/-! ## 1. The slot as the two cells the text writes -/

theorem ext_lo (w : BitVec 64) : w.extractLsb' 0 32 = w.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]

theorem ext_hi (w : BitVec 64) : w.extractLsb' 32 32 = (w >>> 32).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

theorem off_eq (a : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) : (a + BitVec.ofNat 64 J - a).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

theorem add8_12 (a : BitVec 64) {J : Nat} :
    a + BitVec.ofNat 64 J + 8#64 + 4#64 = a + BitVec.ofNat 64 J + 12#64 := by
  rw [BitVec.add_assoc]; rfl

/-- **The slot at byte `J` of the area as two cells**: the key (8 bytes at `+0`) and the stamp-and-result word
(8 bytes at `+8`), with `SlotRest` for the rest of the area. -/
theorem uslot_split (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h16 : J % 16 = 0)
    (hJ : J / 8 + 1 < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 J) ↦₆₄ wKey ws (J / 16)) ∗
      (((a + BitVec.ofNat 64 J + 8#64) ↦₆₄ ws.getD (J / 8 + 1) 0#64) ∗ SlotRest a ws J) := by
  have e2 : 2 * (J / 16) + 1 = J / 8 + 1 := by lia
  rw [slot_split a ws h16 hJ, pointsTo64_halves (a + BitVec.ofNat 64 J + 8#64) (ws.getD (J / 8 + 1) 0#64),
    add8_12, wGen_eq, wRes_eq, e2, ext_lo, ext_hi, sepConj_assoc]

theorem uslot_join (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h16 : J % 16 = 0)
    (hJ : J / 8 + 1 < ws.length) (key W : BitVec 64) :
    ((a + BitVec.ofNat 64 J) ↦₆₄ key) ∗
        (((a + BitVec.ofNat 64 J + 8#64) ↦₆₄ W) ∗ SlotRest a ws J) =
      (a ↦₆₄* wPut ws (J / 16) key (W.setWidth 32) ((W >>> 32).setWidth 32)) := by
  rw [pointsTo64_halves (a + BitVec.ofNat 64 J + 8#64) W, ext_lo, ext_hi, add8_12, sepConj_assoc,
    slot_join a ws h16 hJ key (W.setWidth 32) ((W >>> 32).setWidth 32)]

/-! ## 2. The memo bookkeeping of a put of kind 5 -/

theorem AOK.put {ans : Handle → Option Bool} {x : UArgs} {aws : List (BitVec 64)} (h : AOK ans x aws)
    {i : Nat} (hi : i < kSlots) {key : BitVec 64} {res : BitVec 32} (hp : UcP ans key res) :
    AOK ans x (wPut aws (kslot ucKind i) key x.gen res) := by
  obtain ⟨hl, hm, hs, hlv⟩ := h
  have hj : 2 * kslot ucKind i + 1 < aws.length := by
    rw [hl]; simp only [kslot, kSlots, aWords, kWords, ucKind] at *; lia
  refine ⟨by rw [length_wPut]; exact hl, memo_put hm hl (by decide) hi hp, stamps_put hs _ hj key res, ?_⟩
  intro j hj16 hjk
  exact LiveFrom.put_ne (hlv j hj16 hjk) hjk hi key x.gen res

variable [XHost]

/-! ## 3. The region -/

set_option maxHeartbeats 1000000 in
theorem r_mark_r12 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k) (ans : Handle → Option Bool) (x : UArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64))
    (h12 : ∀ s : MachineData, Fr1 x t s → s.regs.r12 = t.regs.r12) :
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.mark v aws) := by
  xenter hk
  obtain ⟨hfr, hent, hv, hans, hok⟩ := hpre
  have hr12 := h12 s hfr
  obtain ⟨hrs, hbx1, _, h131, h141, h151, hbp, hdf, hkept⟩ := id hfr
  obtain ⟨⟨h14, h15, hbx, h13, hdi, hmd, hwf, har, hve, hspec, hal0, hmok0, hst0, hlo, hA⟩,
    ⟨hrB, hrL, hrG, hwA, hsa⟩, hal16, hlim, hretT⟩ := id hent
  obtain ⟨hml, hmok, hmst, hlive⟩ := id hok
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h141]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h151]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 5242880#64 := by rw [hbx1]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrs.symm
  have hml' : aws.length = 2097152 := hml
  have hwA' : WrOK x.A (8 * aWords) := hwA
  have hsl : slotOf s.regs.rbp.toBitVec < kSlots := slotOf_lt _
  have hslt := slot_lt5 s.regs.rbp.toBitVec
  have hrd16 : RdOK s.regs.rsp.toBitVec 16 := by
    rw [← e1]; exact (hsa.guard (slack := 8) (by lia)).1
  have hrsp0 : RdOK s.regs.rsp.toBitVec 8 :=
    hrd16.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  have hrsp8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 :=
    hrd16.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
  simp only [Mem1, UcCells]
  rw [e1, e0, ← h14s, ← h15s]
  rw [← h14s] at hrL hrG
  rw [← h15s] at hrB
  xrun hk
  rw [hbxs, slot_addr5c x.A s.regs.rbp.toBitVec hA]
  have hJ16 : (16 * kslot ucKind (slotOf s.regs.rbp.toBitVec)) % 16 = 0 := by lia
  have hslt' : 2 * kslot ucKind (slotOf s.regs.rbp.toBitVec) + 1 < 2097152 := hslt
  have hJl : (16 * kslot ucKind (slotOf s.regs.rbp.toBitVec)) / 8 + 1 < aws.length := by
    rw [hml']; lia
  have hj : (16 * kslot ucKind (slotOf s.regs.rbp.toBitVec)) / 16 =
      kslot ucKind (slotOf s.regs.rbp.toBitVec) := by lia
  have hJ2 : 16 * kslot ucKind (slotOf s.regs.rbp.toBitVec) + 16 ≤ 16777216 := by lia
  have hA' : x.A.toNat + 16777216 ≤ 2 ^ 64 := hA
  rw [uslot_split x.A aws hJ16 hJl]
  have hAw : WrOK (x.A + BitVec.ofNat 64 (16 * kslot ucKind (slotOf s.regs.rbp.toBitVec))) 16 :=
    (show WrOK x.A 16777216 from hwA').within (by rw [off_eq _ (by lia)]; lia)
  have hAr : RdOK (x.A + BitVec.ofNat 64 (16 * kslot ucKind (slotOf s.regs.rbp.toBitVec))) 16 :=
    RdOK.of_wr hAw
  generalize hJg : 16 * kslot ucKind (slotOf s.regs.rbp.toBitVec) = J at hJ16 hJl hj hJ2 hAw hAr ⊢
  generalize hAg : x.A + BitVec.ofNat 64 J = A at hAw hAr ⊢
  xrun hk
  all_goals try (xnormt; exact hrsp8)
  all_goals try (xnormt; exact hrsp0)
  xend
  have hp : UcP ans s.regs.rbp.toBitVec
      (((4294967296#64 ||| BitVec.setWidth 64 x.gen) >>> 32).setWidth 32) := by
    show ans s.regs.rbp.toBitVec.toNat = some true
    rw [hbp]; exact hans
  have hok' : AOK ans x (wPut aws (J / 16) s.regs.rbp.toBitVec
      ((4294967296#64 ||| BitVec.setWidth 64 x.gen).setWidth 32)
      (((4294967296#64 ||| BitVec.setWidth 64 x.gen) >>> 32).setWidth 32)) := by
    rw [stamp_lo' x.gen, hj]
    exact AOK.put hok hsl hp
  have hm2 : m ⊨ Mem1 x R ra t (wPut aws (J / 16) s.regs.rbp.toBitVec
      ((4294967296#64 ||| BitVec.setWidth 64 x.gen).setWidth 32)
      (((4294967296#64 ||| BitVec.setWidth 64 x.gen) >>> 32).setWidth 32)) := by
    simp only [Mem1, UcCells]
    rw [e1, e0, ← h14s, ← h15s, ← uslot_join x.A aws hJ16 hJl s.regs.rbp.toBitVec
      (4294967296#64 ||| BitVec.setWidth 64 x.gen), hAg]
    xsep hm
  refine uc_ret1 (b := true) hlo8 ?_ ?_ ?_ ?_ hok' hans ?_ hm2
  · xnormt; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · xn hdf
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · xn hbx1
    · xnormt; try rfl
    · xn hr12
    · xn h131
    · xn h141
    · xn h151
  · refine ⟨?_, ?_, ?_, ?_⟩
    · xn hkept.1
    · xn hkept.2.1
    · xn hkept.2.2.1
    · xn hkept.2.2.2
  · xnormt; try rfl

/-- **The region of `uc_go__mark`**, with the `r12` fact read off the cut's `Fr1`. -/
theorem r_mark {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k) (ans : Handle → Option Bool) (x : UArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64)) :
    (cuts ans x R ra t).Region ((ucGoC ans).Outcome 0 x R ra t) (.mark v aws) :=
  r_mark_r12 hk ans x R ra t v aws (fun _ h => h.2.2.1)

end ConLecheX86.F2.Prove.F9.Uc.R2
