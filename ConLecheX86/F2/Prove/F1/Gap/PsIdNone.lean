import ConLecheX86.F2.Prove.F1.Gap.PsIdLook

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU)
open ConLecheX86.Prove.F1.Swar (IsD val)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots slots_getD slot_split slot_fold set2_length)
open ConLecheX86.Hand.Prove.F1.PsId (code Digits)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

variable [XHost]

/-- The entry's first word: the value, or the address of the digits. -/
def FirstWord (y : IdA) (lng : Bool) (n : Nat) (w : BitVec 64) : Prop :=
  if lng then 19 < n ∧ Digits y.a n ∧ numOf y.a.L = val y.a.L n ∧ w = y.a.p else numOf y.a.L < 10 ^ 19 ∧ w = BitVec.ofNat 64 (numOf y.a.L)

omit [XHost] in
/-- The new entry's second word. -/
theorem word_eq {b : BitVec 64} {p l : Nat} (hb : b.toNat = p) (hp : p < 2 ^ 32) (hl : l < 2 ^ 32) :
    (b <<< 32 ||| BitVec.ofNat 64 l).toNat = p * 2 ^ 32 + l := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hb, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show p * 2 ^ 32 < 2 ^ 64 by omega), Nat.mul_comm p, ← Nat.two_pow_add_eq_or_of_lt hl]

/-- What the new entry says, and that it is a lawful one. -/
theorem new_entry {y : IdA} {t : MachineData} (hargs : psIdC.args y t.noMem) {lng : Bool} {n : Nat} {w v : BitVec 64} {p : Nat} (hn : n ≤ y.a.L.length) (hf : FirstWord y lng n w)
    (hv : v.toNat = p * 2 ^ 32 + lowWord y lng n) (hl : lowWord y lng n < 2 ^ 32) :
    dec y.cs w v = some ((y.κ, numOf y.a.L), p) ∧ EntOK y.cs w v := by
  have h1 := hargs.2.2.1
  have h3 := hargs.2.2.2.1
  have hp : v.toNat / 2 ^ 32 = p := by omega
  have hm : v.toNat % 2 ^ 32 = lowWord y lng n := by omega
  cases lng with
  | false =>
    obtain ⟨hi, rfl⟩ := hf
    have hlw : lowWord y false n = y.κ := rfl
    rw [hlw] at hm hv
    have h0 : v ≠ 0#64 := fun e => by rw [e] at hv; have : (0#64).toNat = 0 := rfl; omega
    have ha : (BitVec.ofNat 64 (numOf y.a.L)).toNat = numOf y.a.L := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨by rw [dec_short h0 hm (by omega) ha, hp], fun _ => .inl ⟨by omega, by omega, by rw [ha]; exact hi⟩⟩
  | true =>
    obtain ⟨hn19, hdig, hval, rfl⟩ := hf
    have hlw : lowWord y true n = y.κ + 4 + 8 * n := rfl
    rw [hlw] at hm hv
    have h0 : v ≠ 0#64 := fun e => by rw [e] at hv; have : (0#64).toNat = 0 := rfl; omega
    have hlen : (y.a.L.take n).length = n := by rw [List.length_take]; omega
    have hr := hargs.2.2.2.2.2.2.2 n hn
    obtain ⟨hc, -⟩ := canon_take hdig (by omega)
    have hd := dec_long (cs := y.cs) (a := y.a.p) (b := v) (κ := y.κ) (ds := y.a.L.take n) h0 (by omega) (by rw [hlen]; exact hm) (by rw [hlen]; exact hr)
    refine ⟨by rw [hd, hp, hval]; rfl, fun _ => .inr ⟨by omega, by omega, y.a.L.take n, ?_, hc, by omega⟩⟩
    rw [hm, show (y.κ + 4 + 8 * n) / 8 = n by omega]; exact hr

set_option maxHeartbeats 4000000 in
theorem r_none {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (lng : Bool) (n : Nat) (F : FarImg) (fs : Fars) (d : Nat) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.none lng n F fs d) := by
  xenter hk
  obtain ⟨⟨B, hsp, hC⟩, ⟨e8, e9, e7⟩, hfar, hway, h0, h11, hfw⟩ := hpre
  have hfw : FirstWord y lng n s.regs.rax.toBitVec := hfw
  obtain ⟨-, -, hS, h14⟩ := accs B
  obtain ⟨hκ, -⟩ := kind_cases B.args
  have hok := hC.ok
  have hcap := hok.cap
  obtain ⟨e, hT⟩ := hC.tab d
  have he : 2 ^ e ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hT.le
  have hrS := RdOK.of_wr hS
  rw [← h14] at hrS hS
  have hacc : WrOK F.base (16 * 2 ^ e) := by
    have := B.acc.2.2.2.1
    unfold FarImg.acc at this
    rw [← hC.len, hT.len] at this
    rw [show 16 * 2 ^ e = 8 * (2 * 2 ^ e) by omega, hC.base]; exact this
  have hwr := ConLecheX86.Hand.Prove.F1.Far.slot_wr hacc hT.lt (by omega)
  have hw0 : WrOK (F.base + BitVec.ofNat 64 (16 * slotOf y F d)) 8 := hwr.within (by simp)
  have hw1 : WrOK (F.base + BitVec.ofNat 64 (16 * slotOf y F d) + 8#64) 8 := hwr.within (by rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide)
  have hslot : (slots (dec y.cs) F.ws).getD (slotAt hm (2 ^ e) (y.κ, numOf y.a.L) d) none = none := by
    have := slots_getD (dec := dec y.cs) hT.fits
    unfold slotOf at this h0
    rw [hT.half] at this h0
    rw [this]; exact dec_none.mpr h0
  have hpath : Path hm (2 ^ e) (slots (dec y.cs) F.ws) (y.κ, numOf y.a.L) d := by
    have := hway; unfold Way at this; rw [hT.half] at this; exact this
  have hplace := free_word hok (κ := y.κ) (by omega) (by omega)
  have hon := (hok.on rfl y.κ (by omega) (by omega)).2
  have e3 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 3#32) = BitVec.ofNat 64 y.κ := by
    rw [e8]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> cases lng <;> rw [h] <;> decide
  have hbit : (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 256#32 = 0#32) ↔ y.own = false := by
    rw [e8]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> cases lng <;> rw [h] <;> decide
  simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
  rw [← h14, slot_split F.base hT.fits, ← h11]
  rw [← h11] at hw0 hw1
  xstep 3
  rw [e3]
  rcases hκ with h1 | h1 | h1
  all_goals
    rw [h1]
    xrun hk
    ·
      xend
      refine gone2 (g := true) (F := { F with room := F.room - 1#64 }) ConLecheX86.Prove.Exit.GiveUp.decline B.saved.2.2.2.2.1 B.saved.2.2.2.2.2 (by first | rfl | exact B.df) B.kept ?_
      · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
        rw [← h14, slot_split F.base hT.fits, ← h11]
        xsep hm
    ·
      have ho := hbit.mp (by assumption)
      xcut (.out n F fs ((farAt fs y.κ).bound + (farAt fs y.κ).seen.length))
      · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC.good (ans_free hok (by omega) (by omega) hfar hT.len hpath hslot (fun h => by rw [ho] at h; cases h)), ?_⟩
        rw [← hplace, BitVec.add_comm, h1]; rfl
      · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
        rw [← h14, slot_split F.base hT.fits, ← h11]
        xsep hm
    ·
      have hlt : (F.bound y.κ + F.count y.κ).ult (BitVec.ofNat 64 y.ids.cap) = false := by rw [BitVec.add_comm, h1]; assumption
      rw [BitVec.ult_eq_decide, hplace, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hlt
      xcut (.out n F fs ((farAt fs y.κ).bound + (farAt fs y.κ).seen.length))
      · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC.good (ans_free hok (by omega) (by omega) hfar hT.len hpath hslot (fun _ => by omega)), ?_⟩
        rw [← hplace, BitVec.add_comm, h1]; rfl
      · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
        rw [← h14, slot_split F.base hT.fits, ← h11]
        xsep hm
    ·
      have hlt : (F.bound y.κ + F.count y.κ).ult (BitVec.ofNat 64 y.ids.cap) = true := by rw [BitVec.add_comm, h1]; assumption
      rw [BitVec.ult_eq_decide, hplace, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      have hroom : F.room ≠ 0#64 := by
        have hr : F.room.ult 1#64 = false := by assumption
        intro e; rw [e] at hr; exact absurd hr (by decide)
      have ho : y.own = true := by
        have hb : (BitVec.setWidth 32 s.regs.r8.toBitVec &&& 256#32 == 0#32) = false := by assumption
        cases h : y.own with
        | true => rfl
        | false => rw [hbit.mpr h] at hb; exact absurd hb (by decide)
      have hwd := word_eq hplace (l := lowWord y lng n) (by omega) e7
      obtain ⟨hd, hent⟩ := new_entry B.args B.le hfw hwd e7
      obtain ⟨hok', hans⟩ := ans_put (own := y.own) hok (by omega) (by omega) hfar hT.len hpath hslot (by omega) hroom hd hent
      have hsl : slotAt hm (2 ^ e) (y.κ, numOf y.a.L) d = slotOf y F d := by unfold slotOf; rw [hT.half]
      rw [hsl] at hok'
      xcut (.out n (F.put y.κ (slotOf y F d) s.regs.rax.toBitVec ((F.bound y.κ + F.count y.κ) <<< 32 ||| BitVec.ofNat 64 (lowWord y lng n))) (seeFar fs y.κ (numOf y.a.L))
        ((farAt fs y.κ).bound + (farAt fs y.κ).seen.length))
      · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, ⟨hok', hC.base, (set2_length _ _).trans hC.len, fun _ => rfl, hans.stands, (fun h => by rw [ho] at h; cases h), hans.own⟩, ?_⟩
        rw [← hplace, BitVec.add_comm, h1]; rfl
      · rw [BitVec.add_comm (F.bound y.κ), ← e9]
        simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words, ConLecheX86.Hand.Prove.F1.Far.FarImg.put, ConLecheX86.Hand.Prove.F1.Far.FarImg.bound,
          ConLecheX86.Hand.Prove.F1.Far.FarImg.count, h1, reduceIte, Nat.reduceEqDiff]
        rw [← h14, ← slot_fold F.base _ _ hT.fits, ← h11]
        xsep hm

end ConLecheX86.F2.Prove.F1.Gap.PsId
