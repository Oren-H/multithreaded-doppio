import ConLecheX86.F2.Prove.F1.Gap.PsIdGap

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU)
open ConLecheX86.Prove.F1.Swar (IsD val)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots)
open ConLecheX86.Hand.Prove.F1.PsId (code Digits)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

variable [XHost]

/-- The result's clause from the list as this call has it. -/
theorem Cur.good {y : IdA} {F : FarImg} {fs : Fars} {p : Nat} (h : Cur y F fs) (ha : Ans y.m y.r y.ids fs y.κ y.own (numOf y.a.L) p) : Good y true F fs p :=
  ⟨h.ok, h.base, h.len, fun _ => rfl, ha.stands, fun e => ⟨(h.op e).1.symm, (h.op e).2⟩, ha.own⟩

omit [XHost] in
/-- The home of a short key, as the text computes it. -/
theorem home_short {κ i : Nat} (hi : i < 10 ^ 19) (hκ : κ ≤ 3) :
    (((BitVec.ofNat 64 i + BitVec.ofNat 64 κ ^^^ (BitVec.ofNat 64 i + BitVec.ofNat 64 κ) >>> 32) * 11400714819323198485#64) >>> 32).toNat = hm (κ, i) := by
  unfold hm
  rw [ite_eq_left hi]
  unfold homeV farMul
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_xor, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by lia), Nat.mod_eq_of_lt (show κ < 2 ^ 64 by lia)]

/-- A give-up with the four registers on the stack. -/
theorem gone2 {y : IdA} {R : SepProp} {ra a : Int64} {t st : MachineData} {g : Bool} {F : FarImg} (ha : ConLecheX86.Prove.Exit.GiveUp a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hk : Kept t st) (hm : st.dmem ⊨ M2 y R ra t g F) : psIdC.Outcome 40 y R ra t ⟨st, a⟩ := by
  have hm1 := Satisfies.mono M2_M1 hm
  unfold M1 at hm1
  refine gone ha h14 h15 hdf hk (A := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 40 ∗ Core y t.regs.r14.toBitVec g F) (Satisfies.mono (Entails.of_eq (by ac_rfl)) hm1)

set_option maxHeartbeats 2000000 in
theorem r_inn {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (lng : Bool) (n : Nat) (F : FarImg) (fs : Fars) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.inn lng n F fs) := by
  xenter hk
  obtain ⟨⟨B, hsp, hC⟩, hkey, hkind⟩ := hpre
  obtain ⟨-, -, hS, h14⟩ := accs B
  obtain ⟨hκ, -⟩ := kind_cases B.args
  have hok := hC.ok
  have hcap := hok.cap
  obtain ⟨e, -, he28, hlen, -⟩ := hok.size
  have he : 2 ^ e ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) he28
  have hon := hok.on rfl y.κ (by lia) (by lia)
  have hrS := RdOK.of_wr hS
  rw [← h14] at hrS
  simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
  rw [← h14]
  unfold KindAt at hkind
  cases lng with
  | false =>
    obtain ⟨hv, hax⟩ := hkey
    have e8 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec) = BitVec.ofNat 64 (kindWord y + 0) := by
      rw [hkind]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
    have e3 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 3#32) = BitVec.ofNat 64 y.κ := by
      rw [hkind]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
    have eb : BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 8#32 = 0#32 := by
      rw [hkind]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
    xrun hk
    rw [e3]
    rcases hκ with h1 | h1 | h1
    all_goals
      rw [h1] at hon ⊢
      obtain ⟨hb1, hb2⟩ := hon
      rw [← h1] at hb1 hb2
      have hbn : (farAt fs y.κ).bound < 2 ^ 64 := by lia
      xrun hk
      ·
        have hlt : s.regs.rax.toBitVec.ult (F.bound y.κ) = true := by rw [h1]; assumption
        rw [hax, hb1, ult_num (by lia) hbn, decide_eq_true_eq] at hlt
        xcut (.out n F fs (numOf y.a.L))
        · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC.good (ans_near hok (by lia) (by lia) hlt), ?_⟩
          show s.regs.rax.toBitVec.toNat = _; rw [hax, BitVec.toNat_ofNat]; lia
        · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
          rw [← h14]
          xsep hm
      ·
        have hlt : s.regs.rax.toBitVec.ult (F.bound y.κ) = false := by rw [h1]; assumption
        rw [hax, hb1, ult_num (by lia) hbn, decide_eq_false_iff_not] at hlt
        xcut (.look n F fs 0)
        · refine ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨hv, hax⟩, ⟨e8, ?_, by show y.κ < _; lia⟩, Nat.le_of_not_lt hlt, .zero, ?_⟩
          · show _ = BitVec.ofNat 64 y.κ; rw [h1]
          · have hh := home_short (i := numOf y.a.L) (κ := y.κ) hv (by lia)
            unfold slotOf slotAt
            rw [Nat.add_zero, ← hh, hax, h1]
        · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
          rw [← h14]
          xsep hm
        · show 2 ^ 40 + (F.ws.length - 0) < 2 ^ 60
          lia
  | true =>
    obtain ⟨hn19, hdig, hval⟩ := hkey
    have hdi : s.regs.rdi.toBitVec = y.a.p := by rw [B.rdi]; exact B.args.1
    have e8 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec) = BitVec.ofNat 64 (kindWord y + 8) := by
      rw [hkind]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
    have e3 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 3#32) = BitVec.ofNat 64 y.κ := by
      rw [hkind]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
    have eb : (BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 8#32 == 0#32) = false := by
      rw [hkind]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
    have hL := B.args.2.1.2
    have hnl : n < 2 ^ 64 := Nat.lt_of_le_of_lt B.le hL
    have hsub : s.regs.rdx.toBitVec - s.regs.rdi.toBitVec = BitVec.ofNat 64 n := by rw [B.rdx, hdi]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hbig := long_big hdig hn19
    rw [← hval] at hbig
    xrun hk
    ·
      xend
      refine gone2 (g := true) (F := F) ConLecheX86.Prove.Exit.GiveUp.decline B.saved.2.2.2.2.1 B.saved.2.2.2.2.2 (by first | rfl | exact B.df) B.kept ?_
      simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14]
      xsep hm
    ·
      rename_i hlt
      rw [hsub, show (536870911#64) = BitVec.ofNat 64 536870911 from rfl, ult_num (by decide) hnl, decide_eq_false_iff_not] at hlt
      have e9 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec &&& 3#32) + (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec) * 8#64 + 4#64 =
          BitVec.ofNat 64 (y.κ + 4 + 8 * n) := by
        rw [e3, hsub]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
      rw [e9]
      xcut (.hash n F fs 0)
      · refine ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨hn19, hdig, hval⟩, ⟨e8, rfl, by show y.κ + 4 + 8 * n < _; lia⟩, ?_, by lia, ?_, ?_⟩
        · show (farAt fs y.κ).bound ≤ numOf y.a.L; lia
        · show s.regs.rdi.toBitVec = _; rw [hdi]
        · show (BitVec.ofNat 64 (y.κ + 4 + 8 * n)).toNat = _
          rw [BitVec.toNat_ofNat, List.take_zero]; exact Nat.mod_eq_of_lt (by lia)
      · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
        rw [← h14]
        xsep hm
      · show 2 ^ 59 + (n - 0) < 2 ^ 60
        lia

end ConLecheX86.F2.Prove.F1.Gap.PsId
