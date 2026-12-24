import ConLecheX86.F2.Prove.F1.Gap.PsIdCuts
import ConLecheX86.F2.Prove.F1.Gap.FarStep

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

/-- The access facts at the stack and the state block. -/
theorem accs {y : IdA} {t s : MachineData} {n : Nat} (B : Base y t s n) :
    (∀ k, k ≤ 40 → 8 ≤ k → RdOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 k) 8 ∧ WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 k) 8) ∧ RdOK t.regs.rsp.toBitVec 8 ∧
      WrOK t.regs.r14.toBitVec 4096 ∧ s.regs.r14.toBitVec = t.regs.r14.toBitVec := by
  obtain ⟨hr, hw⟩ := B.stk
  have h14 : s.regs.r14 = t.regs.r14 := B.saved.2.2.2.2.1
  refine ⟨fun k h1 h2 => ⟨hr.within ?_, hw.within ?_⟩, hr.within ?_, B.acc.2.2.1, by rw [h14]⟩
  · rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 k - (t.regs.rsp.toBitVec - BitVec.ofNat 64 40) = BitVec.ofNat 64 (40 - k) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia
  · rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 k - (t.regs.rsp.toBitVec - BitVec.ofNat 64 40) = BitVec.ofNat 64 (40 - k) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia
  · rw [show t.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 40) = BitVec.ofNat 64 40 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]; lia

/-- The clause of a return that leaves the list as it was. -/
theorem good_same {y : IdA} {p : Nat} (h : FarOK y.m y.r y.ids y.g y.cs y.F y.fs) (ha : Ans y.m y.r y.ids y.fs y.κ y.own (numOf y.a.L) p) : Good y y.g y.F y.fs p :=
  ⟨h, rfl, rfl, id, ha.stands, fun _ => ⟨rfl, rfl, rfl⟩, ha.own⟩

/-- The kind's word, as a literal. -/
theorem kind_cases {y : IdA} {t : MachineData} (h : psIdC.args y t.noMem) :
    (y.κ = 1 ∨ y.κ = 2 ∨ y.κ = 3) ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 (kindWord y) := ⟨by have := h.2.2.1; have := h.2.2.2.1; lia, h.2.2.2.2.1⟩

omit [XHost] in
theorem ult_num {v n : Nat} (hv : v < 2 ^ 64) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 n) = decide (v < n) := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hn]

/-- A return at the reading's end. -/
theorem back_same {y : IdA} {R : SepProp} {ra : Int64} {t st : MachineData} {n p : Nat} (B : Base y t st n)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hr : Regs4 t st) (hp : st.regs.rax.toBitVec.toNat = p)
    (ha : Ans y.m y.r y.ids y.fs y.κ y.own (numOf y.a.L) p)
    (hm : st.dmem ⊨ M1 y R ra t y.g y.F) : psIdC.Outcome 40 y R ra t ⟨st, ra⟩ :=
  back B hrsp hr hp (good_same B.args.2.2.2.2.2.1 ha) hm

omit [XHost] in
theorem gap_of {g : Bool} : (gapWord g = 0#32 → g = false) ∧ ((gapWord g == 0#32) = false → g = true) := by
  cases g <;> exact ⟨by decide, by decide⟩

set_option maxHeartbeats 2000000 in
theorem r_few {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.few n) := by
  xenter hk
  obtain ⟨B, hsp, h4, hv, hax⟩ := hpre
  obtain ⟨-, hrT, hS, h14⟩ := accs B
  obtain ⟨hκ, hw⟩ := kind_cases B.args
  have hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (kindWord y) := by rw [B.rsi]; exact hw
  have hok := B.args.2.2.2.2.2.1
  have hcap := hok.cap
  simp only [M1, Core, GCells, IdCells]
  rw [← h14, ← hsp]
  rw [← hsp] at hrT
  have hrS := RdOK.of_wr hS
  rw [← h14] at hrS
  have hsil : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 s.regs.rsi.toBitVec)) = BitVec.ofNat 64 y.κ := by
    rw [hsi]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
  have hall : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 (kindWord y) := by
    rw [hsi]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
  have hbit : (BitVec.setWidth 32 s.regs.rsi.toBitVec &&& 256#32 = 0#32) ↔ y.own = false := by
    rw [hsi]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
  xrun hk
  ·
    rename_i hg
    have hg := gap_of.1 hg
    rw [hg] at hok
    rw [hsil]
    rcases hκ with h1 | h1 | h1
    all_goals
      have hle := hok.le y.κ (by lia) (by lia)
      rw [h1] at hle ⊢
      simp [cntAt] at hle
      xrun hk
      ·
        rename_i hlt
        rw [hax, ult_num (by lia) (by lia), decide_eq_false_iff_not] at hlt
        xend
        refine back_same ⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩ (by show _ = _; rw [← hsp]) h4 ?_ (ans_turn hok (by lia) (by lia) (by rw [h1]; exact Nat.le_of_not_lt hlt)) ?_
        · show s.regs.rax.toBitVec.toNat = _; rw [hax, BitVec.toNat_ofNat]; lia
        · simp only [M1, Core, GCells, IdCells]
          rw [← h14, ← hsp]
          xsep hm
      ·
        rename_i hlt _ hb
        have ho : y.own = true := by
          cases h : y.own with
          | true => rfl
          | false => rw [hbit.mpr h] at hb; exact absurd hb (by decide)
        rw [hax, ult_num (by lia) (by lia), decide_eq_true_eq] at hlt
        rw [hall]
        xcut (.far false n)
        · exact ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, h4, ⟨hv, hax⟩, rfl, fun _ => ⟨ho, by rw [h1]; exact hlt⟩⟩
        · simp only [M1, Core, GCells, IdCells]
          rw [← h14, ← hsp]
          xsep hm
      ·
        rename_i hlt _ hb
        have ho := hbit.mp hb
        rw [hax, ult_num (by lia) (by lia), decide_eq_true_eq] at hlt
        xend
        refine back_same (p := cntAt y.ids y.κ) ⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩ (by show _ = _; rw [← hsp]) h4 ?_ ?_ ?_
        · rw [h1]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by lia))
        · rw [ho]; exact ans_turn_free hok (by lia) (by lia) (by rw [h1]; exact Nat.le_of_lt hlt)
        · simp only [M1, Core, GCells, IdCells]
          rw [← h14, ← hsp]
          xsep hm
  ·
    rename_i hg
    have hg := gap_of.2 hg
    rw [hsil]
    have hon := hok.on hg y.κ (by lia) (by lia)
    simp only [FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
    rcases hκ with h1 | h1 | h1
    all_goals
      rw [h1] at hon ⊢
      obtain ⟨hb1, hb2⟩ := hon
      rw [← h1] at hb1 hb2
      have hbn : (farAt y.fs y.κ).bound < 2 ^ 64 := by lia
      xrun hk
      ·
        have hlt : s.regs.rax.toBitVec.ult (y.F.bound y.κ) = true := by rw [h1]; assumption
        rw [hax, hb1, ult_num (by lia) hbn, decide_eq_true_eq] at hlt
        xend
        refine back_same ⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩ (by show _ = _; rw [← hsp]) h4 ?_ (ans_near (by rw [← hg]; exact hok) (by lia) (by lia) hlt) ?_
        · show s.regs.rax.toBitVec.toNat = _; rw [hax, BitVec.toNat_ofNat]; lia
        · simp only [M1, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
          rw [← h14, ← hsp]
          xsep hm
      ·
        rw [hall]
        xcut (.far false n)
        · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, h4, ⟨hv, hax⟩, rfl, fun h => ?_⟩
          rw [hg] at h; cases h
        · simp only [M1, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
          rw [← h14, ← hsp]
          xsep hm

omit [XHost] in
/-- Digits without a leading `0` are a number as JSON writes it. -/
theorem canon_take {x : LineArgs} {n : Nat} (h : Digits x n) (h2 : 1 ≤ n) :
    ConLecheX86.F2.Prove.F1.FarDigits.Canon (bytesU (x.L.take n)) ∧ (bytesU (x.L.take n)).length = n := by
  obtain ⟨hn, hd, h0⟩ := h
  have hl : (x.L.take n).length = n := by rw [List.length_take]; lia
  have hlen : (bytesU (x.L.take n)).length = n := (List.length_map _).trans hl
  refine ⟨⟨fun d hm => ?_, fun e => ?_, fun d r e hr => ?_⟩, hlen⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    rw [hl] at hi
    rw [List.getElem_take]
    exact hd i hi
  · rw [e] at hlen; simp at hlen; lia
  · have h1 : (bytesU (x.L.take n))[0]? = some d := by rw [e]; rfl
    unfold bytesU at h1
    rw [List.getElem?_map, List.getElem?_take_of_lt (by lia), List.getElem?_eq_getElem (by lia)] at h1
    have h1 := Option.some.inj h1
    have h3 := hd 0 (by lia)
    subst h1
    have h4 : (x.L[0]'(by lia)).toNat ≠ 48 := fun e => h0 (BitVec.eq_of_toNat_eq e)
    have h5 : 48 ≤ (x.L[0]'(by lia)).toNat := h3.1
    show 49 ≤ (x.L[0]'(by lia)).toNat
    lia

omit [XHost] in
/-- A number of 20 digits and more is `10 ^ 19` at least. -/
theorem long_big {x : LineArgs} {n : Nat} (h : Digits x n) (hn : 19 < n) : 10 ^ 19 ≤ val x.L n := by
  obtain ⟨hc, hl⟩ := canon_take h (by lia)
  refine long_ge (ds := x.L.take n) hc ?_
  rw [List.length_take]; have := h.1; lia

/-- **`ps_id__long`**: a number of 20 digits and more lies above every counter. -/
theorem r_many {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.many n) := by
  xenter hk
  obtain ⟨B, hsp, h4, hn19, hdig, hval⟩ := hpre
  obtain ⟨-, hrT, hS, h14⟩ := accs B
  obtain ⟨hκ, hw⟩ := kind_cases B.args
  have hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (kindWord y) := by rw [B.rsi]; exact hw
  have hok := B.args.2.2.2.2.2.1
  have hcap := hok.cap
  simp only [M1, Core, GCells, IdCells]
  rw [← h14, ← hsp]
  rw [← hsp] at hrT
  have hrS := RdOK.of_wr hS
  rw [← h14] at hrS
  have hor : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec ||| 8#32) = BitVec.ofNat 64 (kindWord y + 8) := by
    rw [hsi]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
  have hthree : BitVec.setWidth 64 ((BitVec.setWidth 32 s.regs.rsi.toBitVec ||| 8#32) &&& 3#32) = BitVec.ofNat 64 y.κ := by
    rw [hsi]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
  have hbit : (BitVec.setWidth 32 s.regs.rsi.toBitVec &&& 256#32 = 0#32) ↔ y.own = false := by
    rw [hsi]; unfold kindWord; rcases hκ with h | h | h <;> cases y.own <;> rw [h] <;> decide
  have hbig := long_big hdig hn19
  rw [← hval] at hbig
  xrun hk
  ·
    rename_i hg
    have hg := gap_of.2 hg
    try rw [hor]
    xcut (.far true n)
    · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, h4, ⟨hn19, hdig, hval⟩, rfl, fun h => ?_⟩
      rw [hg] at h; cases h
    · simp only [M1, Core, GCells, IdCells]
      rw [← h14, ← hsp]
      xsep hm
  ·
    rename_i hg _ hb
    have ho : y.own = true := by
      cases h : y.own with
      | true => rfl
      | false => rw [hbit.mpr h] at hb; exact absurd hb (by decide)
    try rw [hor]
    xcut (.far true n)
    · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, h4, ⟨hn19, hdig, hval⟩, rfl, fun h => ⟨ho, ?_⟩⟩
      have := hok.le y.κ (by lia) (by lia)
      lia
    · simp only [M1, Core, GCells, IdCells]
      rw [← h14, ← hsp]
      xsep hm
  ·
    rename_i hg _ hb _
    have ho : y.own = false := hbit.mp hb
    have hg := gap_of.1 hg
    rw [hg] at hok
    rw [hthree]
    rcases hκ with h1 | h1 | h1
    all_goals
      have hle := hok.le y.κ (by lia) (by lia)
      rw [h1] at hle ⊢
      simp [cntAt] at hle
      xrun hk
      xend
      refine back_same (p := cntAt y.ids y.κ) ⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩ (by show _ = _; rw [← hsp]) h4 ?_ ?_ ?_
      · rw [h1]; exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by lia))
      · rw [ho]; exact ans_turn_free hok (by lia) (by lia) (by rw [h1]; simp [cntAt]; lia)
      · simp only [M1, Core, GCells, IdCells]
        rw [← h14, ← hsp]
        xsep hm

end ConLecheX86.F2.Prove.F1.Gap.PsId
