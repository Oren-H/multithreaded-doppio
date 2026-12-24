import ConLecheX86.F2.Prove.F1.Gap.PsIdLong

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU rd_at byte32_toNat off_toNat)
open ConLecheX86.Prove.F1.Swar (IsD val)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells)
open ConLecheX86.F2.Prove.F1.FarDigits (valFrom)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots slots_getD slot_split slot_index slot_addr)
open ConLecheX86.Hand.Prove.F1.PsId (code Digits)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

variable [XHost]

omit [XHost] in
/-- Equal bytes, equal words. -/
theorem byte_eq {A C : List (BitVec 8)} {i j : Nat} (hi : i < A.length) (hj : j < C.length) :
    wordOfBytes .W8 ((A.drop i).take 1) = wordOfBytes .W8 ((C.drop j).take 1) ↔ A[i] = C[j] := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [← ConLecheX86.Prove.F1.wob8_at hi, ← ConLecheX86.Prove.F1.wob8_at hj, h]
  · intro h
    rw [ConLecheX86.Prove.F1.take1_of_lt hi, ConLecheX86.Prove.F1.take1_of_lt hj, h]

omit [XHost] in
/-- One piece of the memory weakened. -/
theorem frame_in {m : DataMem} {P A B F Q : SepProp} (hab : A ⊢ B) (h1 : m ⊨ P) (e : P ⊢ A ∗ F) (h2 : B ∗ F ⊢ Q) : m ⊨ Q :=
  Satisfies.mono (entails_trans e (entails_trans (sepConj_mono_left hab) h2)) h1

set_option maxHeartbeats 2000000 in
theorem r_bytes {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (F : FarImg) (fs : Fars) (d j : Nat) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.bytes n F fs d j) := by
  xenter hk
  obtain ⟨B, hsp, hC, ⟨hn19, hdig, hval⟩, e9, e7, hfar, hway, h10, h11, hj, hax, ds, hds, htake, hlow, hcx⟩ := hpre
  obtain ⟨hstk, -, hS, h14⟩ := accs B
  obtain ⟨hκ, -⟩ := kind_cases B.args
  have hok := hC.ok
  obtain ⟨e, hT⟩ := hC.tab d
  have he : 2 ^ e ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hT.le
  have hn := hdig.1
  have hL := B.args.2.1.2
  have hdl := readAt_length hds
  obtain ⟨c, hc, hc1, hc2, G, hG⟩ := readAt_piece hds
  have hlt64 : c.2.length < 2 ^ 64 ∨ 2 ^ 64 ≤ c.2.length := Nat.lt_or_ge _ _
  have hr1 := rd_at (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.r8.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r9.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r10.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r11.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 (kindWord y + 8)) ∗ Core y t.regs.r14.toBitVec true F ∗ R)
    (a := y.a.p) (L := y.a.L) (addr := s.regs.rax.toBitVec) j .W8 (by simp only [Core]; xent) (by simp only [Width.bytes]; lia) hax
  have ho1 : RdOK s.regs.rax.toBitVec 1 := RdOK.within B.acc.1 (by rw [hax, off_toNat (by lia)]; lia)
  have hw0 : F.ws.getD (2 * slotOf y F d) 0#64 = c.1 + BitVec.ofNat 64 (F.ws.getD (2 * slotOf y F d) 0#64 - c.1).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hcx' : s.regs.rcx.toBitVec = c.1 + BitVec.ofNat 64 ((F.ws.getD (2 * slotOf y F d) 0#64 - c.1).toNat + j) := by
    rw [hcx, BitVec.ofNat_add, ← BitVec.add_assoc, ← hw0]
  have hr2 := rd_at (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.r8.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r9.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r10.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r11.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 (kindWord y + 8)) ∗ Core y t.regs.r14.toBitVec true F ∗ R)
    (a := c.1) (L := c.2) (addr := s.regs.rcx.toBitVec) ((F.ws.getD (2 * slotOf y F d) 0#64 - c.1).toNat + j) .W8 (by simp only [Core]; rw [hG]; xent) (by simp only [Width.bytes]; lia) hcx'
  have ho2 : RdOK s.regs.rcx.toBitVec 1 := by
    rw [hcx']; exact (B.acc.2.1 c hc).sub _ 1 (by lia)
  have hacc : WrOK F.base (16 * 2 ^ e) := by
    have := B.acc.2.2.2.1
    unfold FarImg.acc at this
    rw [← hC.len, hT.len] at this
    rw [show 16 * 2 ^ e = 8 * (2 * 2 ^ e) by lia, hC.base]; exact this
  have hwr := ConLecheX86.Hand.Prove.F1.Far.slot_wr hacc hT.lt (by lia)
  have ho3 : RdOK (s.regs.r11.toBitVec + 8#64) 8 := by rw [h11]; exact (RdOK.of_wr hwr).within (by rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide)
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hsp.symm
  have ho4 := (hstk 40 (by lia) (by lia)).1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec from hsp.symm] at ho4
  have hdj : ds[j]'(by lia) = c.2[(F.ws.getD (2 * slotOf y F d) 0#64 - c.1).toNat + j]'(by lia) := by
    simp only [hc2, List.getElem_take, List.getElem_drop]
  have hbyte := byte_eq (A := c.2) (C := y.a.L) (i := (F.ws.getD (2 * slotOf y F d) 0#64 - c.1).toNat + j) (j := j) (by lia) (by lia)
  rw [← hdj] at hbyte
  have hstep : ds[j]'(by lia) = y.a.L[j]'(by lia) → ds.take (j + 1) = y.a.L.take (j + 1) := fun h => by
    rw [List.take_add_one, List.take_add_one, htake, List.getElem?_eq_getElem (by lia), List.getElem?_eq_getElem (by lia), h]
  have hax' : s.regs.rax.toBitVec + 1#64 = y.a.p + BitVec.ofNat 64 (j + 1) := by
    rw [hax, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have hend : (s.regs.rax.toBitVec + 1#64 = s.regs.rdx.toBitVec) ↔ j + 1 = n := by
    rw [hax', B.rdx]
    constructor
    · intro h
      have := congrArg (fun a => (a - y.a.p).toNat) h
      simp only [off_toNat (p := y.a.p) (show j + 1 < 2 ^ 64 by lia), off_toNat (p := y.a.p) (show n < 2 ^ 64 by lia)] at this
      exact this
    · intro h; rw [h]
  have hlw : lowWord y true n = y.κ + 4 + 8 * n := rfl
  have h0 : F.ws.getD (2 * slotOf y F d + 1) 0#64 ≠ 0#64 := fun e => by rw [e] at hlow; have : (0#64).toNat = 0 := rfl; lia
  obtain ⟨hcan, -⟩ := canon_take hdig (by lia)
  have htl : (y.a.L.take n).length = n := by rw [List.length_take]; lia
  have hmeas : (F.ws.length - (d + 1)) * (n + 2) + (n + 2) = (F.ws.length - d) * (n + 2) := by
    rw [← Nat.succ_mul]; congr 1; have := hT.go hway; have := hT.len; lia
  xstep 3
  clear hr1 hr2
  simp only [Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
  rw [← h14, slot_split F.base hT.fits, ← h11, e40]
  xrun hk
  ·
    rename_i hb hne
    have hin : j + 1 ≠ n := fun e => ne_of_beq_false hne (hend.mpr e)
    xcut (.bytes n F fs d (j + 1))
    · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC, ⟨hn19, hdig, hval⟩, e9, e7, hfar, hway, h10, h11, by lia, hax', ds, hds, hstep (hbyte.mp hb), hlow, ?_⟩
      show s.regs.rcx.toBitVec + 1#64 = _
      rw [hcx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    · simp only [Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits, ← h11, e40]
      xsep hm
    · show 2 ^ 40 + (F.ws.length - d) * (n + 2) - 1 - (j + 1) < 2 ^ 40 + (F.ws.length - d) * (n + 2) - 1 - j; lia
  ·
    rename_i hb
    have hds' : ds ≠ y.a.L.take n := fun e => ne_of_beq_false hb (hbyte.mpr (by simp only [e, List.getElem_take]))
    have hway' := hway.next hT.fits h0 fun x hx => by
      rw [hval]
      exact dec_long_ne (hok.ent (slotOf y F d) hT.fits) (by lia) hcan (by rw [htl]; lia) (fun _ e => hds' (by rw [htl, hds] at e; exact Option.some.inj e)) hx
    xcut (.llook n F fs (d + 1))
    · refine ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, ?_, hC⟩, ⟨hn19, hdig, hval⟩, ⟨rfl, e9, e7⟩, hfar, hway', ?_⟩
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (s.regs.r10.toBitVec + 1#64).toNat % _ = _
        rw [BitVec.toNat_add, h10, BitVec.toNat_ofNat, ← slot_succ]
        have := hT.lt; congr 1; lia
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits, ← h11, e40]
      refine frame_in (F := ?f) (pointsTo64_memRegion s.regs.rsp.toBitVec (BitVec.ofNat 64 (kindWord y + 8))) hm ?e ?_
      case e => xent
      xent
    · show 2 ^ 40 + (F.ws.length - (d + 1)) * (n + 2) < 2 ^ 40 + (F.ws.length - d) * (n + 2) - 1 - j; lia
  ·
    rename_i hb he _ _
    have hin := hend.mp he
    have hds' : ds = y.a.L.take n := by
      have := hstep (hbyte.mp hb)
      rw [hin, List.take_of_length_le (by lia)] at this; exact this
    have hd := dec_long (cs := y.cs) (κ := y.κ) (ds := y.a.L.take n) h0 (by lia) (by rw [hlow, hlw, htl]) (by rw [htl, hds, hds'])
    have hd' : dec y.cs (F.ws.getD (2 * slotOf y F d) 0#64) (F.ws.getD (2 * slotOf y F d + 1) 0#64) = some ((y.κ, numOf y.a.L), (F.ws.getD (2 * slotOf y F d + 1) 0#64).toNat / 2 ^ 32) := by
      rw [hd, hval]; rfl
    xcut (.out n F fs ((F.ws.getD (2 * slotOf y F d + 1) 0#64).toNat / 2 ^ 32))
    · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, ?_, hC.good (ans_hit hok (by lia) (by lia) hT.fits hd'), ?_⟩
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (F.ws.getD (2 * slotOf y F d + 1) 0#64 >>> 32).toNat = _
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits, ← h11, e40]
      refine frame_in (F := ?f) (pointsTo64_memRegion s.regs.rsp.toBitVec (BitVec.ofNat 64 (kindWord y + 8))) hm ?e ?_
      case e => xent
      xent
    · show 0 < 2 ^ 40 + (F.ws.length - d) * (n + 2) - 1 - j
      lia

end ConLecheX86.F2.Prove.F1.Gap.PsId
