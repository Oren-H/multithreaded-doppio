import ConLecheX86.F2.Prove.F1.Gap.PsIdIn

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU)
open ConLecheX86.Prove.F1.Swar (IsD val)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots slots_getD slot_split slot_index slot_addr)
open ConLecheX86.Hand.Prove.F1.PsId (code Digits)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

variable [XHost]

/-- The table's facts at a point of the walk. -/
structure TabAt (y : IdA) (F : FarImg) (d e : Nat) : Prop where
  half : F.ws.length / 2 = 2 ^ e
  len : F.ws.length = 2 * 2 ^ e
  le : e ≤ 28
  mask : F.mask = BitVec.ofNat 64 (2 ^ e - 1)
  lt : slotOf y F d < 2 ^ e
  fits : 2 * slotOf y F d + 1 < F.ws.length
  /-- The walk has not been round. -/
  go : Way y F d → d < 2 ^ e

omit [XHost] in
theorem Cur.tab {y : IdA} {F : FarImg} {fs : Fars} (h : Cur y F fs) (d : Nat) : ∃ e, TabAt y F d e := by
  obtain ⟨e, n, he, hl, hm, hk, hr⟩ := h.ok.size
  have hh : F.ws.length / 2 = 2 ^ e := by omega
  have hq : slotOf y F d < 2 ^ e := by unfold slotOf; rw [hh]; exact slotAt_lt hk.tab.pos
  refine ⟨e, hh, hl, he, hm, hq, by omega, fun hp => ?_⟩
  unfold Way at hp
  rw [hh] at hp
  refine path_end hk.tab ?_ hp
  rw [hk.cnt]
  rcases hr with hr | ⟨rfl, rfl, -⟩
  · omega
  · decide

omit [XHost] in
/-- The next slot. -/
theorem slot_succ (y : IdA) (F : FarImg) (d : Nat) : (slotOf y F d + 1) % (F.ws.length / 2) = slotOf y F (d + 1) := by
  unfold slotOf slotAt
  rw [Nat.mod_add_mod, Nat.add_assoc]

omit [XHost] in
/-- One slot of another key more. -/
theorem Way.next {y : IdA} {F : FarImg} {d : Nat} (h : Way y F d) (hf : 2 * slotOf y F d + 1 < F.ws.length) (h0 : F.ws.getD (2 * slotOf y F d + 1) 0#64 ≠ 0#64)
    (hne : ∀ x, dec y.cs (F.ws.getD (2 * slotOf y F d) 0#64) (F.ws.getD (2 * slotOf y F d + 1) 0#64) = some x → x.1 ≠ (y.κ, numOf y.a.L)) : Way y F (d + 1) := by
  have hs : (slots (dec y.cs) F.ws).getD (slotOf y F d) none = _ := slots_getD hf
  cases hx : dec y.cs (F.ws.getD (2 * slotOf y F d) 0#64) (F.ws.getD (2 * slotOf y F d + 1) 0#64) with
  | none => exact absurd (dec_none.mp hx) h0
  | some x => exact h.succ (hs.trans hx) (hne x hx)

omit [XHost] in
/-- An entry's low half. -/
theorem low_eq {w : BitVec 64} {m : Nat} (hm : m < 2 ^ 32) : BitVec.setWidth 32 w = BitVec.setWidth 32 (BitVec.ofNat 64 m) ↔ w.toNat % 2 ^ 32 = m := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 2000000 in
theorem r_look {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (F : FarImg) (fs : Fars) (d : Nat) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.look n F fs d) := by
  xenter hk
  obtain ⟨⟨B, hsp, hC⟩, ⟨hv, hax⟩, ⟨e8, e9, e7⟩, hfar, hway, h10⟩ := hpre
  obtain ⟨-, -, hS, h14⟩ := accs B
  obtain ⟨hκ, -⟩ := kind_cases B.args
  have hok := hC.ok
  obtain ⟨e, hT⟩ := hC.tab d
  have he : 2 ^ e ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hT.le
  have hrS := RdOK.of_wr hS
  rw [← h14] at hrS
  have hq : s.regs.r10.toBitVec &&& F.mask = BitVec.ofNat 64 (slotOf y F d) := by
    apply BitVec.eq_of_toNat_eq
    rw [hT.mask, slot_index (by have := hT.le; omega), BitVec.toNat_ofNat, ← hT.half, h10]
    have := hT.lt; omega
  have hslot : F.base + BitVec.ofNat 64 (slotOf y F d) <<< 4 = F.base + BitVec.ofNat 64 (16 * slotOf y F d) := by
    rw [BitVec.add_comm, slot_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hT.lt; omega)]
  have hacc : WrOK F.base (16 * 2 ^ e) := by
    have := B.acc.2.2.2.1
    unfold FarImg.acc at this
    rw [← hC.len, hT.len] at this
    rw [show 16 * 2 ^ e = 8 * (2 * 2 ^ e) by omega, hC.base]; exact this
  have hwr := ConLecheX86.Hand.Prove.F1.Far.slot_wr hacc hT.lt (by omega)
  have hr0 : RdOK (F.base + BitVec.ofNat 64 (16 * slotOf y F d)) 8 := (RdOK.of_wr hwr).within (by simp)
  have hr1 : RdOK (F.base + BitVec.ofNat 64 (16 * slotOf y F d) + 8#64) 8 := (RdOK.of_wr hwr).within (by rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide)
  simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
  rw [← h14]
  xstep 5
  rw [hq, hslot, slot_split F.base hT.fits]
  have hent := hok.ent (slotOf y F d) hT.fits
  have hnext : (BitVec.ofNat 64 (slotOf y F d) + 1#64).toNat % (F.ws.length / 2) = slotOf y F (d + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← slot_succ]
    have := hT.lt; congr 1; omega
  rw [show lowWord y false n = y.κ from rfl] at e9
  xrun hk
  ·
    rename_i h0
    xcut (.none false n F fs d)
    · exact ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨e8, e9, e7⟩, hfar, hway, h0, rfl, hv, hax⟩
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits]
      xsep hm
    · show 1 < 2 ^ 40 + (F.ws.length - d); omega
  ·
    rename_i h0 hw
    xcut (.look n F fs (d + 1))
    · refine ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨hv, hax⟩, ⟨e8, e9, e7⟩, hfar, hway.next hT.fits (by simpa using h0) fun x hx => dec_short_ne hent hv (fun e _ => ne_of_beq_false hw ((low_eq (by omega)).mpr e |>.trans (by rw [e9]))) hx, hnext⟩
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits]
      xsep hm
    · show 2 ^ 40 + (F.ws.length - (d + 1)) < 2 ^ 40 + (F.ws.length - d)
      have := hT.go hway; have := hT.len; omega
  ·
    rename_i h0 hw hv0 _ _
    have h0 : F.ws.getD (2 * slotOf y F d + 1) 0#64 ≠ 0#64 := by simpa using h0
    have hlow : (F.ws.getD (2 * slotOf y F d + 1) 0#64).toNat % 2 ^ 32 = y.κ := (low_eq (by omega)).mp (hw.trans (by rw [e9]))
    have hd := dec_short (cs := y.cs) h0 hlow (by omega) (show (F.ws.getD (2 * slotOf y F d) 0#64).toNat = numOf y.a.L by rw [hv0, hax, BitVec.toNat_ofNat]; omega)
    xcut (.out n F fs ((F.ws.getD (2 * slotOf y F d + 1) 0#64).toNat / 2 ^ 32))
    · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC.good (ans_hit hok (by omega) (by omega) hT.fits hd), ?_⟩
      show (F.ws.getD (2 * slotOf y F d + 1) 0#64 >>> 32).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits]
      xsep hm
    · show 0 < 2 ^ 40 + (F.ws.length - d); omega
  ·
    rename_i h0 hw hv0
    xcut (.look n F fs (d + 1))
    · refine ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨hv, hax⟩, ⟨e8, e9, e7⟩, hfar, hway.next hT.fits (by simpa using h0) fun x hx => dec_short_ne hent hv (fun _ e => ne_of_beq_false hv0 (BitVec.eq_of_toNat_eq (by rw [e, hax, BitVec.toNat_ofNat]; omega))) hx, hnext⟩
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits]
      xsep hm
    · show 2 ^ 40 + (F.ws.length - (d + 1)) < 2 ^ 40 + (F.ws.length - d)
      have := hT.go hway; have := hT.len; omega

end ConLecheX86.F2.Prove.F1.Gap.PsId
