import ConLecheX86.Prove.F9.PinsC.SubstAllLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.Prove.F9.PinsC.SCA

open ConLecheX86.Prove.F9.PinsC

variable [XHost]

omit [XHost] in
theorem subk_add {T : BitVec 64} {a k b : Nat} (h : b + k = a) (ha : a < 2 ^ 64) :
    T - BitVec.ofNat 64 a + BitVec.ofNat 64 k = T - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The 56 bytes below `T`: the 24-byte frame (8, 8, 4, 4), the four pushed words, the area below. -/
theorem stack56 {lo T : BitVec 64} (h : lo.toNat + 56 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) =
      memRegion (T - 56#64) 8 ∗ memRegion (T - 48#64) 8 ∗ memRegion (T - 40#64) 4 ∗ memRegion (T - 36#64) 4 ∗
      memRegion (T - 32#64) 8 ∗ memRegion (T - 24#64) 8 ∗ memRegion (T - 16#64) 8 ∗ memRegion (T - 8#64) 8 ∗
      memRegion lo ((T - 56#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e56 : (T - 56#64).toNat = T.toNat - 56 := toNat_subk (a := 56) (by omega)
  rw [memRegion_split_below (n := 56) h, e56]
  have s1 : memRegion (T - 56#64) 56 = memRegion (T - 56#64) 8 ∗ memRegion (T - 56#64 + BitVec.ofNat 64 8) 48 :=
    memRegion_split _ 8 48 (by omega)
  have s2 : memRegion (T - 48#64) 48 = memRegion (T - 48#64) 8 ∗ memRegion (T - 48#64 + BitVec.ofNat 64 8) 40 :=
    memRegion_split _ 8 40 (by omega)
  have s3 : memRegion (T - 40#64) 40 = memRegion (T - 40#64) 4 ∗ memRegion (T - 40#64 + BitVec.ofNat 64 4) 36 :=
    memRegion_split _ 4 36 (by omega)
  have s4 : memRegion (T - 36#64) 36 = memRegion (T - 36#64) 4 ∗ memRegion (T - 36#64 + BitVec.ofNat 64 4) 32 :=
    memRegion_split _ 4 32 (by omega)
  have s5 : memRegion (T - 32#64) 32 = memRegion (T - 32#64) 8 ∗ memRegion (T - 32#64 + BitVec.ofNat 64 8) 24 :=
    memRegion_split _ 8 24 (by omega)
  have s6 : memRegion (T - 24#64) 24 = memRegion (T - 24#64) 8 ∗ memRegion (T - 24#64 + BitVec.ofNat 64 8) 16 :=
    memRegion_split _ 8 16 (by omega)
  have s7 : memRegion (T - 16#64) 16 = memRegion (T - 16#64) 8 ∗ memRegion (T - 16#64 + BitVec.ofNat 64 8) 8 :=
    memRegion_split _ 8 8 (by omega)
  rw [subk_add (a := 56) (k := 8) (b := 48) rfl (by decide)] at s1
  rw [subk_add (a := 48) (k := 8) (b := 40) rfl (by decide)] at s2
  rw [subk_add (a := 40) (k := 4) (b := 36) rfl (by decide)] at s3
  rw [subk_add (a := 36) (k := 4) (b := 32) rfl (by decide)] at s4
  rw [subk_add (a := 32) (k := 8) (b := 24) rfl (by decide)] at s5
  rw [subk_add (a := 24) (k := 8) (b := 16) rfl (by decide)] at s6
  rw [subk_add (a := 16) (k := 8) (b := 8) rfl (by decide)] at s7
  rw [s1, s2, s3, s4, s5, s6, s7]
  simp only [sepConj_assoc]

omit [XHost] in
/-- A field of a literal state, read without comparing the literal with the state it came from (the kernel's
same-head shortcut compares the two states field by field and unfolds the arithmetic of the changed ones). -/
theorem lit_r14 {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a15 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.r14 = v := h

omit [XHost] in
theorem lit_r15 {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a16 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.r15 = v := h

omit [XHost] in
theorem lit_rsp {v : BitVec 64} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64}
    {z st df dm} (h : a7.toBitVec = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.rsp.toBitVec = v := h

omit [XHost] in
theorem lit_saved {t : MachineData} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64}
    {z st df dm} (h2 : a2 = t.regs.rbx) (h8 : a8 = t.regs.rbp) (h13 : a13 = t.regs.r12)
    (h14 : a14 = t.regs.r13) (h15 : a15 = t.regs.r14) (h16 : a16 = t.regs.r15) :
    Kraken.X64.SysV.SavedRegs t
      (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm) :=
  ⟨h2, h8, h13, h14, h15, h16⟩

end ConLecheX86.Prove.F9.PinsC.SCA
