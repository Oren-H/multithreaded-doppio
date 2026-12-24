import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.Walk.LbrApp
import ConLecheX86.F2.Prove.Walk.GoMAppLem
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86.F2.Prove.Walk.GoMOut
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-- **The end of a visit that writes its slot itself**: the frame popped, the slot of the visit holds the key, the generation and the result. -/
theorem put_end {V : Tables2} {dm dd : Nat} {x : GoMArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hargs : (goMC V dm true dd).args x t.noMem) (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd) (c : St V) {r : Nat} (res : BitVec 32)
    (hres : res.toNat = r) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hax : st.regs.rax.toBitVec.toNat = r)
    (hrun : Run x t.noMem r c.st) (hc : StOK x t.regs.r14.toBitVec c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24)) ∗
      (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.put x t c res) ∗ R))) :
    Post V dm dd x R ra t ⟨st, ra⟩ := by
  refine go_ret (v := ra.toBitVec) hdd (St.put x t c res) hrsp hdf hsaved hkept ?_ ?_ ?_
  · show Run x t st.regs.rax.toBitVec.toNat c.st
    rw [hax]; exact hrun
  · exact StOK.put (t := t.noMem) hc hargs hrun hres
  · exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left (fold3 h24 hdd))) hm

/-! ## The reads behind the younger child -/

omit [XHost] in
/-- `4(%r15,%rcx,4)`: the two units behind the one that `rcx` names. -/
theorem rd_two_next {P F : SepProp} {a C : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (hb : C.toNat + 1 + 1 < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) (a + C * 4#64 + 4#64) .W64 (u64At us (C.toNat + 1)) :=
  MemRd.of_words32_ix_u64U (c := 4) rfl (IxForm.intro a C 4 4) rfl rfl h hb

theorem acc_two_next {a C : BitVec 64} {n : Nat} (h : RdOK a (4 * n)) (hn : n ≤ 2 ^ 32) (hb : C.toNat + 1 + 1 < n) :
    RdOK (a + C * 4#64 + 4#64) 8 :=
  RdOK.within h (by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia)

omit [XHost] in
/-- Three units before the one that `rcx` names. -/
theorem back_addr {C : BitVec 64} {y : Nat} (hC : C.toNat = y + 3) (hy : y < 2 ^ 32) :
    C * 4#64 + -12#64 = BitVec.ofNat 64 (4 * y) := by
  apply BitVec.eq_of_toNat_eq
  have e : (-12#64 : BitVec 64).toNat = 18446744073709551604 := by decide
  rw [BitVec.toNat_add, e, BitVec.toNat_mul, hC]
  simp only [BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- `-12(%r15,%rcx,4)`: the first byte of the unit three before the one that `rcx` names. -/
theorem rd_tag_back {P F : SepProp} {a C d : BitVec 64} {us : List (BitVec 32)} {y : Nat} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (hC : C.toNat = y + 3) (hb : y < us.length) (hu : us.length ≤ 2 ^ 32) (hd : d = -12#64) :
    X86WP.MemRd (SepProp.Satisfies P) (a + C * 4#64 + d) .W8 (BitVec.setWidth 8 (us.getD y 0#32)) := by
  subst hd
  rw [BitVec.add_assoc, back_addr hC (Nat.lt_of_lt_of_le hb hu)]
  exact MemRd.of_words32_unit_lowU (w := .W8) h (by decide) hb

theorem acc_tag_back {a C d : BitVec 64} {n y : Nat} (h : RdOK a (4 * n)) (hC : C.toNat = y + 3) (hb : y < n) (hn : n ≤ 2 ^ 32) (hd : d = -12#64) :
    RdOK (a + C * 4#64 + d) 1 :=
  RdOK.within h (by
    subst hd; rw [BitVec.add_assoc, back_addr hC (Nat.lt_of_lt_of_le hb hn), X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_ofNat]; lia)

omit [XHost] in
/-- `0(%r15,%rcx,4)`: the first byte of the unit that `rcx` names. -/
theorem rd_tag_at {P F : SepProp} {a C : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (hb : C.toNat < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) (a + C * 4#64 + 0#64) .W8 (BitVec.setWidth 8 (us.getD C.toNat 0#32)) := by
  rw [BitVec.add_zero]
  exact MemRd.of_words32_ix0_lowU (w := .W8) rfl (Ix0Form.intro a C 4) h (by decide) hb

theorem acc_tag_at {a C : BitVec 64} {n : Nat} (h : RdOK a (4 * n)) (hb : C.toNat < n) (hn : n ≤ 2 ^ 32) :
    RdOK (a + C * 4#64 + 0#64) 1 :=
  RdOK.within h (by
    rw [BitVec.add_zero, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia)

omit [XHost] in
theorem rd_unit_at {P F : SepProp} {a C : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (hb : C.toNat < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) (a + C * 4#64 + 0#64) .W32 (us.getD C.toNat 0#32) := by
  rw [BitVec.add_zero]
  exact MemRd.of_words32_ix0 rfl (Ix0Form.intro a C 4) h hb

theorem acc_unit_at {a C : BitVec 64} {n : Nat} (h : RdOK a (4 * n)) (hb : C.toNat < n) (hn : n ≤ 2 ^ 32) :
    RdOK (a + C * 4#64 + 0#64) 4 :=
  RdOK.within h (by
    rw [BitVec.add_zero, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia)

end ConLecheX86.F2.Prove.Walk.GoM
