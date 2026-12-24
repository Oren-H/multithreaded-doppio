import ConLecheX86.F2.Prove.F7.LeafGuardBC
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.Kept.Ret
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

/-! ## Pure facts of the entry -/

/-- The slot of kind 12 of the key `e`. -/
abbrev slotJ (e : Nat) : Nat := kslot leafKind (slotOf (BitVec.ofNat 64 e))

/-- The area after the miss's put: the slot's key and generation are written, the upper half of its second word stays. -/
def wsP (x : GoArgs) : List (BitVec 64) :=
  wPut x.mws (slotJ x.e) (BitVec.ofNat 64 x.e) x.gen (wRes x.mws (slotJ x.e))

/-- The fv bit of a header word: bit 8 of the low half. -/
theorem bit8_set {w : BitVec 64} :
    (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ w.toNat.testBit 8 = false := by
  constructor
  · intro h
    have := congrArg (fun b : BitVec 32 => b.getLsbD 8) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at this
    have h256 : (256#32).getLsbD 8 = true := by decide
    rw [h256, Bool.and_true] at this
    simpa [BitVec.getLsbD] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases hi8 : i = 8
    · subst hi8; simp [BitVec.getLsbD, h]
    · have : (256#32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_two_pow]
        simp [Ne.symm hi8]
      rw [this, Bool.and_false]

theorem fld1_iff' {w : BitVec 64} {k : Nat} : (ConLecheX86.Prove.Store.fld w k 1 = 1) ↔ w.toNat.testBit k = true := by
  unfold ConLecheX86.Prove.Store.fld
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  constructor
  · intro h; simp [Nat.one_and_eq_mod_two, h]
  · intro h
    have := Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ k)
    rcases this with h0 | h1
    · simp [Nat.one_and_eq_mod_two, h0] at h
    · exact h1

/-- **The fv test at a live node's header**: the bit is clear iff the model's `hasFV` is false. -/
theorem fv_clear {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {ent : Entry}
    (hent : st.nodes[h]? = some ent) :
    (BitVec.setWidth 32 (hdrAt us h) &&& 256#32 = 0#32) ↔ st.hasFV h = false := by
  rw [bit8_set]
  have hfv := (har.node h ent hent).1.fv
  rw [fld1_iff'] at hfv
  have hh : st.hasFV h = ent.hdr.fv := by
    simp [Store.hasFV, Store.hdrD, Store.hdr?, hent]
  rw [hh]
  cases hb : (hdrAt us h).toNat.testBit 8 <;> cases hf : ent.hdr.fv <;> simp_all

/-- A slot of the area as three cells at an address `A` equal to the area's byte `16 j`. -/
theorem slot_cells (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = ((A ↦₆₄ wKey ws j) ∗ (((A + 8#64) ↦₃₂ wGen ws j) ∗ (((A + 12#64) ↦₃₂ wRes ws j) ∗
      ConLecheX86.Prove.F11.SlotRest a ws (16 * j)))) := by
  have := ConLecheX86.Prove.F11.slot_split a ws (J := 16 * j) (by lia) (by lia)
  rw [show 16 * j / 16 = j by lia] at this
  rw [this, hA]

/-- The three stores folded back: the area after `wPut`. -/
theorem slot_join' (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hA : A = a + BitVec.ofNat 64 (16 * j))
    (hj : 2 * j + 1 < ws.length) (key : BitVec 64) (g r : BitVec 32) :
    ((A ↦₆₄ key) ∗ (((A + 8#64) ↦₃₂ g) ∗ (((A + 12#64) ↦₃₂ r) ∗
      ConLecheX86.Prove.F11.SlotRest a ws (16 * j)))) = (a ↦₆₄* wPut ws j key g r) := by
  have := ConLecheX86.Prove.F11.slot_join a ws (J := 16 * j) (by lia) (by lia) key g r
  rw [show 16 * j / 16 = j by lia] at this
  rw [← this, hA]

/-! ## The facts and the memory at the cuts -/

variable [XHost]

/-- The registers at an arm (after the push of `rbx` and `movq %rdi, %rbx`; the state pointer `rbp` as at the
entry). -/
abbrev ArmRegs (x : GoArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbx.toBitVec.toNat = x.e ∧
    s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11 ∧ s.df = false ∧ Kept t s

/-- The facts of the call that every cut after the entry keeps. -/
abbrev Static (N : Nat) (x : GoArgs) (t : MachineData) : Prop :=
  (leafGoC N).args x t.noMem ∧ (leafGoC N).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.st.hasFV x.e = true

/-- The memory at an arm: the return cell, the saved `rbx`, the callee's return slot, the walk's cells with the
area `ws` and the block `b` (at the entry's `rbp`), the area below the slot, the frame. -/
def ArmMem (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (b : Blk) (ws : List (BitVec 64)) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
    (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec (t.regs.rsp.toBitVec - 16#64) ws b ∗ R)

/-- The facts of an fvar node `e = fvar i ty`. -/
abbrev FvarFacts (x : GoArgs) (i ty : Nat) : Prop :=
  x.st.viewE? x.e = some (.fvar i ty) ∧ ty < x.e ∧ (x.st.decodeE ty).isSome ∧
    u64At x.img.us (x.e + 2) = pack i ty ∧ i < 2 ^ 32

/-- A give-up of the walk: its end. -/
theorem go_end {N : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : (leafGoC N).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- A return of the walk with the block `b'` and the area `ws'`. -/
theorem go_ret {N : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b' : Blk)
    (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (h10 : st.regs.r10 = t.regs.r10)
    (h11 : st.regs.r11 = t.regs.r11) (hφ : GoPost x b' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec ws' b' ∗ R)) :
    (leafGoC N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.Prove.Kept.leaf_ret (P := (leafGoC N).post x t.noMem st.noMem) rfl hrsp hdf hsaved hkept
    ⟨h10, h11⟩ ?_
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right (b', ws') (SepProp.pure_intro hφ)

end ConLecheX86.F2.Prove.F7.IotaB.LeafB
