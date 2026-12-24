import ConLecheX86.F2.Prove.F7.LeafGo
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

/-- The facts of the call that every cut after the entry keeps. -/
abbrev Static (N : Nat) (x : GoArgs) (t : MachineData) : Prop :=
  (leafMarkC N).args x t.noMem ∧ (leafMarkC N).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.st.hasFV x.e = true

/-- A give-up of the walk: its end. -/
theorem go_end {N : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : (leafMarkC N).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- A return of the walk with the block `b'` and the area `ws'`. -/
theorem go_ret {N : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b' : Blk)
    (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (h10 : st.regs.r10 = t.regs.r10)
    (h11 : st.regs.r11 = t.regs.r11) (hφ : GoPost x b' ws') (h8 : st.regs.r8.toBitVec.toNat = b'.c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec ws' b' ∗ R)) :
    (leafMarkC N).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.Prove.Kept.leaf_ret (P := (leafMarkC N).post x t.noMem st.noMem) rfl hrsp hdf hsaved hkept
    ⟨h10, h11⟩ ?_
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right (b', ws') (SepProp.pure_intro ⟨hφ, h8⟩)

/-! ## The cut table -/

inductive Cut3
  | entry
  | enter
  | two (f a : Nat)
  | lt (ty w b : Nat)
  | fvar (i ty : Nat)
  | scan (i ty j : Nat)
  /-- the last child of an fvar or a projection: `e`'s leaves are `L0` and the child's; `L0` is done in the block `b1` -/
  | type (c : Nat) (L0 : List Handle) (b1 : Blk)
  | out (b' : Blk) (ws' : List (BitVec 64))

/-- The byte offset of `e`'s slot without the kind's offset (`rcx` at `leaf_mark__enter`; the area's base is in `r10`). -/
abbrev slotO (x : GoArgs) : BitVec 64 := BitVec.ofNat 64 (16 * ConLecheX86.Prove.Walk.slotOf (BitVec.ofNat 64 x.e))

/-- `Static` without the stack guard's fact: what holds at `leaf_mark__enter`, whose first step is the guard. -/
abbrev Static0 (N : Nat) (x : GoArgs) (t : MachineData) : Prop :=
  (leafMarkC N).args x t.noMem ∧ (leafMarkC N).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.st.hasFV x.e = true

def cuts3 (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut3 where
  lab
    | .entry => "leaf_mark" | .enter => "leaf_mark__enter" | .two _ _ => "leaf_mark__two" | .lt _ _ _ => "leaf_mark__let"
    | .fvar _ _ => "leaf_mark__fvar" | .scan _ _ _ => "leaf_mark__scan"
    | .type _ _ _ => "leaf_mark__type" | .out _ _ => "leaf_mark__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧
        s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (leafMarkC N).args x s.noMem ∧ (leafMarkC N).acc x s.noMem
    | .enter => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧
        s.df = false ∧ Kept t s ∧ Static0 N x t ∧ s.regs.rdi.toBitVec.toNat = x.e ∧
        s.regs.rax.toBitVec = hdrAt x.img.us x.e ∧ s.regs.rcx.toBitVec = slotO x ∧
        s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
    | .two f a => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧
        (∃ v, x.st.viewE? x.e = some v ∧ ConLecheX86.Prove.Kept.Fresh.Bin v f a) ∧ f < x.e ∧ a < x.e ∧
        (x.st.decodeE f).isSome ∧ (x.st.decodeE a).isSome ∧
        (x.img.us.getD (x.e + 1) 0 = BitVec.ofNat 32 f ∧ x.img.us.getD (x.e + 2) 0 = BitVec.ofNat 32 a)
    | .lt ty w b => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ x.st.viewE? x.e = some (.letE ty w b) ∧
        ty < x.e ∧ w < x.e ∧ b < x.e ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE w).isSome ∧
        (x.st.decodeE b).isSome ∧ u64At x.img.us (x.e + 2) = pack ty w ∧ u64At x.img.us (x.e + 6) = pack b 0
    | .fvar i ty => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ FvarFacts x i ty
    | .scan i ty j => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ FvarFacts x i ty ∧
        s.regs.rcx.toBitVec.toNat = j ∧ j < x.b.c ∧ ∀ k, k < j → (x.b.F.getD k 0#32).toNat ≠ x.e
    | .type c L0 b1 => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = b1.c ∧ 0 < b1.c ∧ c < x.e ∧ (x.st.decodeE c).isSome ∧
        x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 c ∧ x.e + 6 ≤ x.img.us.length ∧ Lf x.st x.e = L0 ++ Lf x.st c ∧ BlkOK x.m b1 ∧
        ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b1 L0 ∧ Done x.A x.m b1 L0
    | .out b' ws' => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = b'.c ∧ GoPost x b' ws'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((leafMarkC N).pre x t.noMem ∗ R))
    | .enter => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.mws x.b ∗ R))
    | .type _ _ b1 => fun _ => SepProp.Satisfies (ArmMem x R ra t b1 (wsP x))
    | .out b' ws' => fun _ => SepProp.Satisfies (ArmMem x R ra t b' ws')
    | _ => fun _ => SepProp.Satisfies (ArmMem x R ra t x.b (wsP x))
  meas
    | .entry => fun _ => 6000
    | .enter => fun _ => 5000
    | .fvar _ _ => fun _ => 4000
    | .scan _ _ j => fun _ => 2000 + (1024 - j)
    | .out _ _ => fun _ => 1
    | _ => fun _ => 100

omit [XHost] in
/-- The slot address with kind 12's offset is the area's byte `16 * slotJ e`. -/
theorem slotA_off (x : GoArgs) :
    x.wbase + BitVec.ofNat 64 (16 * ConLecheX86.Prove.Walk.slotOf (BitVec.ofNat 64 x.e)) + 12582912#64 = x.wbase + BitVec.ofNat 64 (16 * slotJ x.e) := by
  have h0 : 16 * ConLecheX86.Prove.Walk.slotOf (BitVec.ofNat 64 x.e) + 12582912 = 16 * slotJ x.e := by simp only [slotJ, kslot, leafKind, kSlots]; lia
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, h0]

omit [XHost] in
/-- A slot of the area as three cells, from an address `A` without kind 12's offset (`A + 12582912` is the area's
byte `16 j`). -/
theorem slot_cells_at (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat)
    (hA : A + 12582912#64 = a + BitVec.ofNat 64 (16 * j)) (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = (((A + 12582912#64) ↦₆₄ wKey ws j) ∗ (((A + 12582920#64) ↦₃₂ wGen ws j) ∗
      (((A + 12582924#64) ↦₃₂ wRes ws j) ∗ ConLecheX86.Prove.F11.SlotRest a ws (16 * j)))) := by
  have e8 : A + 12582920#64 = A + 12582912#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : A + 12582924#64 = A + 12582912#64 + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8, e12]
  exact slot_cells a (A + 12582912#64) ws j hA hj

omit [XHost] in
/-- The three stores folded back, from an address `A` without kind 12's offset. -/
theorem slot_join_at (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat)
    (hA : A + 12582912#64 = a + BitVec.ofNat 64 (16 * j)) (hj : 2 * j + 1 < ws.length) (key : BitVec 64)
    (g r : BitVec 32) :
    (((A + 12582912#64) ↦₆₄ key) ∗ (((A + 12582920#64) ↦₃₂ g) ∗ (((A + 12582924#64) ↦₃₂ r) ∗
      ConLecheX86.Prove.F11.SlotRest a ws (16 * j)))) = (a ↦₆₄* wPut ws j key g r) := by
  have e8 : A + 12582920#64 = A + 12582912#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : A + 12582924#64 = A + 12582912#64 + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8, e12]
  exact slot_join' a (A + 12582912#64) ws j hA hj key g r

omit [XHost] in
theorem off_eq' (wbase : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) : (wbase + BitVec.ofNat 64 J - wbase).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

omit [XHost] in
theorem slotJ_lt (e : Nat) : 2 * slotJ e + 1 < aWords := by
  have := slotOf_lt (BitVec.ofNat 64 e)
  simp only [slotJ, kslot, leafKind, kSlots, aWords, kWords] at *; lia

omit [XHost] in
theorem slotJ16 (e : Nat) : 16 * slotJ e + 16 ≤ 8 * aWords := by
  have := slotOf_lt (BitVec.ofNat 64 e)
  simp only [slotJ, kslot, leafKind, kSlots, aWords, kWords] at *; lia

omit [XHost] in
/-- The area after the put keeps its length, (WG) and the other kinds dead. -/
theorem wsP_ok {x : GoArgs} (hml : x.mws.length = aWords) (hst : StampsLe x.gen x.mws)
    (hdead : DeadExcept leafKind x.gen x.mws) :
    (wsP x).length = aWords ∧ StampsLe x.gen (wsP x) ∧ DeadExcept leafKind x.gen (wsP x) := by
  have hj := slotJ_lt x.e
  refine ⟨by rw [wsP, length_wPut, hml], stamps_put hst _ (by lia) _ _, deadExcept_put hdead (slotOf_lt _) _ _⟩

omit [XHost] in
/-- The invariant at the parent `e` right after its put. -/
theorem parInv0 {x : GoArgs} (hmemo : MemoLE x.st x.A x.m x.b x.gen x.mws x.e) (hml : x.mws.length = aWords)
    (he : x.e < 2 ^ 64) : ParInv x.st x.A x.m x.gen x.mws x.e x.b (wsP x) :=
  parInv_put hmemo hml (slotOf_lt _) he _

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
