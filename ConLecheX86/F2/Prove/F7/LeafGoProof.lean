import ConLecheX86.F2.Prove.F7.LeafGo
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf hiding GoArgs GoMem GoPost GuardArgs GuardMem GuardPost code code_eq_text g0 g1 g2 g3 g4 g5 g6 l0 l1 l10 l11 l12 l13 l2 l3 l4 l5 l6 l7 l8 l9 leafGoC leafGuardNC
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

/-! ## The cut table -/

inductive Cut2
  | entry
  | enter
  | two (f a : Nat)
  | lt (ty w b : Nat)
  | proj (e' : Nat)
  | fvar (i ty : Nat)
  | scan0 (i ty j : Nat)
  | scan1 (i ty j : Nat)
  | app (i ty : Nat)
  | type (i ty : Nat) (b1 : Blk)
  | out (b' : Blk) (ws' : List (BitVec 64))

variable [XHost]

/-- The byte offset of `e`'s slot without the kind's offset (`rcx` at `leaf_go__enter`; the area's base is in `r10`). -/
abbrev slotO (x : GoArgs) : BitVec 64 := BitVec.ofNat 64 (16 * ConLecheX86.Prove.Walk.slotOf (BitVec.ofNat 64 x.e))

/-- `Static` without the stack guard's fact: what holds at `leaf_go__enter`, whose first step is the guard. -/
abbrev Static0 (N : Nat) (x : GoArgs) (t : MachineData) : Prop :=
  (leafGoC N).args x t.noMem ∧ (leafGoC N).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.st.hasFV x.e = true

def cuts2 (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut2 where
  lab
    | .entry => "leaf_go" | .enter => "leaf_go__enter" | .two _ _ => "leaf_go__two" | .lt _ _ _ => "leaf_go__let"
    | .proj _ => "leaf_go__proj"
    | .fvar _ _ => "leaf_go__fvar" | .app _ _ => "leaf_go__append" | .scan0 _ _ _ => "leaf_go__scan0" | .scan1 _ _ _ => "leaf_go__scan1"
    | .type _ _ _ => "leaf_go__type" | .out _ _ => "leaf_go__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (leafGoC N).args x s.noMem ∧ (leafGoC N).acc x s.noMem
    | .enter => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.regs.rsi = t.regs.rsi ∧
        s.df = false ∧ Kept t s ∧ Static0 N x t ∧ s.regs.rdi.toBitVec.toNat = x.e ∧
        s.regs.rax.toBitVec = hdrAt x.img.us x.e ∧ s.regs.rcx.toBitVec = slotO x ∧
        s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
    | .two f a => fun s => ArmRegs x t s ∧ Static N x t ∧
        (∃ v, x.st.viewE? x.e = some v ∧ ConLecheX86.Prove.Kept.Fresh.Bin v f a) ∧ f < x.e ∧ a < x.e ∧
        (x.st.decodeE f).isSome ∧ (x.st.decodeE a).isSome ∧
        (x.img.us.getD (x.e + 1) 0 = BitVec.ofNat 32 f ∧ x.img.us.getD (x.e + 2) 0 = BitVec.ofNat 32 a)
    | .lt ty w b => fun s => ArmRegs x t s ∧ Static N x t ∧ x.st.viewE? x.e = some (.letE ty w b) ∧
        ty < x.e ∧ w < x.e ∧ b < x.e ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE w).isSome ∧
        (x.st.decodeE b).isSome ∧ u64At x.img.us (x.e + 2) = pack ty w ∧ u64At x.img.us (x.e + 6) = pack b 0
    | .proj e' => fun s => ArmRegs x t s ∧ Static N x t ∧ (∃ sn i, x.st.viewE? x.e = some (.proj sn i e') ∧
        u64At x.img.us (x.e + 2) = pack sn e' ∧ sn < 2 ^ 32) ∧ e' < x.e ∧ (x.st.decodeE e').isSome
    | .fvar i ty => fun s => ArmRegs x t s ∧ Static N x t ∧ FvarFacts x i ty
    | .scan0 i ty j => fun s => ArmRegs x t s ∧ Static N x t ∧ FvarFacts x i ty ∧ x.m = false ∧
        s.regs.rcx.toBitVec.toNat = j ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ j < x.b.c ∧
        ∀ k, k < j → (x.b.F.getD k 0#32).toNat ≠ x.e
    | .scan1 i ty j => fun s => ArmRegs x t s ∧ Static N x t ∧ FvarFacts x i ty ∧ x.m = true ∧
        s.regs.rcx.toBitVec.toNat = j ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧
        s.regs.r9.toBitVec.toNat = x.b.found ∧ x.b.found ≤ j ∧ j < x.b.c ∧
        ∀ k, x.b.found ≤ k → k < j → (x.b.F.getD k 0#32).toNat ≠ x.e
    | .app i ty => fun s => ArmRegs x t s ∧ Static N x t ∧ FvarFacts x i ty ∧ x.m = false ∧
        s.regs.r8.toBitVec.toNat = x.b.c ∧ ∀ k, k < x.b.c → (x.b.F.getD k 0#32).toNat ≠ x.e
    | .type i ty b1 => fun s => ArmRegs x t s ∧ Static N x t ∧ FvarFacts x i ty ∧ BlkOK x.m b1 ∧
        ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b1 [x.e] ∧ Done x.m b1 [x.e]
    | .out b' ws' => fun s => ArmRegs x t s ∧ Static N x t ∧ GoPost x b' ws'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((leafGoC N).pre x t.noMem ∗ R))
    | .enter => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.mws x.b ∗ R))
    | .type _ _ b1 => fun _ => SepProp.Satisfies (ArmMem x R ra t b1 (wsP x))
    | .out b' ws' => fun _ => SepProp.Satisfies (ArmMem x R ra t b' ws')
    | _ => fun _ => SepProp.Satisfies (ArmMem x R ra t x.b (wsP x))
  meas
    | .entry => fun _ => 6000
    | .enter => fun _ => 5000
    | .fvar _ _ => fun _ => 4000
    | .scan0 _ _ j | .scan1 _ _ j => fun _ => 2000 + (1024 - j)
    | .app _ _ => fun _ => 1900
    | .out _ _ => fun _ => 1
    | _ => fun _ => 100

/-! ## The entry: the guard, the fv test, the probe -/

omit [XHost] in
/-- The slot address with kind 12's offset is the area's byte `16 * slotJ e`. -/
theorem slotA_off (x : GoArgs) :
    x.wbase + BitVec.ofNat 64 (16 * ConLecheX86.Prove.Walk.slotOf (BitVec.ofNat 64 x.e)) + 12582912#64 = x.wbase + BitVec.ofNat 64 (16 * slotJ x.e) := by
  have h0 : 16 * ConLecheX86.Prove.Walk.slotOf (BitVec.ofNat 64 x.e) + 12582912 = 16 * slotJ x.e := by simp only [slotJ, kslot, leafKind, kSlots]; omega
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, h0]

omit [XHost] in
/-- A slot of the area as three cells, from an address `A` without kind 12's offset (`A + 12582912` is the area's
byte `16 j`). -/
theorem slot_cells_at (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat)
    (hA : A + 12582912#64 = a + BitVec.ofNat 64 (16 * j)) (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = (((A + 12582912#64) ↦₆₄ wKey ws j) ∗ (((A + 12582920#64) ↦₃₂ wGen ws j) ∗
      (((A + 12582924#64) ↦₃₂ wRes ws j) ∗ ConLecheX86.Prove.F11.SlotRest a ws (16 * j)))) := by
  have e8 : A + 12582920#64 = A + 12582912#64 + 8#64 := by bv_omega
  have e12 : A + 12582924#64 = A + 12582912#64 + 12#64 := by bv_omega
  rw [e8, e12]
  exact slot_cells a (A + 12582912#64) ws j hA hj

omit [XHost] in
/-- The three stores folded back, from an address `A` without kind 12's offset. -/
theorem slot_join_at (a A : BitVec 64) (ws : List (BitVec 64)) (j : Nat)
    (hA : A + 12582912#64 = a + BitVec.ofNat 64 (16 * j)) (hj : 2 * j + 1 < ws.length) (key : BitVec 64)
    (g r : BitVec 32) :
    (((A + 12582912#64) ↦₆₄ key) ∗ (((A + 12582920#64) ↦₃₂ g) ∗ (((A + 12582924#64) ↦₃₂ r) ∗
      ConLecheX86.Prove.F11.SlotRest a ws (16 * j)))) = (a ↦₆₄* wPut ws j key g r) := by
  have e8 : A + 12582920#64 = A + 12582912#64 + 8#64 := by bv_omega
  have e12 : A + 12582924#64 = A + 12582912#64 + 12#64 := by bv_omega
  rw [e8, e12]
  exact slot_join' a (A + 12582912#64) ws j hA hj key g r

omit [XHost] in
theorem off_eq' (wbase : BitVec 64) {J : Nat} (hJ : J < 2 ^ 64) : (wbase + BitVec.ofNat 64 J - wbase).toNat = J := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ]

omit [XHost] in
theorem slotJ_lt (e : Nat) : 2 * slotJ e + 1 < aWords := by
  have := slotOf_lt (BitVec.ofNat 64 e)
  simp only [slotJ, kslot, leafKind, kSlots, aWords, kWords] at *; omega

omit [XHost] in
theorem slotJ16 (e : Nat) : 16 * slotJ e + 16 ≤ 8 * aWords := by
  have := slotOf_lt (BitVec.ofNat 64 e)
  simp only [slotJ, kslot, leafKind, kSlots, aWords, kWords] at *; omega

omit [XHost] in
/-- The area after the put keeps its length, (WG) and the other kinds dead. -/
theorem wsP_ok {x : GoArgs} (hml : x.mws.length = aWords) (hst : StampsLe x.gen x.mws)
    (hdead : DeadExcept leafKind x.gen x.mws) :
    (wsP x).length = aWords ∧ StampsLe x.gen (wsP x) ∧ DeadExcept leafKind x.gen (wsP x) := by
  have hj := slotJ_lt x.e
  refine ⟨by rw [wsP, length_wPut, hml], stamps_put hst _ (by omega) _ _, deadExcept_put hdead (slotOf_lt _) _ _⟩

omit [XHost] in
/-- The invariant at the parent `e` right after its put. -/
theorem parInv0 {x : GoArgs} (hmemo : MemoLE x.st x.m x.b x.gen x.mws x.e) (hml : x.mws.length = aWords)
    (he : x.e < 2 ^ 64) : ParInv x.st x.m x.gen x.mws x.e x.b (wsP x) :=
  parInv_put hmemo hml (slotOf_lt _) he _

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
