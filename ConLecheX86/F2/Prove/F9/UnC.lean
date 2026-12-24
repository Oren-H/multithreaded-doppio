import ConLecheX86.F2.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UwCode
import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.F9.CrMarkB
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Uc (stepU UcSpec rest2)
open ConLecheX86.F2.Prove.F9.Uc (Compound2 Compound3)
open ConLecheX86.F2.Prove.F9.Cr (MOK SameNum off_small)
open ConLecheX86.F2.Prove.Walk.Whole (OutcomeW MeetsW wpS_callW)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace keyP)

namespace ConLecheX86.F2.Prove.F9.Un

structure NArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  md : Nat
  nst : NumSt
  lo : BitVec 64
  lim : BitVec 64
  h : Handle

def UnCells (x : NArgs) (c : NumSt) (rsp : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ NumCells x.S c ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

def AOK (ans : Handle → Option Bool) (x : NArgs) (c : NumSt) : Prop := MOK ans c ∧ SameNum x.nst c

theorem AOK.trans {ans : Handle → Option Bool} {x : NArgs} {c c' : NumSt} (h : AOK ans x c) (hm : MOK ans c') (hs : SameNum c c') : AOK ans x c' := ⟨hm, h.2.trans hs⟩

variable [XHost]

def unGoC (ans : Handle → Option Bool) : Contract NArgs where
  pre x t := UnCells x x.nst t.regs.rsp.toBitVec
  args x t :=
    t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rbp.toBitVec.toNat < 2 ^ 32 ∧ t.regs.r13.toBitVec.toNat = x.md ∧
    t.regs.rdi.toBitVec.toNat = x.h ∧ x.md < 2 ^ 32 ∧ x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ (∃ e, x.st.node? x.h = some (.e e)) ∧ UcSpec x.st x.md ans ∧
    MOK ans x.nst ∧ x.lo.toNat + 32 ≤ x.lim.toNat
  post x t _ := ∃∗ c' : NumSt, ⌜AOK ans x c'⌝ ∗ UnCells x c' t.regs.rsp.toBitVec
  res x _ s := ∃ b, ans x.h = some b ∧ s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := RdOK x.B (4 * x.us.length) ∧ WrOK x.S 4096 ∧ NumAcc x.S ∧ StackArea x.lo t.regs.rsp.toBitVec

def WholeCells (x : NArgs) (rsp : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ (∃∗ c, NumCells x.S c) ∗ memRegion x.lo (rsp.toNat + 8 - x.lo.toNat)

def Full (x : NArgs) (R : SepProp) (_ : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "unres_walk__full" ∧ st.data.regs.rbx = t.regs.rbx ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧ Kept t st.data ∧
    (st.data.dmem ⊨ WholeCells x t.regs.rsp.toBitVec ∗ R)

abbrev Out (ans : Handle → Option Bool) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (unGoC ans) Full 0 x R ra t st

def unGoBelow (ans : Handle → Option Bool) (n : Nat) : Contract NArgs :=
  { unGoC ans with args := fun x t => (unGoC ans).args x t ∧ x.h < n }

def packB (off r : BitVec 64) : BitVec 64 := r ||| off <<< 32

omit [XHost] in
theorem packB_toNat (off : BitVec 64) {r : BitVec 64} (hr : r.toNat < 2 ^ 32) : (packB off r).toNat = 2 ^ 32 * (off.toNat % 2 ^ 32) + r.toNat := by
  have h : off.toNat * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * (off.toNat % 2 ^ 32) := by have := off.isLt; lia
  unfold packB
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hr]

omit [XHost] in
theorem place_sar {i : Place} (hi : IsPlace i) {r : BitVec 64} (hr : r.toNat < 2 ^ 32) : (packB i.off r).sshiftRight 32 = i.off := by
  have hs := off_small hi
  have hp := packB_toNat i.off hr
  generalize i.off = o at hs hp ⊢
  generalize packB o r = w at hp ⊢
  have ho := o.isLt
  apply BitVec.eq_of_toNat_eq
  rcases hs with hs | ⟨hs1, hs2⟩
  · have hm : w.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt, hp]; lia
    rw [BitVec.sshiftRight_eq_of_msb_false hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hp]
    lia
  · have hm : w.msb = true := by rw [BitVec.msb_eq_true_iff_two_mul_ge, hp]; lia
    rw [BitVec.sshiftRight_eq_of_msb_true hm, BitVec.toNat_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_not, hp]
    lia

omit [XHost] in
theorem low_pack (off : BitVec 64) {r : BitVec 64} (hr : r.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 (packB off r)) = r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, packB_toNat off hr]
  lia

/-! ## The cuts -/

/-- The entry's facts, kept at every cut. -/
def Ent (ans : Handle → Option Bool) (x : NArgs) (t : MachineData) : Prop :=
  (unGoC ans).args x t ∧ (unGoC ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK t.regs.rsp.toBitVec 8

/-- The registers at a cut with nothing pushed. -/
def Fr0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rdi = t.regs.rdi

def Fr1 (x : NArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbp.toBitVec.toNat = x.h ∧ s.df = false ∧ Kept t s

def Mem0 (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (UnCells x c t.regs.rsp.toBitVec ∗ R)

def Mem1 (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (i : Place) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ packB i.off t.regs.rbp.toBitVec) ∗ (UnCells x c (t.regs.rsp.toBitVec - 8#64) ∗ R)

def Asked (x : NArgs) (s : MachineData) : Prop := s.regs.rdx.toBitVec = keyP x.h 0 x.nst.num ∧ ∃ i, IsPlace i ∧ s.regs.rcx.toBitVec = i.off

inductive Cut
  | entry
  | compound (v : Node)
  | over (v : Node)
  | miss (v : Node) (c : NumSt)
  | prj (v : Node) (c : NumSt) (i : Place)
  | second (v : Node) (c : NumSt) (i : Place)
  | mark (v : Node) (c : NumSt) (i : Place)
  | c3 (v : Node)
  | over3 (v : Node)
  | m3 (v : Node) (c : NumSt)

def cuts (ans : Handle → Option Bool) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "uw_go" | .compound _ => "uw_go__compound" | .over _ => "uw_go__over" | .miss .. => "uw_go__miss" | .prj .. => "uw_go__proj" | .second .. => "uw_go__second"
    | .mark .. => "uw_go__mark" | .c3 _ => "uw_go__c3" | .over3 _ => "uw_go__over3" | .m3 .. => "uw_go__m3"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ (unGoC ans).args x t ∧ (unGoC ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8
    | .compound v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound2 v ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.us.getD x.h 0#32)
    | .over v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound2 v ∧ Asked x s
    | .miss v c => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound2 v ∧ s.regs.rax.toBitVec = BitVec.setWidth 64 (x.us.getD x.h 0#32) ∧
        (∃ i, IsPlace i ∧ s.regs.rcx.toBitVec = i.off) ∧ AOK ans x c
    | .c3 v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound3 v
    | .over3 v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound3 v ∧ Asked x s
    | .m3 v c => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound3 v ∧ (∃ i, IsPlace i ∧ s.regs.rcx.toBitVec = i.off) ∧ AOK ans x c
    | .prj v c i => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ tagOf v = 11 ∧ IsPlace i ∧ AOK ans x c
    | .second v c i => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound2 v ∧ ans x.h = rest2 ans v ∧ IsPlace i ∧ AOK ans x c
    | .mark v c i => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ ans x.h = some true ∧ IsPlace i ∧ AOK ans x c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((unGoC ans).pre x t.noMem ∗ R))
    | .compound _ | .over _ | .c3 _ | .over3 _ => fun _ => SepProp.Satisfies (Mem0 x R ra t x.nst)
    | .miss _ c | .m3 _ c => fun _ => SepProp.Satisfies (Mem0 x R ra t c)
    | .prj _ c i | .second _ c i | .mark _ c i => fun _ => SepProp.Satisfies (Mem1 x R ra t c i)
  meas
    | .entry => fun _ => 7
    | .compound _ | .c3 _ => fun _ => 6
    | .over _ | .over3 _ => fun _ => 5
    | .miss .. | .m3 .. => fun _ => 4
    | .prj .. => fun _ => 3
    | .second .. => fun _ => 2
    | .mark .. => fun _ => 1

end ConLecheX86.F2.Prove.F9.Un
