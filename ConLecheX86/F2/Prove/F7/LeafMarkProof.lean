import ConLecheX86.F2.Prove.F7.LeafGo
import ConLecheX86.F2.Prove.F7.LeafWay
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.KeyHas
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
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc IsPlace Place keyP keyP_le keyP_reg0)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Has SeenLE KeepA ParS Same Memo putK numOK_putK)

/-- **An inner call ended with nothing missing**: the walk may end at the parent. -/
theorem post_all {x : GoArgs} {b' : Blk} {c' : NumSt} (h : PSt x b' c') {L : List Handle} (hmT : x.m = true) (h0 : b'.c = 0) (hbok : BlkOK x.m b')
    (hg : ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b' L) (hL : ∀ l ∈ L, l ∈ Lf x.st x.e) : GoPost x b' c' :=
  h.post hbok (hg.monoL hL) (by rw [hmT]; exact Done.all h0 _)

variable [XHost]

/-- The facts of the call that every cut after the entry keeps. -/
abbrev Static (N : Nat) (x : GoArgs) (t : MachineData) : Prop :=
  (leafMarkC N).args x t.noMem ∧ (leafMarkC N).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.st.hasFV x.e = true

abbrev MarkFin (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := ConLecheX86.F2.Prove.Walk.Whole.OutcomeW (leafMarkC N) LeafWay 0 x R ra t st

abbrev MarkMet (N : Nat) : Prop := ConLecheX86.F2.Prove.Walk.Whole.MeetsW (leafMarkC N) LeafWay 0 (Kraken.Labels.label! "leaf_mark")

/-- A give-up of the walk: its end. -/
theorem go_end {N : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : MarkFin N x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩)

/-- A return of the walk with the block `b'` and the area `ws'`. -/
theorem go_ret {N : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b' : Blk)
    (ws' : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hφ : GoPost x b' ws') (h8 : st.regs.r8.toBitVec.toNat = b'.c)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec ws' b' ∗ R)) :
    MarkFin N x R ra t ⟨st, ra⟩ := by
  refine Or.inl ?_
  refine ConLecheX86.Prove.Kept.leaf_ret (P := (leafMarkC N).post x t.noMem st.noMem) rfl hrsp hdf hsaved hkept
    trivial ?_
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right (b', ws') (SepProp.pure_intro ⟨hφ, h8⟩)

omit [XHost] in
theorem e_bounds {x : GoArgs} (himg : StoreImgOK2 x.st x.img) (hdec : (x.st.decodeE x.e).isSome = true) :
    x.e < 2 ^ 32 ∧ x.e + 3 ≤ x.img.us.length := by
  obtain ⟨-, h3, h32⟩ := ConLecheX86.Prove.Store.kid_facts2 himg hdec
  exact ⟨h32, h3⟩

/-! ## The cut table -/

inductive Cut3
  | entry
  | over (j : Nat)
  | enter (c1 : NumSt) (i : Place)
  | two (f a : Nat) (c2 : NumSt)
  | lt (ty w b : Nat) (c2 : NumSt)
  | fvar (i ty : Nat) (c2 : NumSt)
  | scan (i ty j : Nat) (c2 : NumSt)
  /-- the last child of an fvar or a projection: `e`'s leaves are `L0` and the child's; `L0` is done in the block `b1` -/
  | type (c : Nat) (L0 : List Handle) (b1 : Blk) (c2 : NumSt)
  | out (b' : Blk) (c' : NumSt)

abbrev Static0 (N : Nat) (x : GoArgs) (t : MachineData) : Prop :=
  (leafMarkC N).args x t.noMem ∧ (leafMarkC N).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.st.hasFV x.e = true

def cuts3 (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut3 where
  lab
    | .entry => "leaf_mark" | .over _ => "leaf_mark__over" | .enter _ _ => "leaf_mark__enter" | .two _ _ _ => "leaf_mark__two" | .lt _ _ _ _ => "leaf_mark__let"
    | .fvar _ _ _ => "leaf_mark__fvar" | .scan _ _ _ _ => "leaf_mark__scan"
    | .type _ _ _ _ => "leaf_mark__type" | .out _ _ => "leaf_mark__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (leafMarkC N).args x s.noMem ∧ (leafMarkC N).acc x s.noMem
    | .over j => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧
        s.df = false ∧ Kept t s ∧ Static0 N x t ∧ s.regs.rdi.toBitVec.toNat = x.e ∧
        s.regs.rdx.toBitVec = keyP x.e 0 x.c.num ∧ IsPlace (.own j) ∧ s.regs.rcx.toBitVec = (Place.own j).off
    | .enter c1 i => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧
        s.df = false ∧ Kept t s ∧ Static0 N x t ∧ s.regs.rdi.toBitVec.toNat = x.e ∧
        s.regs.rax.toBitVec = hdrAt x.img.us x.e ∧ s.regs.rdx.toBitVec = keyP x.e 0 x.c.num ∧ IsPlace i ∧ s.regs.rcx.toBitVec = i.off ∧
        NumOK c1 ∧ Same x.c c1 ∧ SeenLE (DoneAt x.st x.A x.m x.b) x.c.num c1 x.e ∧ KeepA x.c.num x.c c1 x.e
    | .two f a c2 => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ PSt x x.b c2 ∧
        (∃ v, x.st.viewE? x.e = some v ∧ ConLecheX86.Prove.Kept.Fresh.Bin v f a) ∧ f < x.e ∧ a < x.e ∧
        (x.st.decodeE f).isSome ∧ (x.st.decodeE a).isSome ∧
        (x.img.us.getD (x.e + 1) 0 = BitVec.ofNat 32 f ∧ x.img.us.getD (x.e + 2) 0 = BitVec.ofNat 32 a)
    | .lt ty w b c2 => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ PSt x x.b c2 ∧ x.st.viewE? x.e = some (.letE ty w b) ∧
        ty < x.e ∧ w < x.e ∧ b < x.e ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE w).isSome ∧
        (x.st.decodeE b).isSome ∧ u64At x.img.us (x.e + 2) = pack ty w ∧ u64At x.img.us (x.e + 6) = pack b 0
    | .fvar i ty c2 => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ PSt x x.b c2 ∧ FvarFacts x i ty
    | .scan i ty j c2 => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ PSt x x.b c2 ∧ FvarFacts x i ty ∧
        s.regs.rcx.toBitVec.toNat = j ∧ j < x.b.c ∧ ∀ k, k < j → (x.b.F.getD k 0#32).toNat ≠ x.e
    | .type c L0 b1 c2 => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = b1.c ∧ PSt x b1 c2 ∧ 0 < b1.c ∧ c < x.e ∧ (x.st.decodeE c).isSome ∧
        x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 c ∧ x.e + 6 ≤ x.img.us.length ∧ Lf x.st x.e = L0 ++ Lf x.st c ∧ BlkOK x.m b1 ∧
        ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b1 L0 ∧ Done x.A x.m b1 L0
    | .out b' c' => fun s => ArmRegs x t s ∧ Static N x t ∧ s.regs.r8.toBitVec.toNat = b'.c ∧ GoPost x b' c'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((leafMarkC N).pre x t.noMem ∗ R))
    | .over _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.c x.b ∗ R))
    | .enter c1 _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec c1 x.b ∗ R))
    | .two _ _ c2 | .lt _ _ _ c2 | .fvar _ _ c2 | .scan _ _ _ c2 => fun _ => SepProp.Satisfies (ArmMem x R ra t x.b c2)
    | .type _ _ b1 c2 => fun _ => SepProp.Satisfies (ArmMem x R ra t b1 c2)
    | .out b' c' => fun _ => SepProp.Satisfies (ArmMem x R ra t b' c')
  meas
    | .entry => fun _ => 6000
    | .over _ => fun _ => 5500
    | .enter _ _ => fun _ => 5000
    | .fvar _ _ _ => fun _ => 4000
    | .scan _ _ j _ => fun _ => 2000 + (1024 - j)
    | .out _ _ => fun _ => 1
    | _ => fun _ => 100

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
