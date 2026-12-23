import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.Prove.F11.NestN.PosOuts
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestN.Pos

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells nkCode)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive AlA shCtors ShapeHdr AbsA)
open ConLecheX86.F2.Prove.F11.G2 (allocIC absC)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.NestN.PosCode (code)

/-! ## The heap side: an owned u32 list around the cell at a scaled index -/

variable [XHost]

/-! ## The cuts -/

variable (T : TierI)

/-- The ghost of the flat-test loop: the model's answer and state after the six calls, the image, the
fuel word and the room's top there, and the OUTS array's base. -/
structure PG (T : TierI) where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  O : BitVec 64
  outs : List (List (List NestFieldKind × Handle))
  ns : NestState
  kf : BitVec 64

/-- The cuts: the entry, the outer loop (the entries before the one at hand and the ones from it on) and
the inner loop (the entry at hand opened, with its first OUTS word). -/
inductive Cut (T : TierI)
  | entry
  | ctor (g : PG T) (A B : List (List NestFieldKind × Handle))
  | kind (g : PG T) (A : List (List NestFieldKind × Handle)) (e : List NestFieldKind × Handle)
      (B : List (List NestFieldKind × Handle)) (w0 : BitVec 64)

/-- The frame's facts after the prologue (`rsp` = the entry's `- 40`). -/
def Fr (nd : Nat) (a : IArgs T PsA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = a.a.X ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (posC T nd).args a s0 ∧ (posC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The image facts every cut keeps. -/
def Img (a : IArgs T PsA) (σ : RState) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) : Prop :=
  KRep T.V a.fe x σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ a.σ.store.Ext σ.store ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ.store a.x.img x.img ∧
    a.rt.toNat ≤ rt.toNat ∧ IbRoomOK a.rb rt a.rl

/-- The memory after the prologue at `rsp = r`: the return cell and the four saved words above it, the
pad word, the reduction state's cells, the room, the records handed in, the state words and `NC_KFLAT`,
the OUTS array (`OU`, split differently at each cut) and the frame. -/
def CM (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (x : KImg T.V)
    (φ : Nat) (rt kf : BitVec 64) (ns : NestState) (O : BitVec 64) (OU : SepProp) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗
    KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗
    (NctxFix a.a.X a.a.ctx a.a.holes ∗ ROCells a.a.R ∗ CsRO a.a.C a.a.p.memberCtors.flatten a.a.b.LpsL ∗ a.a.b.cells) ∗
    NsCells a.a.X ns ∗ ((a.a.X + 120#64) ↦₆₄ kf) ∗ OU ∗
    RoomBytes a.rt (O.toNat - a.rt.toNat) ∗
    RoomBytes (O + BitVec.ofNat 64 (16 * a.a.p.memberCtors.flatten.length))
      (rt.toNat - (O.toNat + 16 * a.a.p.memberCtors.flatten.length)) ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

/-- The memory at a cut is monotone in the OUTS block: the twelve conjuncts before it stay. -/
theorem cm_mono (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64)
    (x : KImg T.V) (φ : Nat) (rt kf : BitVec 64) (ns : NestState) (O : BitVec 64) {OU OU' : SepProp}
    (h : OU ⊢ OU') :
    CM T a R ra t r x φ rt kf ns O OU ⊢ CM T a R ra t r x φ rt kf ns O OU' := by
  unfold CM
  exact sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_left h

/-- `CM` without its OUTS block (the fifteen conjuncts that do not depend on it), so that the block can be
taken out of the tree and put back by associativity and commutativity alone. -/
def CMrest (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64)
    (x : KImg T.V) (φ : Nat) (rt kf : BitVec 64) (ns : NestState) (O : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗
    KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗
    (NctxFix a.a.X a.a.ctx a.a.holes ∗ ROCells a.a.R ∗ CsRO a.a.C a.a.p.memberCtors.flatten a.a.b.LpsL ∗ a.a.b.cells) ∗
    NsCells a.a.X ns ∗ ((a.a.X + 120#64) ↦₆₄ kf) ∗
    RoomBytes a.rt (O.toNat - a.rt.toNat) ∗
    RoomBytes (O + BitVec.ofNat 64 (16 * a.a.p.memberCtors.flatten.length))
      (rt.toNat - (O.toNat + 16 * a.a.p.memberCtors.flatten.length)) ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

/-- The OUTS block taken out of `CM`'s tree. -/
theorem cm_split (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64)
    (x : KImg T.V) (φ : Nat) (rt kf : BitVec 64) (ns : NestState) (O : BitVec 64) (OU : SepProp) :
    CM T a R ra t r x φ rt kf ns O OU = OU ∗ CMrest T a R ra t r x φ rt kf ns O := by
  unfold CM CMrest
  ac_rfl

/-- What the loop cuts say about the model and the OUTS array, beyond the registers. -/
def Inv (nd : Nat) (a : IArgs T PsA) (g : PG T) : Prop :=
  @posTail RState T.I a.a.mode a.fe a.a.ctx a.a.holes a.a.p a.σ = .ok ((g.outs, g.ns), g.σ) ∧
    Img T a g.σ g.x g.φ g.rt ∧ a.rt.toNat ≤ g.O.toNat ∧
    g.O.toNat + 16 * g.outs.flatten.length ≤ g.rt.toNat ∧
    g.outs.flatten.length = a.a.p.memberCtors.flatten.length ∧ Nest.NsRoomOK g.ns g.rt ∧
    g.x.env = a.x.env

def cuts (nd : Nat) (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab
    | .entry => "ib_check_positivity"
    | .ctor _ _ _ => "ib_check_positivity__ctor"
    | .kind _ _ _ _ _ => "ib_check_positivity__kind"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧
        s.regs.rsi = t.regs.rsi ∧ (posC T nd).args a s ∧ (posC T nd).acc a s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .ctor g A B => fun s => Fr T nd a t s ∧ Inv T nd a g ∧ g.outs.flatten = A ++ B ∧
        s.regs.rdx.toBitVec.toNat = A.length ∧
        s.regs.rcx.toBitVec.toNat = g.outs.flatten.length ∧
        s.regs.rsi.toBitVec = g.O + BitVec.ofNat 64 (16 * A.length) ∧
        s.regs.rax.toBitVec = 1#64 ∧ A.all (fun c => c.1.all NestFieldKind.flat) = true
    | .kind g A e B w0 => fun s => Fr T nd a t s ∧ Inv T nd a g ∧ g.outs.flatten = A ++ e :: B ∧
        (lo32 [w0, s.regs.r9.toBitVec] 0).toNat = e.2 ∧
        (hi32 [w0, s.regs.r9.toBitVec] 0).toNat = e.1.length ∧
        s.regs.rdx.toBitVec.toNat = A.length ∧
        s.regs.rcx.toBitVec.toNat = g.outs.flatten.length ∧
        s.regs.rsi.toBitVec = g.O + BitVec.ofNat 64 (16 * A.length) ∧
        s.regs.rax.toBitVec = 1#64 ∧ A.all (fun c => c.1.all NestFieldKind.flat) = true ∧
        s.regs.r8.toBitVec.toNat = e.1.length ∧ s.regs.r10.toBitVec.toNat ≤ e.1.length ∧
        (e.1.take s.regs.r10.toBitVec.toNat).all NestFieldKind.flat = true ∧
        WrOK s.regs.r9.toBitVec (4 * e.1.length)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((posC T nd).pre a t.noMem ∗ R))
    | .ctor g A B => fun s => SepProp.Satisfies (CM T a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt
        g.kf g.ns g.O
        (OutsCells g.O A ∗ OutsCells s.regs.rsi.toBitVec B))
    | .kind g A e B w0 => fun s => SepProp.Satisfies (CM T a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt
        g.kf g.ns g.O
        (OutsCells g.O A ∗ (s.regs.rsi.toBitVec ↦₆₄* [w0, s.regs.r9.toBitVec]) ∗
          ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r9.toBitVec
            (e.1.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
          OutsCells (s.regs.rsi.toBitVec + 16#64) B))
  meas
    | .entry => fun _ => 2 ^ 130
    | .ctor _ _ _ => fun s =>
        (s.regs.rcx.toBitVec.toNat - s.regs.rdx.toBitVec.toNat) * (2 ^ 64 + 1) + 2 ^ 64
    | .kind _ _ _ _ _ => fun s =>
        (s.regs.rcx.toBitVec.toNat - s.regs.rdx.toBitVec.toNat) * (2 ^ 64 + 1) +
          (s.regs.r8.toBitVec.toNat - s.regs.r10.toBitVec.toNat)

/-! ## The OUTS array and root's span as the room's bytes -/

/-! ## The return -/

/-- A return of `ib_check_positivity`: what `posC`'s outcome asks, from the answer and the memory as the
epilogue leaves it (`r` is the stack pointer inside the frame, `t.regs.rsp = r + 40`). -/
theorem pos_ret {nd : Nat} {a : IArgs T PsA} {R : SepProp} {ra : Int64} {t st : MachineData}
    (g : PG T) (rt' r v1 v2 v3 v4 : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 40#64) (hlo : a.lo.toNat ≤ r.toNat)
    (hnw : r.toNat + 48 ≤ 2 ^ 64) (hb1 : a.rt.toNat ≤ g.O.toNat)
    (hb2 : g.O.toNat + 16 * a.a.p.memberCtors.flatten.length ≤ rt'.toNat)
    (hns : Nest.NsRoomOK g.ns rt') (henv : g.x.env = a.x.env)
    (hlen : g.outs.flatten.length = a.a.p.memberCtors.flatten.length)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = flatCode g.outs)
    (hmod : @posTail RState T.I a.a.mode a.fe a.a.ctx a.a.holes a.a.p a.σ = .ok ((g.outs, g.ns), g.σ))
    (himg : Img T a g.σ g.x g.φ rt')
    (hm : st.dmem ⊨ ((a.a.X + 120#64) ↦₆₄ BitVec.ofNat 64 (flatCode g.outs)) ∗
      ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ v1) ∗ ((r + 24#64) ↦₆₄ v2) ∗
      ((r + 16#64) ↦₆₄ v3) ∗ ((r + 8#64) ↦₆₄ v4) ∗ memRegion r 8 ∗
      KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb rt' a.rl ∗
      (NctxFix a.a.X a.a.ctx a.a.holes ∗ ROCells a.a.R ∗ CsRO a.a.C a.a.p.memberCtors.flatten a.a.b.LpsL ∗ a.a.b.cells) ∗
      NsCells a.a.X g.ns ∗ OutsCells g.O g.outs.flatten ∗ RoomBytes a.rt (g.O.toNat - a.rt.toNat) ∗
      RoomBytes (g.O + BitVec.ofNat 64 (16 * a.a.p.memberCtors.flatten.length))
        (rt'.toNat - (g.O.toNat + 16 * a.a.p.memberCtors.flatten.length)) ∗
      memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) :
    (posC T nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  have hadd : ∀ i j : Nat, r + BitVec.ofNat 64 i + BitVec.ofNat 64 j
      = r + BitVec.ofNat 64 (i + j) := by
    intro i j
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have e40 : (r + 40#64).toNat = r.toNat + 40 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eoff : a.lo + BitVec.ofNat 64 (r.toNat - a.lo.toNat) = r := by
    apply BitVec.eq_of_toNat_eq
    have := a.lo.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hsplit : memRegion a.lo ((r + 40#64).toNat - a.lo.toNat) =
      memRegion a.lo (r.toNat - a.lo.toNat) ∗ memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗
        memRegion (r + 16#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 := by
    rw [e40, show r.toNat + 40 - a.lo.toNat = r.toNat - a.lo.toNat + 40 by omega,
      memRegion_split a.lo (r.toNat - a.lo.toNat) 40 (by omega), eoff,
      show (40 : Nat) = 8 + 32 from rfl, memRegion_split r 8 32 (by omega),
      show (32 : Nat) = 8 + 24 from rfl, memRegion_split (r + 8#64) 8 24 (by omega), hadd 8 8,
      show (24 : Nat) = 8 + 16 from rfl, memRegion_split (r + 16#64) 8 16 (by omega), hadd 16 8,
      show (16 : Nat) = 8 + 8 from rfl, memRegion_split (r + 24#64) 8 8 (by omega), hadd 24 8]
  have hm1 := Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| ConLecheX86.Prove.F11.NestN.Nctx.outs_span_room3 g.O a.rt rt' g.outs.flatten _ hb1 hlen hb2 _) hm
  delta posC
  refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T (g.outs, g.ns) g.σ g.x g.φ rt' hrsp hdf hsaved hkept
    ⟨hmod, hres, himg.1, himg.2.1, himg.2.2.1, himg.2.2.2.1, himg.2.2.2.2.1,
      himg.2.2.2.2.2.1, himg.2.2.2.2.2.2⟩ henv ?_
  refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (Entails.pure_right hns (SepProp.entails_refl _))))))))) ?_
  simp only [posSig]
  rw [hr, hsplit]
  exact ConLecheX86.Prove.F11.NestN.Nctx.pos_sat_drop_right (Satisfies.mono (by xent) hm1)

/-! ## The regions -/

/-- **The `NC_KFLAT` cell's access fact** out of `posC`'s `acc`. This is the ONE place that depends on the
order of `posSig.xacc`'s conjuncts (`ROAcc R ∧ b.acc ∧ b.top ≤ |b.bw| ∧ bb + 8|bw| < 2^64 ∧ NsAcc X ∧
WrOK (X + 120) 8`): when
a conjunct is added there, only this line is repaired and both loop regions follow. -/
theorem pos_acc_kflat {nd : Nat} {a : IArgs T PsA} {s : MachineData} (h : (posC T nd).acc a s) :
    WrOK (a.a.X + 120#64) 8 := h.2.2.1.2.2.2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem r_kind {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (huni : (uniC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform"))
    (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : PG T) (A : List (List NestFieldKind × Handle)) (e : List NestFieldKind × Handle)
    (B : List (List NestFieldKind × Handle)) (w0 : BitVec 64) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.cuts T nd a R ra t).Region ((posC T nd).Outcome 0 a R ra t) (.kind g A e B w0) := by
  obtain ⟨ks, cl⟩ := e
  xenter hk
  obtain ⟨hfr, hinv, hflat, hlo32', hhi32', hdx, hcx, hsi, hax, hA, h8', h10', hta', hacc'⟩ := hpre
  have hlo32 : (lo32 [w0, s.regs.r9.toBitVec] 0).toNat = cl := hlo32'
  have hhi32 : (hi32 [w0, s.regs.r9.toBitVec] 0).toNat = ks.length := hhi32'
  have h8 : s.regs.r8.toBitVec.toNat = ks.length := h8'
  have h10 : s.regs.r10.toBitVec.toNat ≤ ks.length := h10'
  have hta : (ks.take s.regs.r10.toBitVec.toNat).all NestFieldKind.flat = true := hta'
  have hacc : WrOK s.regs.r9.toBitVec (4 * ks.length) := hacc'
  have hrd : X86WP.RdOK s.regs.r9.toBitVec (4 * ks.length) := X86WP.RdOK.of_wr hacc
  clear hlo32' hhi32' h8' h10' hta' hacc'
  have hAlt : A.length < g.outs.flatten.length := by rw [hflat]; simp
  have hdx1 : (s.regs.rdx.toBitVec + 1#64).toNat = A.length + 1 := by
    have := s.regs.rdx.toBitVec.isLt
    have := s.regs.rcx.toBitVec.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold CM at hmem ⊢
  xrun hk
  ·
    have hult : s.regs.r10.toBitVec.ult s.regs.r8.toBitVec = true := by assumption
    have hr10 : s.regs.r10.toBitVec.toNat < s.regs.r8.toBitVec.toNat := by
      simpa [BitVec.ult] using hult
    have hlt : s.regs.r10.toBitVec.toNat < ks.length := h8 ▸ hr10
    have hltm : s.regs.r10.toBitVec.toNat <
        (ks.map fun k => BitVec.ofNat 32 (nkCode k)).length := by
      rw [List.length_map]; exact hlt
    have hget : (ks.map fun k => BitVec.ofNat 32 (nkCode k)).getD s.regs.r10.toBitVec.toNat 0#32 =
        BitVec.ofNat 32 (nkCode ks[s.regs.r10.toBitVec.toNat]) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl
    have hj1 : (s.regs.r10.toBitVec + 1#64).toNat = s.regs.r10.toBitVec.toNat + 1 := by
      have := s.regs.r8.toBitVec.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r10.toBitVec _ hltm, hget]
    xrun hk
    ·
      have hfk : NestFieldKind.flat ks[s.regs.r10.toBitVec.toNat] = true :=
        ConLecheX86.Prove.F11.NestN.Nctx.kind_flat_of_byte _ _ (by assumption)
          (by first
            | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      xcut (Cut.kind g A (ks, cl) B w0)
      · refine ⟨hfr, hinv, hflat, hlo32, hhi32, hdx, hcx, hsi, hax, hA, h8, ?_, ?_, hacc⟩
        · show (s.regs.r10.toBitVec + 1#64).toNat ≤ ks.length
          rw [hj1]; omega
        · show (ks.take (s.regs.r10.toBitVec + 1#64).toNat).all NestFieldKind.flat = true
          rw [hj1, all_take_succ _ ks _ hlt, hta, hfk]
          rfl
      · show SepProp.Satisfies _ m
        refine Satisfies.mono ?_ hm
        unfold CM
        rw [ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r10.toBitVec _ hltm, hget]
        xent
      · show _ < _
        rw [hj1]
        omega
    ·
      have hfk : NestFieldKind.flat ks[s.regs.r10.toBitVec.toNat] = true :=
        ConLecheX86.Prove.F11.NestN.Nctx.kind_flat_of_byte _ _ (by assumption)
          (by first
            | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      xcut (Cut.kind g A (ks, cl) B w0)
      · refine ⟨hfr, hinv, hflat, hlo32, hhi32, hdx, hcx, hsi, hax, hA, h8, ?_, ?_, hacc⟩
        · show (s.regs.r10.toBitVec + 1#64).toNat ≤ ks.length
          rw [hj1]; omega
        · show (ks.take (s.regs.r10.toBitVec + 1#64).toNat).all NestFieldKind.flat = true
          rw [hj1, all_take_succ _ ks _ hlt, hta, hfk]
          rfl
      · show SepProp.Satisfies _ m
        refine Satisfies.mono ?_ hm
        unfold CM
        rw [ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r10.toBitVec _ hltm, hget]
        xent
      · show _ < _
        rw [hj1]
        omega
    ·
      have hnf : NestFieldKind.flat ks[s.regs.r10.toBitVec.toNat] = false :=
        ConLecheX86.Prove.F11.NestN.Nctx.kind_not_flat_of_byte _ (by assumption) (by assumption) (by assumption)
      have hksf : ks.all NestFieldKind.flat = false := by
        rcases hq : ks.all NestFieldKind.flat with _ | _
        · rfl
        · rw [List.all_eq_true] at hq
          rw [hq _ (List.getElem_mem hlt)] at hnf
          exact absurd hnf (by decide)
      have hfc : flatCode g.outs = 0 := by
        rw [show flatCode g.outs = ConLecheX86.Prove.F11.NestN.Nctx.flatCode g.outs from rfl, flatCode_flatten, hflat,
          List.all_append, List.all_cons]
        simp [hksf]
      obtain ⟨hrsp40, hrbx, hr14, hr15, hdf0, hkept, hS, hB, ⟨s0, hs0rsp, hs0args, hs0acc⟩,
        hal16⟩ := hfr
      have hwX : WrOK (a.a.X + 120#64) 8 := pos_acc_kflat T hs0acc
      have harea : StackArea a.lo s0.regs.rsp.toBitVec := hs0acc.2.2.2
      rw [hs0rsp] at harea
      obtain ⟨hlo1, hlo2, hstkw⟩ := harea
      obtain ⟨⟨-, -, -, -, -, -, hneed, -⟩, -⟩ := hs0args
      rw [hs0rsp] at hneed
      have hn48 : 48 ≤ (posSig nd).need := by simp only [posSig]; omega
      have hneed' : a.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
      have hnw40 : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
        have h1 := s.regs.rsp.toBitVec.isLt
        have h3 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
          rw [hrsp40, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hstk48 : X86WP.RdOK s.regs.rsp.toBitVec 48 := by
        refine X86WP.RdOK.within_wr hstkw ?_
        have h1 := s.regs.rsp.toBitVec.isLt
        have h2 := a.lo.isLt
        have h3 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
          rw [hrsp40, BitVec.toNat_add, BitVec.toNat_ofNat]
        have h4 : (s.regs.rsp.toBitVec - a.lo).toNat =
            (2 ^ 64 - a.lo.toNat + s.regs.rsp.toBitVec.toNat) % 2 ^ 64 := by
          rw [BitVec.toNat_sub]
        show (s.regs.rsp.toBitVec - a.lo).toNat + 48 ≤ t.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat
        omega
      rw [← hrbx] at hwX
      rw [← hget, ← ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r10.toBitVec _ hltm, ← hrbx]
      xrun hk
      xend
      obtain ⟨hmod0, himg0, hb1, hb2, hlen, hns0, henv0⟩ := hinv
      have hzero : (0#64 : BitVec 64) = BitVec.ofNat 64 (flatCode g.outs) := by rw [hfc]
      have houts : OutsCells g.O A ∗ (s.regs.rsi.toBitVec ↦₆₄* [w0, s.regs.r9.toBitVec]) ∗
          (ConLecheX86.Prove.F9.pointsToWords32RO s.regs.r9.toBitVec
            (ks.map fun k => BitVec.ofNat 32 (nkCode k))) ∗
          OutsCells (s.regs.rsi.toBitVec + 16#64) B ⊢ OutsCells g.O g.outs.flatten := by
        rw [hflat]
        exact ConLecheX86.Prove.F11.NestN.Nctx.outs_close g.O s.regs.rsi.toBitVec s.regs.r9.toBitVec w0 ks cl A B hsi hlo32 hhi32 hacc
      rw [hrbx, hzero] at hm
      refine pos_ret T g g.rt s.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec
        t.regs.r12.toBitVec t.regs.r13.toBitVec hrsp40 (by omega) (by omega) hb1 (hlen ▸ hb2) hns0 henv0 hlen
        ?_ hdf0 ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩ hkept ?_ hmod0 himg0
        (Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left houts) hm)
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [hrsp40, BitVec.add_assoc]
        rfl
      · show (0#64 : BitVec 64).toNat = flatCode g.outs
        rw [hfc]
        rfl
    ·
      have hfk : NestFieldKind.flat ks[s.regs.r10.toBitVec.toNat] = true :=
        ConLecheX86.Prove.F11.NestN.Nctx.kind_flat_of_byte _ _ (by assumption)
          (by first
            | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      xcut (Cut.kind g A (ks, cl) B w0)
      · refine ⟨hfr, hinv, hflat, hlo32, hhi32, hdx, hcx, hsi, hax, hA, h8, ?_, ?_, hacc⟩
        · show (s.regs.r10.toBitVec + 1#64).toNat ≤ ks.length
          rw [hj1]; omega
        · show (ks.take (s.regs.r10.toBitVec + 1#64).toNat).all NestFieldKind.flat = true
          rw [hj1, all_take_succ _ ks _ hlt, hta, hfk]
          rfl
      · show SepProp.Satisfies _ m
        refine Satisfies.mono ?_ hm
        unfold CM
        rw [ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r10.toBitVec _ hltm, hget]
        xent
      · show _ < _
        rw [hj1]
        omega
  ·
    have hult : s.regs.r10.toBitVec.ult s.regs.r8.toBitVec = false := by assumption
    have hr10 : ¬ (s.regs.r10.toBitVec.toNat < s.regs.r8.toBitVec.toNat) := by
      simpa [BitVec.ult] using hult
    have hjm : s.regs.r10.toBitVec.toNat = ks.length :=
      Nat.le_antisymm h10 (h8 ▸ Nat.not_lt.mp hr10)
    have hall : ks.all NestFieldKind.flat = true := by
      rw [hjm, List.take_length] at hta; exact hta
    xcut (Cut.ctor g (A ++ [(ks, cl)]) B)
    · refine ⟨hfr, hinv, ?_, ?_, hcx, ?_, hax, ?_⟩
      · rw [hflat]; simp
      · rw [hdx1]; simp
      · show s.regs.rsi.toBitVec + 16#64 = _
        rw [hsi, show (A ++ [(ks, cl)]).length = A.length + 1 by simp]
        exact ConLecheX86.Prove.F11.NestN.Nctx.outs_addr_succ g.O A.length
      · simp only [List.all_append, List.all_cons, List.all_nil, hA, hall, Bool.and_true,
          Bool.true_and]
    · show SepProp.Satisfies _ m
      refine Satisfies.mono ?_ hm
      refine SepProp.entails_trans ?_ (cm_mono T a R ra t _ g.x g.φ g.rt
        g.kf g.ns g.O
        (ConLecheX86.Prove.F11.NestN.Nctx.outs_next g.O s.regs.rsi.toBitVec s.regs.r9.toBitVec w0 ks cl A B hsi hlo32 hhi32 hacc))
      unfold CM
      xent
    · show _ < _
      have := s.regs.rcx.toBitVec.isLt
      rw [hdx1]
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem r_ctor {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : PG T) (A B : List (List NestFieldKind × Handle)) :
    (ConLecheX86.F2.Prove.F11.NestN.Nctx.cuts T nd a R ra t).Region ((posC T nd).Outcome 0 a R ra t) (.ctor g A B) := by
  xenter hk
  obtain ⟨hfr, hinv, hflat, hdx, hcx, hsi, hax, hA⟩ := hpre
  xrun hk
  ·
    have hult : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have hlt : s.regs.rdx.toBitVec.toNat < s.regs.rcx.toBitVec.toNat := by
      simpa [BitVec.ult] using hult
    rcases B with _ | ⟨⟨ks, cl⟩, B'⟩
    · exfalso
      rw [hdx, hcx, hflat] at hlt
      simp at hlt
    · refine wpS_conseq (M' := fun m => ∃ w0 kp : BitVec 64,
        ((lo32 [w0, kp] 0).toNat = cl ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧
          WrOK kp (4 * ks.length)) ∧
        m ⊨ CM T a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt
          g.kf g.ns g.O
          (OutsCells g.O A ∗ (s.regs.rsi.toBitVec ↦₆₄* [w0, kp]) ∗
            ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
            OutsCells (s.regs.rsi.toBitVec + 16#64) B')) ?_ ?_
      · intro m hm'
        have hx := Satisfies.mono
          (by simp only [cm_split]; exact ConLecheX86.Prove.F11.NestN.Nctx.peel_ent _ _ _ _ _ _) hm'
        rw [ConLecheX86.Prove.F11.NestN.Nctx.satisfies_sepExists] at hx
        obtain ⟨w0, hx⟩ := hx
        rw [ConLecheX86.Prove.F11.NestN.Nctx.satisfies_sepExists] at hx
        obtain ⟨kp, hx⟩ := hx
        rw [ConLecheX86.Prove.F11.NestN.Nctx.satisfies_pure_sepConj] at hx
        exact ⟨w0, kp, hx.1, by simp only [cm_split]; exact hx.2⟩
      · refine wpS_exists fun w0 => wpS_exists fun kp => ?_
        by_cases hφ : (lo32 [w0, kp] 0).toNat = cl ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧
            WrOK kp (4 * ks.length)
        · obtain ⟨hlo32, hhi32, hacc⟩ := hφ
          refine wpS_conseq (fun m hm' => hm'.2) ?_
          obtain ⟨s0, hs0rsp, hs0args, hs0acc⟩ := hfr.2.2.2.2.2.2.2.2.1
          have hroom : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hs0acc.2.1.2.2.2
          have hrok : IbRoomOK a.rb g.rt a.rl := hinv.2.1.2.2.2.2.2.2.2
          have hb1 : a.rt.toNat ≤ g.O.toNat := hinv.2.2.1
          have hb2 : g.O.toNat + 16 * g.outs.flatten.length ≤ g.rt.toNat := hinv.2.2.2.1
          have hAlt : A.length < g.outs.flatten.length := by rw [hflat]; simp
          have hOacc : WrOK g.O (16 * g.outs.flatten.length) := by
            refine WrOK.within hroom ?_
            have h1 := g.O.isLt
            have h2 := a.rt.isLt
            have h4 : (g.O - a.rt).toNat = (2 ^ 64 - a.rt.toNat + g.O.toNat) % 2 ^ 64 := by
              rw [BitVec.toNat_sub]
            have h5 := hrok.le2
            omega
          have hrsiacc : X86WP.RdOK s.regs.rsi.toBitVec 16 := by
            refine X86WP.RdOK.within_wr hOacc ?_
            have h1 := g.O.isLt
            have h8 := g.rt.isLt
            have h6 : (s.regs.rsi.toBitVec - g.O).toNat =
                (2 ^ 64 - g.O.toNat + s.regs.rsi.toBitVec.toNat) % 2 ^ 64 := by
              rw [BitVec.toNat_sub]
            have h7 : s.regs.rsi.toBitVec.toNat = (g.O.toNat + 16 * A.length) % 2 ^ 64 := by
              rw [hsi, BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            omega
          unfold CM
          rw [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_cons,
            X86WP.Heap.pointsToWords64_nil, sepConj_emp]
          xrun hk
          xcut (Cut.kind g A (ks, cl) B' w0)
          · refine ⟨hfr, hinv, hflat, hlo32, hhi32, hdx, hcx, hsi, hax, hA, ?_, ?_, ?_, hacc⟩
            · have h32 : (BitVec.setWidth 32 (w0 >>> 32) : BitVec 32).toNat < 2 ^ 32 :=
                (BitVec.setWidth 32 (w0 >>> 32)).isLt
              have he : (BitVec.setWidth 32 (w0 >>> 32) : BitVec 32).toNat = ks.length := hhi32
              show (BitVec.setWidth 64 (BitVec.setWidth 32 (w0 >>> 32))).toNat = ks.length
              rw [BitVec.toNat_setWidth]
              omega
            · show (0#64 : BitVec 64).toNat ≤ ks.length
              exact Nat.zero_le _
            · show (ks.take (0#64 : BitVec 64).toNat).all NestFieldKind.flat = true
              rfl
          · show SepProp.Satisfies _ m
            refine Satisfies.mono ?_ hm
            unfold CM
            rw [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_cons,
              X86WP.Heap.pointsToWords64_nil, sepConj_emp]
            xent
          · show _ < _
            have h8 := s.regs.r8.toBitVec.isLt
            show (s.regs.rcx.toBitVec.toNat - s.regs.rdx.toBitVec.toNat) * (2 ^ 64 + 1) +
              ((BitVec.setWidth 64 (BitVec.setWidth 32 (w0 >>> 32))).toNat - (0#64 : BitVec 64).toNat)
              < (s.regs.rcx.toBitVec.toNat - s.regs.rdx.toBitVec.toNat) * (2 ^ 64 + 1) + 2 ^ 64
            have h32 : (BitVec.setWidth 64 (BitVec.setWidth 32 (w0 >>> 32)) : BitVec 64).toNat
                < 2 ^ 64 := (BitVec.setWidth 64 (BitVec.setWidth 32 (w0 >>> 32))).isLt
            omega
        · exact fun m hm' => absurd hm'.1 hφ
  ·
    unfold CM at hmem ⊢
    have hult : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have hge : ¬ (s.regs.rdx.toBitVec.toNat < s.regs.rcx.toBitVec.toNat) := by
      simpa [BitVec.ult] using hult
    have hBnil : B = [] := by
      have hl : g.outs.flatten.length = A.length + B.length := by rw [hflat, List.length_append]
      rw [hdx, hcx] at hge
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hBnil
    have hfA : g.outs.flatten = A := by rw [hflat, List.append_nil]
    have hfc : flatCode g.outs = 1 := by
      rw [show flatCode g.outs = ConLecheX86.Prove.F11.NestN.Nctx.flatCode g.outs from rfl, flatCode_flatten, hfA, hA]
      rfl
    obtain ⟨hmod0, himg0, hb1, hb2, hlen, hns0, henv0⟩ := hinv
    obtain ⟨hrsp40, hrbx, hr14, hr15, hdf0, hkept, hS, hB, ⟨s0, hs0rsp, hs0args, hs0acc⟩,
      hal16⟩ := hfr
    have hwX : WrOK (a.a.X + 120#64) 8 := pos_acc_kflat T hs0acc
    have harea : StackArea a.lo s0.regs.rsp.toBitVec := hs0acc.2.2.2
    rw [hs0rsp] at harea
    obtain ⟨hlo1, hlo2, hstkw⟩ := harea
    obtain ⟨⟨-, -, -, -, -, -, hneed, -⟩, -⟩ := hs0args
    rw [hs0rsp] at hneed
    have hn48 : 48 ≤ (posSig nd).need := by simp only [posSig]; omega
    have hneed' : a.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
    have hnw40 : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
      have h1 := s.regs.rsp.toBitVec.isLt
      have h3 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
        rw [hrsp40, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hstk48 : X86WP.RdOK s.regs.rsp.toBitVec 48 := by
      refine X86WP.RdOK.within_wr hstkw ?_
      have h2 := a.lo.isLt
      have h4 : (s.regs.rsp.toBitVec - a.lo).toNat =
          (2 ^ 64 - a.lo.toNat + s.regs.rsp.toBitVec.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_sub]
      show (s.regs.rsp.toBitVec - a.lo).toNat + 48 ≤ t.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat
      omega
    rw [← hrbx] at hwX
    rw [← hrbx]
    xrun hk
    xend
    have hzero : s.regs.rax.toBitVec = BitVec.ofNat 64 (flatCode g.outs) := by
      rw [hfc, hax]
    have houts : OutsCells g.O A ∗ OutsCells s.regs.rsi.toBitVec []
        ⊢ OutsCells g.O g.outs.flatten := by
      rw [hfA, outsCells_nil, sepConj_emp]
      exact SepProp.entails_refl _
    rw [hrbx, hzero] at hm
    refine pos_ret T g g.rt s.regs.rsp.toBitVec t.regs.rbx.toBitVec t.regs.rbp.toBitVec
      t.regs.r12.toBitVec t.regs.r13.toBitVec hrsp40 (by omega) (by omega) hb1 (hlen ▸ hb2) hns0 henv0 hlen
      ?_ hdf0 ⟨rfl, rfl, rfl, rfl, hr14, hr15⟩ hkept ?_ hmod0 himg0
      (Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left houts) hm)
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hrsp40, BitVec.add_assoc]
      rfl
    · show s.regs.rax.toBitVec.toNat = flatCode g.outs
      rw [hzero, hfc]
      rfl

theorem code_eq_text_f2 : code = ConLecheX86.Text.F2.fn.ib_check_positivity := by rfl

end ConLecheX86.F2.Prove.F11.NestN.Nctx
