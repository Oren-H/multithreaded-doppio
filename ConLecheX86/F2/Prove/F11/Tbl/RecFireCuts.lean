import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F11.StreamRO
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Tbl.RecFireCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

/-! ## Small facts -/

def KRest (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept

/-- The arena units out of the knot's cells. -/
theorem kcells_at {V : ConLecheX86.F2.Prove.F7.KView} {S B B' : BitVec 64} {x : ConLecheX86.F2.Prove.F7.KImg V}
    (h : B' = B) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = X86WP.Heap.pointsToWords32 B' x.img.us ∗ KRest V S B x := by
  subst h; unfold ConLecheX86.F2.Prove.F7.KCells StoreCells2 KRest; simp only [sepConj_assoc]

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- `nI = mI - rP` (Nat). -/
abbrev nIOf (a : IArgs T RfA) : Nat := a.a.rc.mI - a.a.rc.rP

/-- The ghost of the `.plain` exit: the model state, the image, the fuel word, the room's top. -/
structure PG where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

structure NG where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  σ1 : RState
  lvls : List Handle
  args : List Handle
  us : Handle
  dom : Handle
  fr : BitVec 64
  ps : List Handle
  j : Nat

inductive Cut | entry | plain (g : PG T) | lev (g : NG T) | levpad (g : NG T) | pin (g : NG T)
  | pinpad (g : NG T) | done (g : NG T)

/-- The pins' count `npins = |args| - nI`. -/
abbrev NG.np (a : IArgs T RfA) (g : NG T) : Nat := g.args.length - nIOf T a

abbrev NG.fb (a : IArgs T RfA) (g : NG T) : Nat := ConLecheX86.Prove.F11.Tbl.RecFire.fbOf g.lvls.length (g.np T a)

/-- The u32 cells after word 0 at the levels' pad. -/
abbrev NG.D1 (g : NG T) : List (BitVec 32) := u32s g.lvls ++ ConLecheX86.Prove.F11.Tbl.RecFire.pad1 g.lvls.length

/-- The u32 cells after word 0 at the pins' loop head. -/
abbrev NG.D2 (a : IArgs T RfA) (g : NG T) : List (BitVec 32) :=
  g.D1 T ++ (BitVec.ofNat 32 (g.np T a) :: u32s g.ps)

/-- The facts of every cut after the prologue. -/
def Base (nd : Nat) (a : IArgs T RfA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (recFireC T nd).args a s0 ∧ (recFireC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The progress of the model and the image: what the post asks of them. -/
def Prog (a : IArgs T RfA) (σ : RState) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) : Prop :=
  KRep T.V a.fe x σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ a.σ.store.Ext σ.store ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ.store a.x.img x.img ∧
    a.rt.toNat ≤ rt.toNat ∧ IbRoomOK a.rb rt a.rl

/-- The facts of the `.nested` path. -/
def NFacts (a : IArgs T RfA) (g : NG T) : Prop :=
  Prog T a g.σ g.x g.φ g.rt ∧ a.σ.store.Ext g.σ1.store ∧ g.σ1.store.Ext g.σ.store ∧
    @getAppArgs RState T.I coreWalkFuel g.dom g.σ1 = .ok (g.args, g.σ1) ∧ LiveE g.σ1.store g.dom ∧
    g.σ1.store.viewLs? g.us = some g.lvls ∧ (∀ h ∈ g.args, LiveE g.σ1.store h) ∧
    (∀ h ∈ g.ps, LiveE g.σ.store h) ∧ g.args.length < 2 ^ 32 ∧ g.lvls.length < 2 ^ 32 ∧
    a.rt.toNat ≤ g.fr.toNat ∧ g.fr.toNat % 8 = 0 ∧ g.fr.toNat + g.fb T a ≤ a.rl.toNat ∧
    g.fr.toNat + g.fb T a ≤ g.rt.toNat

/-- The model's run is done but for the pins after `g.ps`. -/
abbrev NRun (a : IArgs T RfA) (g : NG T) : Prop :=
  DoneP (@recFireF2 RState T.I a.a.p a.a.rc a.σ) g.lvls (g.args.take (g.np T a)) (@exprDropVarsF2 RState T.I (nIOf T a))
    g.ps g.σ

/-- The knot's and the room's cells, the stack below `r` and the caller's frame. -/
def Rest (a : IArgs T RfA) (R : SepProp) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (r : BitVec 64) : SepProp :=
  KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

def Loc3 (a : IArgs T RfA) (g : NG T) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ BitVec.ofNat 64 (nIOf T a)) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 (g.np T a)) ∗ ((r + 16#64) ↦₆₄ g.fr)

def cuts (nd : Nat) (a : IArgs T RfA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_rec_fire" | .plain _ => "ib_rec_fire__plain" | .lev _ => "ib_rec_fire__lev"
    | .levpad _ => "ib_rec_fire__levpad" | .pin _ => "ib_rec_fire__pin" | .pinpad _ => "ib_rec_fire__pinpad"
    | .done _ => "ib_rec_fire__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (recFireC T nd).args a s ∧ (recFireC T nd).acc a s
    | .plain g => fun s => Base T nd a t s ∧ Prog T a g.σ g.x g.φ g.rt ∧
        @recFireF2 RState T.I a.a.p a.a.rc a.σ = .ok (.plain, g.σ)
    | .lev g => fun s => Base T nd a t s ∧ NFacts T a g ∧ NRun T a g ∧ g.ps = [] ∧ g.σ = g.σ1 ∧
        g.j ≤ g.lvls.length ∧ g.rt.toNat = g.fr.toNat + g.fb T a ∧
        s.regs.rcx.toBitVec.toNat = g.lvls.length - g.j ∧
        (s.regs.rdx.toBitVec - s.regs.r15.toBitVec).toNat = 4 * (g.us + 4) + 4 * g.j ∧
        s.regs.r8.toBitVec = g.fr + 8#64 + BitVec.ofNat 64 (4 * g.j) ∧
        s.regs.rbp.toBitVec.toNat = g.dom ∧ s.regs.r13.toBitVec.toNat = g.args.length
    | .levpad g => fun s => Base T nd a t s ∧ NFacts T a g ∧ NRun T a g ∧ g.ps = [] ∧ g.σ = g.σ1 ∧
        g.rt.toNat = g.fr.toNat + g.fb T a ∧
        s.regs.r8.toBitVec = g.fr + 8#64 + BitVec.ofNat 64 (4 * (g.D1 T).length) ∧
        s.regs.rbp.toBitVec.toNat = g.dom ∧ s.regs.r13.toBitVec.toNat = g.args.length
    | .pin g => fun s => Base T nd a t s ∧ NFacts T a g ∧ NRun T a g ∧ g.ps.length ≤ g.np T a ∧
        s.regs.r12.toBitVec = g.fr + 8#64 + BitVec.ofNat 64 (4 * (g.D2 T a).length) ∧
        s.regs.rbx.toBitVec = g.fr + BitVec.ofNat 64 (g.fb T a) + BitVec.ofNat 64 (4 * g.ps.length) ∧
        (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat + round8 (4 * g.args.length) ≤ g.rt.toNat ∧ 0 < g.np T a
    | .pinpad g => fun s => Base T nd a t s ∧ NFacts T a g ∧ g.ps.length = g.np T a ∧
        @recFireF2 RState T.I a.a.p a.a.rc a.σ = .ok (.nested g.lvls g.ps, g.σ) ∧
        g.rt.toNat = g.fr.toNat + g.fb T a ∧
        s.regs.r12.toBitVec = g.fr + 8#64 + BitVec.ofNat 64 (4 * (g.D2 T a).length)
    | .done g => fun s => Base T nd a t s ∧ NFacts T a g ∧ g.ps.length = g.np T a ∧
        @recFireF2 RState T.I a.a.p a.a.rc a.σ = .ok (.nested g.lvls g.ps, g.σ) ∧
        g.rt.toNat = g.fr.toNat + g.fb T a
  mem
    | .entry => fun s => SepProp.Satisfies (ROCells a.a.R ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .plain g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ConLecheX86.Prove.F11.Tbl.RecFire.Saved t ra s.regs.rsp.toBitVec ∗ memRegion s.regs.rsp.toBitVec 40 ∗
        memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ Rest T a R g.x g.φ g.rt s.regs.rsp.toBitVec)
    | .lev g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ConLecheX86.Prove.F11.Tbl.RecFire.Saved t ra s.regs.rsp.toBitVec ∗ Loc3 T a g s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec + 24#64) 16 ∗ memRegion a.rt (g.fr.toNat - a.rt.toNat) ∗
        (g.fr ↦₆₄ ConLecheX86.Prove.F11.Tbl.RecFire.w0Of g.lvls.length) ∗ IbList (g.fr + 8#64) (u32s (g.lvls.take g.j)) ∗
        memRegion s.regs.r8.toBitVec (g.fb T a - 8 - 4 * g.j) ∗ Rest T a R g.x g.φ g.rt s.regs.rsp.toBitVec)
    | .levpad g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ConLecheX86.Prove.F11.Tbl.RecFire.Saved t ra s.regs.rsp.toBitVec ∗ Loc3 T a g s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec + 24#64) 16 ∗ memRegion a.rt (g.fr.toNat - a.rt.toNat) ∗
        (g.fr ↦₆₄ ConLecheX86.Prove.F11.Tbl.RecFire.w0Of g.lvls.length) ∗ IbList (g.fr + 8#64) (g.D1 T) ∗
        memRegion s.regs.r8.toBitVec (g.fb T a - 8 - 4 * (g.D1 T).length) ∗
        Rest T a R g.x g.φ g.rt s.regs.rsp.toBitVec)
    | .pin g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ConLecheX86.Prove.F11.Tbl.RecFire.Saved t ra s.regs.rsp.toBitVec ∗ Loc3 T a g s.regs.rsp.toBitVec ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ (g.fr + BitVec.ofNat 64 (g.fb T a))) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (g.np T a - g.ps.length)) ∗
        memRegion a.rt (g.fr.toNat - a.rt.toNat) ∗
        (g.fr ↦₆₄ ConLecheX86.Prove.F11.Tbl.RecFire.w0Of g.lvls.length) ∗ IbList (g.fr + 8#64) (g.D2 T a) ∗
        memRegion s.regs.r12.toBitVec (g.fb T a - 8 - 4 * (g.D2 T a).length) ∗
        IbList (g.fr + BitVec.ofNat 64 (g.fb T a)) (u32s g.args) ∗
        memRegion (g.fr + BitVec.ofNat 64 (g.fb T a) + BitVec.ofNat 64 (4 * g.args.length))
          (round8 (4 * g.args.length) - 4 * g.args.length) ∗
        memRegion (g.fr + BitVec.ofNat 64 (g.fb T a) + BitVec.ofNat 64 (round8 (4 * g.args.length)))
          (g.rt.toNat - ((g.fr + BitVec.ofNat 64 (g.fb T a)).toNat + round8 (4 * g.args.length))) ∗
        Rest T a R g.x g.φ g.rt s.regs.rsp.toBitVec)
    | .pinpad g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ConLecheX86.Prove.F11.Tbl.RecFire.Saved t ra s.regs.rsp.toBitVec ∗ Loc3 T a g s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec + 24#64) 16 ∗ memRegion a.rt (g.fr.toNat - a.rt.toNat) ∗
        (g.fr ↦₆₄ ConLecheX86.Prove.F11.Tbl.RecFire.w0Of g.lvls.length) ∗ IbList (g.fr + 8#64) (g.D2 T a) ∗
        memRegion s.regs.r12.toBitVec (g.fb T a - 8 - 4 * (g.D2 T a).length) ∗
        Rest T a R g.x g.φ g.rt s.regs.rsp.toBitVec)
    | .done g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ ConLecheX86.Prove.F11.Tbl.RecFire.Saved t ra s.regs.rsp.toBitVec ∗ Loc3 T a g s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec + 24#64) 16 ∗ memRegion a.rt (g.fr.toNat - a.rt.toNat) ∗
        (g.fr ↦₆₄ ConLecheX86.Prove.F11.Tbl.RecFire.w0Of g.lvls.length) ∗ IbList (g.fr + 8#64) (g.D2 T a ++ ConLecheX86.Prove.F11.Tbl.RecFire.pad2 (g.np T a)) ∗
        Rest T a R g.x g.φ g.rt s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 70
    | .plain _ => fun _ => 0
    | .lev g => fun _ => (g.lvls.length - g.j) + g.np T a + 4
    | .levpad g => fun _ => g.np T a + 3
    | .pin g => fun _ => g.np T a - g.ps.length + 2
    | .pinpad _ => fun _ => 1
    | .done _ => fun _ => 0

theorem tag_neU {us : List (BitVec 32)} {h : Nat} {v : NodeE} {c : Nat}
    (htag : (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (hb : (BitVec.setWidth 8 (us.getD h 0) == BitVec.ofNat 8 c) = false) (hc : c < 256) :
    ConLecheX86.Prove.Store.tagOf (.e v) ≠ c := by
  intro he
  have h0 : BitVec.setWidth 8 (us.getD h 0) = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, htag, he]; omega
  rw [h0] at hb; simp at hb

theorem tag_eqU {us : List (BitVec 32)} {h : Nat} {v : NodeE} {c : Nat}
    (htag : (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v))
    (hb : BitVec.setWidth 8 (us.getD h 0) = BitVec.ofNat 8 c) (hc : c < 256) :
    ConLecheX86.Prove.Store.tagOf (.e v) = c := by
  have := congrArg BitVec.toNat hb
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

end ConLecheX86.F2.Prove.F11.Tbl.RecFire
