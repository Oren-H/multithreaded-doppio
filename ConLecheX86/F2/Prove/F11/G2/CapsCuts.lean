import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.CapsCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.Caps

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

theorem code_eq_text : ConLecheX86.Prove.F11.G2.Caps.code = ConLecheX86.Text.F2.fn.ib_caps_at := by rfl

/-! ## The model -/

/-! ## Words of the room -/

/-! ## Reading the chunks -/

/-! ## The cuts -/

section Cuts

variable [XHost] (T : TierI)

/-- The ghost of a cut: the model state, the image, the fuel word, the room's top; `nz` the member's
never-zero bit; `hdr` the SHAPE header's words; `j` a loop's counter; `ws` the list words being written; `aw` the
finished `all` list; `n` the constructor count (the slot); `cb` the address of the member's first CS entry. -/
structure G where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  nz : Bool
  hdr : List (BitVec 64)
  j : Nat
  ws : List (BitVec 64)
  aw : List (BitVec 64)
  n : Nat
  cb : BitVec 64

inductive Cut (T : TierI)
  | entry
  | all (g : G T)
  | allp (g : G T)
  | alld (g : G T)
  | csz (g : G T)
  | ctp (g : G T)
  | ctd (g : G T)
  | done (g : G T)

/-- The answer at the never-zero bit `nz`. -/
abbrev capsA (a : IArgs T CapsA) (nz : Bool) : IndCapsH := ConLecheX86.Prove.F11.G2.Caps.capsV a.a.p a.a.i a.a.isRec nz

/-- The register facts of every cut after the entry (`s` the state at the cut, `t` the call's entry state): the
frame of 40 bytes below the entry's `rsp`, `rbx = p`, `rbp = i`, `r12d = isRec`, `r13 = D`, the knot registers,
the entry's arguments and access facts (at `s0`), the entry's alignment. -/
def Regs (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T CapsA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    s.regs.rbx.toBitVec = a.a.pa ∧ s.regs.rbp.toBitVec.toNat = a.a.i ∧
    (s.regs.r12.toBitVec.setWidth 32).toNat = a.a.isRec.toNat ∧ s.regs.r13.toBitVec = a.a.D ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (capsC T FA nd).args a s0 ∧ (capsC T FA nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The ghost's facts of every cut after the entry: the SHAPE header `g.hdr` at `p`, the model's run to the
answer at `g.nz` and the state `g.σ`, the image, the fuel, the room. -/
def Mdl (a : IArgs T CapsA) (g : G T) : Prop :=
  InRO a.a.R a.a.pa g.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.hdr ∧
    @blockCapsAt RState T.I a.a.p a.a.i a.a.isRec a.σ = .ok (capsA T a g.nz, g.σ) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

def cuts (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T CapsA) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_caps_at"
    | .all _ => "ib_caps_at__all"
    | .allp _ => "ib_caps_at__allp"
    | .alld _ => "ib_caps_at__alld"
    | .csz _ => "ib_caps_at__csz"
    | .ctp _ => "ib_caps_at__ctp"
    | .ctd _ => "ib_caps_at__ctd"
    | .done _ => "ib_caps_at__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (capsC T FA nd).args a s ∧ (capsC T FA nd).acc a s
    | .all g => fun s => Regs T FA nd a t s ∧ Mdl T a g ∧ g.rt = a.rt
    | .allp g => fun s => Regs T FA nd a t s ∧ Mdl T a g ∧
        s.regs.rax.toBitVec = a.rt ∧ g.rt.toNat = a.rt.toNat + 8 * g.ws.length ∧
        g.ws.length = (a.a.p.members.length + 2) / 2 ∧ (u32At g.ws 0).toNat = a.a.p.members.length ∧
        (∀ l, l < g.j → (u32At g.ws (l + 1)).toNat = a.a.p.memberNames.getD l 0) ∧
        g.j < a.a.p.members.length ∧ s.regs.rsi.toBitVec = ConLecheX86.Prove.F11.G2.shMembers g.hdr + BitVec.ofNat 64 (40 * g.j) ∧
        s.regs.rdx.toBitVec.toNat = g.j ∧ s.regs.rcx.toBitVec.toNat = a.a.p.members.length
    | .alld g => fun s => Regs T FA nd a t s ∧ Mdl T a g ∧
        s.regs.rax.toBitVec = a.rt ∧ LpsAt a.a.p.memberNames g.aw ∧ g.rt.toNat = a.rt.toNat + 8 * g.aw.length
    | .csz g => fun s => Regs T FA nd a t s ∧ Mdl T a g ∧
        LpsAt a.a.p.memberNames g.aw ∧ g.rt.toNat = a.rt.toNat + 8 * g.aw.length ∧
        s.regs.rdi.toBitVec = BitVec.ofNat 64 g.n ∧ g.n = (capsA T a g.nz).ctors.length ∧ g.n < 2 ^ 32
    | .ctp g => fun s => Regs T FA nd a t s ∧ Mdl T a g ∧
        LpsAt a.a.p.memberNames g.aw ∧ g.n = (capsA T a g.nz).ctors.length ∧ g.n < 2 ^ 32 ∧
        s.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (8 * g.aw.length) ∧
        g.rt.toNat = a.rt.toNat + 8 * g.aw.length + 8 * g.ws.length ∧
        g.ws.length = (g.n + 2) / 2 ∧ (u32At g.ws 0).toNat = g.n ∧
        (∀ l, l < g.j → (u32At g.ws (l + 1)).toNat = (capsA T a g.nz).ctors.getD l 0) ∧
        g.j < g.n ∧ a.a.i < a.a.p.members.length ∧ s.regs.rsi.toBitVec = g.cb + BitVec.ofNat 64 (24 * g.j) ∧
        (∀ j', j' < g.n → ∃ cw, InRO a.a.R (g.cb + BitVec.ofNat 64 (24 * j')) cw ∧ cw.length = 3 ∧
          (lo32 cw 0).toNat = (capsA T a g.nz).ctors.getD j' 0) ∧
        s.regs.rdx.toBitVec.toNat = g.j ∧ s.regs.rcx.toBitVec.toNat = g.n
    | .ctd g => fun s => Regs T FA nd a t s ∧ Mdl T a g ∧
        LpsAt a.a.p.memberNames g.aw ∧ LpsAt (capsA T a g.nz).ctors g.ws ∧
        g.n = (capsA T a g.nz).ctors.length ∧ g.n < 2 ^ 32 ∧
        s.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (8 * g.aw.length) ∧
        g.rt.toNat = a.rt.toNat + 8 * g.aw.length + 8 * g.ws.length
    | .done g => fun s => Regs T FA nd a t s ∧ Mdl T a g ∧
        LpsAt a.a.p.memberNames g.aw ∧ LpsAt (capsA T a g.nz).ctors g.ws ∧
        g.rt.toNat = a.rt.toNat + 8 * g.aw.length + 8 * g.ws.length
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((capsC T FA nd).pre a t.noMem ∗ R))
    | .all g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.r13.toBitVec ↦₆₄ BitVec.ofNat 64 (4 + 2 ^ 17 * g.nz.toNat)) ∗
        ((s.regs.r13.toBitVec + 24#64) ↦₆₄ capsW3 (capsA T a g.nz)) ∗
        memRegion (s.regs.r13.toBitVec + 32#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 40#64) 8 ∗
        memRegion (s.regs.r13.toBitVec + 48#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 56#64) 8 ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .allp g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.r13.toBitVec ↦₆₄ BitVec.ofNat 64 (4 + 2 ^ 17 * g.nz.toNat)) ∗
        ((s.regs.r13.toBitVec + 24#64) ↦₆₄ capsW3 (capsA T a g.nz)) ∗
        memRegion (s.regs.r13.toBitVec + 32#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 40#64) 8 ∗
        memRegion (s.regs.r13.toBitVec + 48#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 56#64) 8 ∗
        (s.regs.rax.toBitVec ↦₆₄* g.ws) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .alld g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.r13.toBitVec ↦₆₄ BitVec.ofNat 64 (4 + 2 ^ 17 * g.nz.toNat)) ∗
        ((s.regs.r13.toBitVec + 24#64) ↦₆₄ capsW3 (capsA T a g.nz)) ∗
        memRegion (s.regs.r13.toBitVec + 32#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 40#64) 8 ∗
        memRegion (s.regs.r13.toBitVec + 48#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 56#64) 8 ∗
        (a.rt ↦₆₄* g.aw) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .csz g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.r13.toBitVec ↦₆₄ BitVec.ofNat 64 (4 + 2 ^ 17 * g.nz.toNat)) ∗
        ((s.regs.r13.toBitVec + 24#64) ↦₆₄ capsW3 (capsA T a g.nz)) ∗
        ((s.regs.r13.toBitVec + 32#64) ↦₆₄ a.rt) ∗ memRegion (s.regs.r13.toBitVec + 40#64) 8 ∗
        memRegion (s.regs.r13.toBitVec + 48#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 56#64) 8 ∗
        (a.rt ↦₆₄* g.aw) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .ctp g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.n) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.r13.toBitVec ↦₆₄ BitVec.ofNat 64 (4 + 2 ^ 17 * g.nz.toNat)) ∗
        ((s.regs.r13.toBitVec + 24#64) ↦₆₄ capsW3 (capsA T a g.nz)) ∗
        ((s.regs.r13.toBitVec + 32#64) ↦₆₄ a.rt) ∗ memRegion (s.regs.r13.toBitVec + 40#64) 8 ∗
        memRegion (s.regs.r13.toBitVec + 48#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 56#64) 8 ∗
        (a.rt ↦₆₄* g.aw) ∗ (s.regs.rax.toBitVec ↦₆₄* g.ws) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .ctd g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.n) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.r13.toBitVec ↦₆₄ BitVec.ofNat 64 (4 + 2 ^ 17 * g.nz.toNat)) ∗
        ((s.regs.r13.toBitVec + 24#64) ↦₆₄ capsW3 (capsA T a g.nz)) ∗
        ((s.regs.r13.toBitVec + 32#64) ↦₆₄ a.rt) ∗ memRegion (s.regs.r13.toBitVec + 40#64) 8 ∗
        memRegion (s.regs.r13.toBitVec + 48#64) 8 ∗ memRegion (s.regs.r13.toBitVec + 56#64) 8 ∗
        (a.rt ↦₆₄* g.aw) ∗ ((a.rt + BitVec.ofNat 64 (8 * g.aw.length)) ↦₆₄* g.ws) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .done g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.n) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.r13.toBitVec ↦₆₄ capsW0 (capsA T a g.nz)) ∗
        ((s.regs.r13.toBitVec + 24#64) ↦₆₄ capsW3 (capsA T a g.nz)) ∗
        ((s.regs.r13.toBitVec + 32#64) ↦₆₄ a.rt) ∗
        ((s.regs.r13.toBitVec + 40#64) ↦₆₄ (a.rt + BitVec.ofNat 64 (8 * g.aw.length))) ∗
        ((s.regs.r13.toBitVec + 48#64) ↦₆₄ 0#64) ∗ ((s.regs.r13.toBitVec + 56#64) ↦₆₄ 0#64) ∗
        (a.rt ↦₆₄* g.aw) ∗ ((a.rt + BitVec.ofNat 64 (8 * g.aw.length)) ↦₆₄* g.ws) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 8 * ConLecheX86.Prove.F11.G2.Caps.MB
    | .all _ => fun _ => 7 * ConLecheX86.Prove.F11.G2.Caps.MB
    | .allp g => fun _ => 6 * ConLecheX86.Prove.F11.G2.Caps.MB + (a.a.p.members.length - g.j)
    | .alld _ => fun _ => 5 * ConLecheX86.Prove.F11.G2.Caps.MB
    | .csz _ => fun _ => 4 * ConLecheX86.Prove.F11.G2.Caps.MB
    | .ctp g => fun _ => 3 * ConLecheX86.Prove.F11.G2.Caps.MB + (g.n - g.j)
    | .ctd _ => fun _ => 2 * ConLecheX86.Prove.F11.G2.Caps.MB
    | .done _ => fun _ => ConLecheX86.Prove.F11.G2.Caps.MB

end Cuts

end ConLecheX86.F2.Prove.F11.G2.Caps
