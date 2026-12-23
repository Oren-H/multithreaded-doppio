import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86.Prove.Walk.Wrap

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Cap16.ZeroSide

/-! ## The state-block offsets this text reads and writes -/

abbrev oArenaTop : BitVec 64 := 72#64
abbrev oArenaLimit : BitVec 64 := 80#64
abbrev oWalkGen : BitVec 64 := 532#64
abbrev oXrecTop : BitVec 64 := 552#64
/-- `S_XMAP_MASK`, read. -/
abbrev oXmapMask : BitVec 64 := 560#64
abbrev oXmapCount : BitVec 64 := 576#64
/-- `S_PAIR_MASK`, read. -/
abbrev oPairMask : BitVec 64 := 592#64
/-- `S_RULET_MASK`, read. -/
abbrev oRuletMask : BitVec 64 := 608#64
/-- `S_LEQV_MASK`, read. -/
abbrev oLeqvMask : BitVec 64 := 624#64
/-- `S_INST_MASK`, read. -/
abbrev oInstMask : BitVec 64 := 640#64
abbrev oPnN : BitVec 64 := 848#64
abbrev oPnNext : BitVec 64 := 856#64
/-- `S_XMAP_BASE`, read. -/
abbrev oXmapBase : BitVec 64 := 880#64
/-- `S_XREC_BASE`, read. -/
abbrev oXrecBase : BitVec 64 := 888#64
/-- `S_PAIR_BASE`, read. -/
abbrev oPairBase : BitVec 64 := 896#64
/-- `S_RULET_BASE`, read. -/
abbrev oRuletBase : BitVec 64 := 904#64
/-- `S_LEQV_BASE`, read. -/
abbrev oLeqvBase : BitVec 64 := 912#64
/-- `S_INST_BASE`, read. -/
abbrev oInstBase : BitVec 64 := 920#64
/-- `S_WALK_BASE`, read (by `walk_wrap`). -/
abbrev oWalkBase : BitVec 64 := 928#64
abbrev oScrBase : BitVec 64 := 2048#64
abbrev oFlushN : BitVec 64 := 2096#64
/-- `S_XREC_LIMIT`, read. -/
abbrev oXrecLimit : BitVec 64 := 2152#64
abbrev oArenaEnd : BitVec 64 := 2192#64

variable [XHost]

/-! ## `cap_zero_words`: the leaf -/

/-- The ghost values of a call of `cap_zero_words`: the region's address and its words at the entry. -/
structure ZwArgs where
  /-- `rdi` at the entry: the region's first byte. -/
  p : BitVec 64
  ws : List (BitVec 64)

abbrev ZwArgs.n (x : ZwArgs) : Nat := 8 * x.ws.length

/-- **The contract of `cap_zero_words`** (reservation 0: no push, no pad, no call). -/
def zwC : Contract ZwArgs where
  pre x _ := x.p ↦₆₄* x.ws
  args x t := x.p.toNat % 8 = 0 ∧ (∃ m : Nat, 1 ≤ m ∧ x.ws.length = 8 * m) ∧
    x.p.toNat + x.n ≤ 2 ^ 64 ∧ t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.n
  acc x _ := WrOK x.p x.n
  post x _ _ := x.p ↦₆₄* List.replicate x.ws.length 0#64
  res x t s := s.regs.rax.toBitVec.toNat = x.n ∧ s.regs.rcx.toBitVec = 0#64 ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

theorem zwC_pre (x : ZwArgs) (t : MachineData) : zwC.pre x t.noMem = (x.p ↦₆₄* x.ws) := rfl

/-! ## `cap_zero_side`: the six areas, the eight state words, the walk bump -/

/-- One of the six side areas: its first byte and its words at the entry. -/
structure Area where
  /-- The area's first byte, the value of its `S_*_BASE` word. -/
  p : BitVec 64
  /-- The area's words at the entry. -/
  ws : List (BitVec 64)

/-- The area's byte count. -/
abbrev Area.n (a : Area) : Nat := 8 * a.ws.length

/-- The area's cells. -/
abbrev Area.cells (a : Area) : SepProp := a.p ↦₆₄* a.ws

/-- The area's cells after the call: every word zero, the same length. -/
abbrev Area.zeroed (a : Area) : SepProp := a.p ↦₆₄* List.replicate a.ws.length 0#64

def Area.OK (a : Area) : Prop :=
  a.p.toNat % 8 = 0 ∧ (∃ m : Nat, 1 ≤ m ∧ a.ws.length = 8 * m) ∧ a.p.toNat + a.n ≤ 2 ^ 64

structure ZsArgs where
  xmap : Area
  xrec : Area
  pair : Area
  rulet : Area
  leqv : Area
  inst : Area
  /-- The walk area's words at the entry (`wrapC`'s `area`; `aWords` of them). -/
  warea : List (BitVec 64)
  /-- `[S_WALK_BASE]`, the walk area's address (`wrapC`'s `A`). -/
  wbase : BitVec 64
  gen : BitVec 32
  /-- `[S_XREC_TOP]` at the entry. -/
  xrecTop : BitVec 64
  /-- `[S_XMAP_COUNT]` at the entry. -/
  xmapCount : BitVec 64
  /-- `[S_PN_N]` at the entry. -/
  pnN : BitVec 64
  /-- `[S_PN_NEXT]` at the entry. -/
  pnNext : BitVec 64
  /-- `[S_ARENA_TOP]` at the entry. -/
  arenaTop : BitVec 64
  /-- `[S_ARENA_LIMIT]` at the entry (step 2 left it at the scratch zone's end). -/
  arenaLimit : BitVec 64
  /-- `[S_FLUSH_N]` at the entry. -/
  flushN : BitVec 64
  scrBase : BitVec 64
  arenaEnd : BitVec 64
  xmapMask : BitVec 64
  xrecLimit : BitVec 64
  pairMask : BitVec 64
  ruletMask : BitVec 64
  leqvMask : BitVec 64
  instMask : BitVec 64

/-- The state words the text only READS, with their values: the six bases, the five masks, the X-record limit,
the walk base, `S_SCR_BASE` and `S_ARENA_END`. -/
abbrev ZsArgs.roWords (x : ZsArgs) (S : BitVec 64) : SepProp :=
  ((S + oXmapBase) ↦₆₄ x.xmap.p) ∗ ((S + oXrecBase) ↦₆₄ x.xrec.p) ∗
  ((S + oPairBase) ↦₆₄ x.pair.p) ∗ ((S + oRuletBase) ↦₆₄ x.rulet.p) ∗
  ((S + oLeqvBase) ↦₆₄ x.leqv.p) ∗ ((S + oInstBase) ↦₆₄ x.inst.p) ∗
  ((S + oXmapMask) ↦₆₄ x.xmapMask) ∗ ((S + oXrecLimit) ↦₆₄ x.xrecLimit) ∗
  ((S + oPairMask) ↦₆₄ x.pairMask) ∗ ((S + oRuletMask) ↦₆₄ x.ruletMask) ∗
  ((S + oLeqvMask) ↦₆₄ x.leqvMask) ∗ ((S + oInstMask) ↦₆₄ x.instMask) ∗
  ((S + oWalkBase) ↦₆₄ x.wbase) ∗ ((S + oScrBase) ↦₆₄ x.scrBase) ∗
  ((S + oArenaEnd) ↦₆₄ x.arenaEnd)

abbrev ZsArgs.wrWords (x : ZsArgs) (S : BitVec 64) : SepProp :=
  ((S + oXrecTop) ↦₆₄ x.xrecTop) ∗ ((S + oXmapCount) ↦₆₄ x.xmapCount) ∗
  ((S + oPnN) ↦₆₄ x.pnN) ∗ ((S + oPnNext) ↦₆₄ x.pnNext) ∗
  ((S + oArenaTop) ↦₆₄ x.arenaTop) ∗ ((S + oArenaLimit) ↦₆₄ x.arenaLimit) ∗
  ((S + oFlushN) ↦₆₄ x.flushN)

abbrev ZsArgs.wrWords' (x : ZsArgs) (S : BitVec 64) : SepProp :=
  ((S + oXrecTop) ↦₆₄ 1#64) ∗ ((S + oXmapCount) ↦₆₄ 0#64) ∗
  ((S + oPnN) ↦₆₄ 0#64) ∗ ((S + oPnNext) ↦₆₄ 0#64) ∗
  ((S + oArenaTop) ↦₆₄ x.scrBase) ∗ ((S + oArenaLimit) ↦₆₄ x.arenaEnd) ∗
  ((S + oFlushN) ↦₆₄ (x.flushN + 1#64))

abbrev WalkOut (x : ZsArgs) (S : BitVec 64) : SepProp :=
  ∃∗ g' : BitVec 32, ∃∗ area' : List (BitVec 64),
    ⌜(x.gen + 1#32 ≠ 0#32 ∧ g' = x.gen + 1#32 ∧ area' = x.warea) ∨
     (x.gen + 1#32 = 0#32 ∧ g' = 1#32 ∧ area' = ConLecheX86.Prove.Walk.clearStamps x.warea)⌝ ∗
    (x.wbase ↦₆₄* area') ∗ ((S + oWalkGen) ↦₃₂ g')

/-- The memory of a call at the state block `S`. -/
abbrev ZsCells (x : ZsArgs) (S : BitVec 64) : SepProp :=
  (x.xmap.cells ∗ x.xrec.cells ∗ x.pair.cells ∗ x.rulet.cells ∗ x.leqv.cells ∗ x.inst.cells) ∗
  (x.wbase ↦₆₄* x.warea) ∗ ((S + oWalkGen) ↦₃₂ x.gen) ∗ x.wrWords S ∗ x.roWords S

def ZsArgsOK (x : ZsArgs) : Prop :=
  x.xmap.OK ∧ x.xrec.OK ∧ x.pair.OK ∧ x.rulet.OK ∧ x.leqv.OK ∧ x.inst.OK ∧ x.warea.length = ConLecheX86.Prove.Walk.aWords ∧
  x.wbase.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 ∧
  (((x.xmapMask >>> 3) + 1#64) <<< 3).toNat = x.xmap.n ∧
  (x.xrecLimit <<< 4).toNat = x.xrec.n ∧
  (((x.pairMask >>> 5) + 1#64) <<< 5).toNat = x.pair.n ∧
  (((x.ruletMask >>> 4) + 1#64) <<< 4).toNat = x.rulet.n ∧
  (((x.leqvMask >>> 4) + 1#64) <<< 4).toNat = x.leqv.n ∧
  (((x.instMask >>> 4) + 1#64) <<< 4).toNat = x.inst.n

def ZsArgsAcc (x : ZsArgs) (S : BitVec 64) : Prop :=
  WrOK x.xmap.p x.xmap.n ∧ WrOK x.xrec.p x.xrec.n ∧ WrOK x.pair.p x.pair.n ∧
  WrOK x.rulet.p x.rulet.n ∧ WrOK x.leqv.p x.leqv.n ∧ WrOK x.inst.p x.inst.n ∧
  WrOK x.wbase (8 * ConLecheX86.Prove.Walk.aWords) ∧ WrOK (S + oWalkGen) 4 ∧
  WrOK (S + oXrecTop) 8 ∧ WrOK (S + oXmapCount) 8 ∧ WrOK (S + oPnN) 8 ∧ WrOK (S + oPnNext) 8 ∧
  WrOK (S + oArenaTop) 8 ∧ WrOK (S + oArenaLimit) 8 ∧ WrOK (S + oFlushN) 8 ∧
  RdOK (S + oXmapBase) 8 ∧ RdOK (S + oXrecBase) 8 ∧ RdOK (S + oPairBase) 8 ∧
  RdOK (S + oRuletBase) 8 ∧ RdOK (S + oLeqvBase) 8 ∧ RdOK (S + oInstBase) 8 ∧
  RdOK (S + oXmapMask) 8 ∧ RdOK (S + oXrecLimit) 8 ∧ RdOK (S + oPairMask) 8 ∧
  RdOK (S + oRuletMask) 8 ∧ RdOK (S + oLeqvMask) 8 ∧ RdOK (S + oInstMask) 8 ∧
  RdOK (S + oWalkBase) 8 ∧ RdOK (S + oScrBase) 8 ∧ RdOK (S + oArenaEnd) 8

/-- **The contract of `cap_zero_side`** (reservation 16: the alignment pad and one callee's return cell). -/
def zsC : Contract ZsArgs where
  pre x t := ZsCells x t.regs.r14.toBitVec
  args x _ := ZsArgsOK x
  acc x t := ZsArgsAcc x t.regs.r14.toBitVec
  post x t _ :=
    (x.xmap.zeroed ∗ x.xrec.zeroed ∗ x.pair.zeroed ∗ x.rulet.zeroed ∗ x.leqv.zeroed ∗ x.inst.zeroed) ∗
    WalkOut x t.regs.r14.toBitVec ∗ x.wrWords' t.regs.r14.toBitVec ∗ x.roWords t.regs.r14.toBitVec
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9

abbrev zsReserve : Nat := 16

end ConLecheX86.Prove.Cap16.ZeroSide
