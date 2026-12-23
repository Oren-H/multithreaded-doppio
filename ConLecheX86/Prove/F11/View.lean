import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Heap.Store
import X86WP.Mech.Contract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11

/-! ## W_IB lists -/

/-- A W_IB list: the u32 handles `vs` at `L`, outermost first. -/
abbrev IbList (L : BitVec 64) (vs : List (BitVec 32)) : SepProp := X86WP.Heap.pointsToWords32 L vs

/-- The handles of a W_IB list, as numbers. -/
def IbList.hs (vs : List (BitVec 32)) : List Nat := vs.map BitVec.toNat

/-! ## The W_IB room -/

/-- The W_IB room: the base, top and limit words (R0 `S_IB_BASE` 936, `S_IB_TOP` 944, `S_IB_LIMIT` 952) and the
free bytes `[top, lim)`, contents any. -/
def IbRoom (S base top lim : BitVec 64) : SepProp :=
  ((S + 936#64) ↦₆₄ base) ∗ ((S + 944#64) ↦₆₄ top) ∗ ((S + 952#64) ↦₆₄ lim) ∗
    memRegion top (lim.toNat - top.toNat)

/-- The room's invariant: `base ≤ top ≤ lim`, both 8-aligned, nothing wraps. -/
structure IbRoomOK (base top lim : BitVec 64) : Prop where
  le1 : base.toNat ≤ top.toNat
  le2 : top.toNat ≤ lim.toNat
  al_top : top.toNat % 8 = 0
  al_lim : lim.toNat % 8 = 0

/-- The access facts of the room. -/
def IbRoomAcc [XHost] (S top lim : BitVec 64) : Prop :=
  RdOK (S + 936#64) 8 ∧ WrOK (S + 944#64) 8 ∧ RdOK (S + 952#64) 8 ∧ WrOK top (lim.toNat - top.toNat)

/-- `n` rounded up to a multiple of 8. -/
def round8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- The ghosts of a call of `ib_alloc`. -/
structure AllocArgs where
  base : BitVec 64
  top : BitVec 64
  lim : BitVec 64

def ibAllocC [XHost] : Contract AllocArgs where
  pre x t := IbRoom t.regs.r14.toBitVec x.base x.top x.lim
  args x _ := IbRoomOK x.base x.top x.lim
  post x t s := ⌜t.regs.rdi.toBitVec.toNat ≤ x.lim.toNat - x.top.toNat ∧ s.regs.rax.toBitVec = x.top⌝ ∗
    (IbRoom t.regs.r14.toBitVec x.base (x.top + BitVec.ofNat 64 (round8 t.regs.rdi.toBitVec.toNat)) x.lim ∗
      memRegion x.top (round8 t.regs.rdi.toBitVec.toNat))
  res x t s := s.regs.rax.toBitVec = x.top ∧ s.regs.rdi = t.regs.rdi
  ends _ t a s := GiveUpAt t a s
  acc x t := IbRoomAcc t.regs.r14.toBitVec x.top x.lim

/-! ## The walk frame (T14 walks) -/

/-- The ghosts of a call of an F11 walk with a T14 memo: the store and its arena words, the stack limit word, the
generation, the area's address and words, the stack area's lowest byte. -/
structure WalkArgs where
  st : Store
  ws : List (BitVec 64)
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64

def WalkCells (S lim : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 56#64) ↦₆₄ lim) ∗ ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)

/-- At the entry of a walk's recursive function: the area is whole, the walk's kind `k` holds `P`, (WG), the
guard's slack. -/
def WalkOK (P : BitVec 64 → BitVec 32 → Prop) (k : Nat) (x : WalkArgs) : Prop :=
  x.mws.length = aWords ∧ MemoOK P k x.gen x.mws ∧ StampsLe x.gen x.mws ∧ x.lo.toNat + 48 ≤ x.lim.toNat ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64

/-- At its return: the new area `mws'` is whole, kind `k` still holds `P`, (WG), every other kind's live slots
are those of the entry (`LiveFrom`: an enclosing walk of another kind keeps its invariant). -/
def WalkAfter (P : BitVec 64 → BitVec 32 → Prop) (k : Nat) (x : WalkArgs) (mws' : List (BitVec 64)) : Prop :=
  mws'.length = aWords ∧ MemoOK P k x.gen mws' ∧ StampsLe x.gen mws' ∧
    ∀ j, j < 16 → j ≠ k → LiveFrom j x.gen x.mws x.gen mws'

/-- The access facts of a walk: the arena read, the three walk words, the area written, the stack area. -/
def WalkAcc [XHost] (x : WalkArgs) (t : MachineData) : Prop :=
  RdOK t.regs.r15.toBitVec (8 * x.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-- A list of u32 handles read-only at `L` standing for the handles `hs`. -/
def HsRO [XHost] (L : BitVec 64) (hs : List Handle) : SepProp :=
  ∃∗ vs : List (BitVec 32), ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ (L ↦₃₂ᵣ* vs)

end ConLecheX86.Prove.F11
