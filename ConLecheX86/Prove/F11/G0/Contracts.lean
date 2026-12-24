import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Lvl.Zeroness
import ConLecheX86.M4b.Shim
import ConLecheX86.M4b.FieldTele
import X86WP.Mech.Contract
import ConLecheX86.Prove.F5.ReadC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc IbList round8)

namespace ConLecheX86.Prove.F11.G0

/-! ## Shared pieces -/

/-- What a reader of nodes needs of the arena image: the store is well formed and the arena words stand for it. -/
def ArenaR (st : Store) (img : StoreImg) : Prop := st.WF ∧ ArenaOK st img.ws

/-- The answer of a strip: the body, `0` for none (a body is an expression node, handle `≥ 1`). -/
def bodyOr0 : Option (List Handle × Handle) → Nat
  | some p => p.2
  | none => 0

/-- An optional handle as the machine answers it: `0` for none. -/
def optOr0 : Option Handle → Nat
  | some h => h
  | none => 0

/-- Handles as the u32 cells of a W_IB list. -/
def cells32 (hs : List Handle) : List (BitVec 32) := hs.map (BitVec.ofNat 32)

structure IbRoomGrow (base top : BitVec 64) (n : Nat) (lim : BitVec 64) : Prop extends
    IbRoomOK base (top + BitVec.ofNat 64 n) lim where
  nowrap : top.toNat + n ≤ lim.toNat

def IbOut (S base top lim : BitVec 64) (hs : List Handle) : SepProp :=
  ⌜IbRoomGrow base top (round8 (4 * hs.length)) lim⌝ ∗
  (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * hs.length))) lim ∗ IbList top (cells32 hs) ∗
    memRegion (top + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length))

/-- The arena words at `B`. -/
abbrev Arena (B : BitVec 64) (img : StoreImg) : SepProp := B ↦₆₄* img.ws

/-- The arena is readable. -/
abbrev ArenaAcc [XHost] (B : BitVec 64) (img : StoreImg) : Prop := RdOK B (8 * img.ws.length)

/-- The stack area from `lo` up to the entry's `rsp`. -/
abbrev StackMem (lo : BitVec 64) (t : MachineData) : SepProp :=
  memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat)

variable [XHost]

/-! ## `ib_strip_pis_body`, `ib_strip_lams_body`: the body after `n` binders (read only; no W_IB list) -/

/-- The ghosts of a call of a body strip: the model state, the arena image, the `S_IB_TOP` word (read, not used). -/
structure BArgs (σ : Type) where
  s : σ
  img : StoreImg
  top : BitVec 64

/-- The memory of a body strip: the arena and the `S_IB_TOP` word (the text reads it at its start, keep = 0). -/
def BCells {σ : Type} (x : BArgs σ) (t : MachineData) : SepProp :=
  Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top)

/-- **The body-strip form**: `ib_strip_go(rdi n, rsi e, tag, keep = 0)`; `strip` is `stripPis` or `stripLams`.
`rax` = the body after `n` binders, `0` = none; nothing written; no end. -/
def stripBodyC (σ : Type) [IndCtx σ] (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) :
    Contract (BArgs σ) where
  pre x t := BCells x t
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? t.regs.rsi.toBitVec.toNat).isSome
  post x t _ := BCells x t
  res x t s := ∃ r, strip t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.s = .ok (r, x.s) ∧
    s.regs.rax.toBitVec.toNat = bodyOr0 r
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ RdOK (t.regs.r14.toBitVec + 944#64) 8

/-- **`ib_strip_pis_body(rdi n, rsi e)`**: `(stripPis n e).map (·.2)`, `0` = none. -/
abbrev stripPisBodyC (σ : Type) [IndCtx σ] : Contract (BArgs σ) := stripBodyC σ stripPis

/-- **`ib_strip_lams_body(rdi n, rsi e)`**: `(stripLams n e).map (·.2)`, `0` = none. -/
abbrev stripLamsBodyC (σ : Type) [IndCtx σ] : Contract (BArgs σ) := stripBodyC σ stripLams

/-! ## `ib_strip_pis`, `ib_strip_lams`: the domains as a W_IB list, and the body -/

/-- The ghosts of a call of a helper that makes a W_IB list: the model state, the arena image, the room words. -/
structure LArgs (σ : Type) where
  s : σ
  img : StoreImg
  base : BitVec 64
  top : BitVec 64
  lim : BitVec 64

/-- The memory of a list maker at its entry: the arena and the W_IB room. -/
def LCells {σ : Type} (x : LArgs σ) (t : MachineData) : SepProp :=
  Arena t.regs.r15.toBitVec x.img ∗ IbRoom t.regs.r14.toBitVec x.base x.top x.lim

/-- What a strip leaves in W_IB: on `some (tys, b)` the list `tys` (`IbOut`), on `none` the room as it was (the
entries pushed before the failing step lie in the free room, contents any). -/
def StripOut (S base top lim : BitVec 64) : Option (List Handle × Handle) → SepProp
  | some (tys, _) => IbOut S base top lim tys
  | none => IbRoom S base top lim

/-- **The list-strip form**: `ib_strip_go(rdi n, rsi e, tag, keep = 1)`. `rax` = the body, `0` = none; on some,
`rdx` = the list's address (the old top) and the list in W_IB (`StripOut`); a give-up when W_IB is full. -/
def stripListC (σ : Type) [IndCtx σ] (strip : Nat → Handle → AM σ (Option (List Handle × Handle))) :
    Contract (LArgs σ) where
  pre x t := LCells x t
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? t.regs.rsi.toBitVec.toNat).isSome ∧ IbRoomOK x.base x.top x.lim
  post x t _ := ∃∗ r : Option (List Handle × Handle),
    ⌜strip t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.s = .ok (r, x.s)⌝ ∗
      (Arena t.regs.r15.toBitVec x.img ∗ StripOut t.regs.r14.toBitVec x.base x.top x.lim r)
  res x t s := ∃ r, strip t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.s = .ok (r, x.s) ∧
    s.regs.rax.toBitVec.toNat = bodyOr0 r ∧ (r.isSome → s.regs.rdx.toBitVec = x.top)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ IbRoomAcc t.regs.r14.toBitVec x.top x.lim

/-- **`ib_strip_pis(rdi n, rsi e)`**: Shim `stripPis n e`, the domains kept as a W_IB list. -/
abbrev stripPisC (σ : Type) [IndCtx σ] : Contract (LArgs σ) := stripListC σ stripPis

/-- **`ib_strip_lams(rdi n, rsi e)`**: Shim `stripLams n e`, the domains kept as a W_IB list. -/
abbrev stripLamsC (σ : Type) [IndCtx σ] : Contract (LArgs σ) := stripListC σ stripLams

/-! ## `ib_pi_result`: the body after every leading `∀` (read only) -/

/-! ## `ib_pi_binders`: every leading `∀`'s domain as a W_IB list, and the residual -/

/-! ## `ib_name_nodup`: no duplicate in a u32 name list (calls `lps_has`) -/

/-- The ghosts of a call of `ib_name_nodup`: the list's address and cells, the stack area's lowest byte. -/
structure NArgs where
  p : BitVec 64
  vs : List (BitVec 32)
  lo : BitVec 64

/-- **`ib_name_nodup(rdi p, rsi n)`**: Shim `nameNodup` of the `n` handles at `p` (read only, `↦₃₂ᵣ*`): `rax` =
1 or 0. Stack: 16 bytes (an alignment word and `lps_has`'s return cell, a leaf of reservation 0). -/
def nameNodupC : Contract NArgs where
  pre x t := (x.p ↦₃₂ᵣ* x.vs) ∗ StackMem x.lo t
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.vs.length ∧ x.vs.length < 2 ^ 60 ∧
    x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := (x.p ↦₃₂ᵣ* x.vs) ∗ StackMem x.lo t
  res x _ s := s.regs.rax.toBitVec.toNat = (nameNodup (x.vs.map BitVec.toNat)).toNat
  acc x t := RdOK x.p (4 * x.vs.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

def zOf (st : Store) : Option Handle → Nat
  | some u => match st.decodeL u with
    | some l => ConLecheX86.Prove.Lvl.Zeroness.zclass l
    | none => 1
  | none => 1

/-! ## `ib_fvar_range`: the free-variable range, a T14 walk of kind 7 (calls `walk_wrap` at a wrap) -/

/-- The store as `ib_open_pis`'s callees see it. -/
structure SView where
  Img : Type
  /-- The arena words of an image (at `B`). -/
  arena : Img → List (BitVec 64)
  /-- The view's other cells (at `B`, `S`). -/
  rest : BitVec 64 → BitVec 64 → Img → SepProp
  ok : Store → Img → Prop
  /-- What an image says of the store includes that its arena words stand for it. -/
  ok_arena : ∀ st wi, ok st wi → ArenaOK st (arena wi)
  acc : BitVec 64 → BitVec 64 → Img → Prop
  /-- The stack bytes below a callee's entry `rsp` its frames may use (in the stack area). -/
  need : Nat
  /-- What the view asks of the stack area's lowest byte `lo` (v3: a guarded callee's `lo + slack ≤ lim`, the
  stack-limit word of the image). -/
  lok : Img → BitVec 64 → Prop

/-- The view's cells: the arena at `B`, then the rest. -/
def SView.cells (W : SView) (B S : BitVec 64) (wi : W.Img) : SepProp := (B ↦₆₄* W.arena wi) ∗ W.rest B S wi

/-- What `ib_open_pis` leaves in W_IB: on `some (fvs, r)` the list `fvs` (`IbOut`), on `none` the room as it was. -/
abbrev OpenOut (S base top lim : BitVec 64) : Option (List Handle × Handle) → SepProp := StripOut S base top lim

end ConLecheX86.Prove.F11.G0
