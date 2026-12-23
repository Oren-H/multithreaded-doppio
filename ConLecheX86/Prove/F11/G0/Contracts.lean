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

/-- The ghosts of a call of a pure arena reader. -/
structure RArgs (σ : Type) where
  s : σ
  img : StoreImg

/-- **`ib_pi_result(edi e)`** (the low 32 bits of `rdi`): Shim `piResult coreWalkFuel e`; leaf, nothing written. -/
def piResultC (σ : Type) [IndCtx σ] : Contract (RArgs σ) where
  pre x t := Arena t.regs.r15.toBitVec x.img
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? (t.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome
  post x t _ := Arena t.regs.r15.toBitVec x.img
  res x t s := ∃ r, piResult coreWalkFuel (t.regs.rdi.toBitVec.toNat % 2 ^ 32) x.s = .ok (r, x.s) ∧
    s.regs.rax.toBitVec.toNat = r
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img

/-! ## `ib_pi_binders`: every leading `∀`'s domain as a W_IB list, and the residual -/

/-- **`ib_pi_binders(rdi e)`**: M4b `piBinders coreWalkFuel e = (bs, r)`: `rax` = `r`, `rdx` = the list's address
(the old top), `rcx` = `|bs|`, the list `bs` in W_IB (`IbOut`); a give-up when W_IB is full. -/
def piBindersC (σ : Type) [IndCtx σ] : Contract (LArgs σ) where
  pre x t := LCells x t
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? t.regs.rdi.toBitVec.toNat).isSome ∧ IbRoomOK x.base x.top x.lim
  post x t _ := ∃∗ bs : List Handle, ∃∗ r : Handle,
    ⌜piBinders coreWalkFuel t.regs.rdi.toBitVec.toNat x.s = .ok ((bs, r), x.s)⌝ ∗
      (Arena t.regs.r15.toBitVec x.img ∗ IbOut t.regs.r14.toBitVec x.base x.top x.lim bs)
  res x t s := ∃ bs r, piBinders coreWalkFuel t.regs.rdi.toBitVec.toNat x.s = .ok ((bs, r), x.s) ∧
    s.regs.rax.toBitVec.toNat = r ∧ s.regs.rdx.toBitVec = x.top ∧ s.regs.rcx.toBitVec.toNat = bs.length
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ IbRoomAcc t.regs.r14.toBitVec x.top x.lim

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

/-- The ghosts of a guarded reader: the model state, the store image, the `S_IB_TOP` word, the stack-limit word,
the stack area's lowest byte. -/
structure GArgs (σ : Type) where
  s : σ
  img : StoreImg
  top : BitVec 64
  lim : BitVec 64
  lo : BitVec 64

/-- The memory of `ib_struct_used_later`: the arena, `S_IB_TOP` (read by `ib_strip_go`), the stack-limit word
(`has_loose_bvar`'s guard), the stack area. -/
def SUCells {σ : Type} (x : GArgs σ) (t : MachineData) : SepProp :=
  Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗
    ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ StackMem x.lo t

/-- The ghosts of `ib_struct_used_later`, lent LBV: `GArgs` and the memo table `li` that the tail
jump hands `has_loose_bvar` (`lbvReadC`). `GArgs` itself is unchanged: `formerShapeC` shares it and calls no LBV
reader. -/
structure GLArgs (σ : Type) extends GArgs σ where
  li : ConLecheX86.Prove.F5.Read.LbvImg

/-- **`ib_struct_used_later(edi cty, esi nP, edx j)`** (the low 32 bits of each): Shim `structUsedLater cty nP j`:
`rax` = 1 or 0. The store image is whole (`StoreImgOK`: what `has_loose_bvar`'s `readC` asks); stack: 16 bytes
before the tail jump (`lo + 16 ≤ rsp`), `has_loose_bvar`'s slack `lo + 64 ≤ lim`.
Lent LBV: the tail jump's callee is `lbvReadC`, so this contract follows
`lbvReadC` by exactly `lbvReadC`'s delta over `readC`: LBV's cells in `pre`, the three LBV facts appended to `args`,
`lbvReadC`'s existential `post`, `x.li.acc` appended to `acc`; `res` and `ends` as they were. -/
def structUsedLaterC (σ : Type) [IndCtx σ] : Contract (GLArgs σ) where
  pre x t := SUCells x.toGArgs t ∗ x.li.cells t.regs.r14.toBitVec
  args x t := StoreImgOK (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? (t.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome ∧
    x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
    x.li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
    x.li.base.toNat + 8 * ConLecheX86.Prove.F5.Read.lbvWords ≤ 2 ^ 64 ∧ x.li.OK (IndCtx.store x.s)
  post x t _ := ∃∗ ws' : List (BitVec 64),
    ⌜ws'.length = ConLecheX86.Prove.F5.Read.lbvWords ∧
      ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨x.li.base, ws'⟩ (IndCtx.store x.s)⌝ ∗
      (SUCells x.toGArgs t ∗ ConLecheX86.Prove.F5.Read.LbvImg.cells ⟨x.li.base, ws'⟩ t.regs.r14.toBitVec)
  res x t s := ∃ b : Bool, structUsedLater (t.regs.rdi.toBitVec.toNat % 2 ^ 32)
      (t.regs.rsi.toBitVec.toNat % 2 ^ 32) (t.regs.rdx.toBitVec.toNat % 2 ^ 32) x.s = .ok (b, x.s) ∧
    s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ RdOK (t.regs.r14.toBitVec + 944#64) 8 ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    x.li.acc t.regs.r14.toBitVec

def zOf (st : Store) : Option Handle → Nat
  | some u => match st.decodeL u with
    | some l => ConLecheX86.Prove.Lvl.Zeroness.zclass l
    | none => 1
  | none => 1

/-- The memory of `ib_former_shape`: the arena, the stack-limit word (`lvl_zeroness`'s guard), the stack area. -/
def FSCells {σ : Type} (x : GArgs σ) (t : MachineData) : SepProp :=
  Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ StackMem x.lo t

/-- **`ib_former_shape(edi ty)`** (the low 32 bits): Shim `formerResSortSh ty = r`: `rax` = the level handle or 0
(so `formerDefHeaded` = `rax = 0`), `rdx` = `zOf st r` (so `(formerZ _).isNever` = `rdx = 0`). Stack: 16 bytes
(`lo + 16 ≤ rsp`), `lvl_zeroness`'s slack `lo + 32 ≤ lim`. The `top` ghost is not used. -/
def formerShapeC (σ : Type) [IndCtx σ] : Contract (GArgs σ) where
  pre x t := FSCells x t
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? (t.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome ∧
    x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + 32 ≤ x.lim.toNat
  post x t _ := FSCells x t
  res x t s := ∃ r, formerResSortSh (t.regs.rdi.toBitVec.toNat % 2 ^ 32) x.s = .ok (r, x.s) ∧
    s.regs.rax.toBitVec.toNat = optOr0 r ∧ s.regs.rdx.toBitVec.toNat = zOf (IndCtx.store x.s) r
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-! ## `ib_fvar_range`: the free-variable range, a T14 walk of kind 7 (calls `walk_wrap` at a wrap) -/

structure FArgs (σ : Type) where
  s : σ
  img : StoreImg
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  mws : List (BitVec 64)
  lo : BitVec 64

/-- **`ib_fvar_range(edi e)`** (the low 32 bits): M4b `fvarB coreWalkFuel e` (= con-leche's `Expr.fvarRange` of the
decode). The generation moves (a bump, or `walk_wrap`'s 1): at the return the area is whole and no slot's stamp
is above the new generation (`StampsLe`), which is what the next walk's bump needs; the arena unchanged. Stack:
16 bytes at the top (`lo + 16 ≤ rsp`), then `ib_fvr_go`'s frames behind its guard (`lo + 48 ≤ lim`). -/
def fvarRangeC (σ : Type) [IndCtx σ] : Contract (FArgs σ) where
  pre x t := Arena t.regs.r15.toBitVec x.img ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.mws ∗
    StackMem x.lo t
  args x t := ArenaR (IndCtx.store x.s) x.img ∧
    ((IndCtx.store x.s).viewE? (t.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome ∧
    x.mws.length = aWords ∧ StampsLe x.gen x.mws ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat ∧ x.lo.toNat + 48 ≤ x.lim.toNat
  post x t _ := ∃∗ gen' : BitVec 32, ∃∗ mws' : List (BitVec 64),
    ⌜mws'.length = aWords ∧ StampsLe gen' mws'⌝ ∗
      (Arena t.regs.r15.toBitVec x.img ∗ WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase mws' ∗ StackMem x.lo t)
  res x t s := ∃ r, fvarB coreWalkFuel (t.regs.rdi.toBitVec.toNat % 2 ^ 32) x.s = .ok (r, x.s) ∧
    s.regs.rax.toBitVec.toNat = r
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧ RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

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

/-- The ghosts of a call of `ib_open_pis`. -/
structure OArgs (σ : Type) (W : SView) where
  s : σ
  wi : W.Img
  base : BitVec 64
  top : BitVec 64
  lim : BitVec 64
  lo : BitVec 64

/-- What `ib_open_pis` leaves in W_IB: on `some (fvs, r)` the list `fvs` (`IbOut`), on `none` the room as it was. -/
abbrev OpenOut (S base top lim : BitVec 64) : Option (List Handle × Handle) → SepProp := StripOut S base top lim

def openPisC (σ : Type) [IndCtx σ] (W : SView) : Contract (OArgs σ W) where
  pre x t := W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∗
    IbRoom t.regs.r14.toBitVec x.base x.top x.lim ∗ StackMem x.lo t
  args x t := W.ok (IndCtx.store x.s) x.wi ∧ (IndCtx.store x.s).WF ∧
    ((IndCtx.store x.s).viewE? t.regs.rsi.toBitVec.toNat).isSome ∧ IbRoomOK x.base x.top x.lim ∧
    x.lo.toNat + 48 + W.need ≤ t.regs.rsp.toBitVec.toNat ∧ W.lok x.wi x.lo
  post x t _ := ∃∗ r : Option (List Handle × Handle), ∃∗ s' : σ, ∃∗ wi' : W.Img,
    ⌜openPisAtFvarsF t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.s =
        .ok (r, s') ∧ W.ok (IndCtx.store s') wi' ∧ W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∧
      W.lok wi' x.lo⌝ ∗
      (W.cells t.regs.r15.toBitVec t.regs.r14.toBitVec wi' ∗
        OpenOut t.regs.r14.toBitVec x.base x.top x.lim r ∗ StackMem x.lo t)
  res x t s := ∃ r s', openPisAtFvarsF t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
      t.regs.rdx.toBitVec.toNat x.s = .ok (r, s') ∧
    s.regs.rax.toBitVec.toNat = bodyOr0 r ∧ s.regs.rdx.toBitVec = x.top
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := W.acc t.regs.r15.toBitVec t.regs.r14.toBitVec x.wi ∧
    RdOK t.regs.r15.toBitVec (8 * (W.arena x.wi).length) ∧
    IbRoomAcc t.regs.r14.toBitVec x.top x.lim ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.Prove.F11.G0
