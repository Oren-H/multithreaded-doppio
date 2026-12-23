-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M4b.BlockShape
import X86WP.Mech.Contract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

/-! ## The model, read purely (no state change: the readers of `ctorMember?`) -/

/-- The block's constructors as `readBlockShape` hands them to `blockGroups`: `(cvC, nF)` of the CTOR records of
`blockSplit block`, in block order. -/
def cgCtors (block : List CInfoH) : List (CValH × Nat) :=
  match blockSplit block with
  | some (_, cs, _) => cs.map fun c => (c.1, c.2.2)
  | none => []

/-- `stripPis n h`'s body, read off the store (`none` at a non-`∀` before `n` binders). -/
def cgStripP (st : Store) : Nat → Handle → Option Handle
  | 0, h => some h
  | n + 1, h =>
    match st.viewE? h with
    | some (.forallE _ b) => cgStripP st n b
    | _ => none

/-- `getAppFn`'s head, read off the store (the guard `f < h` holds on a well-formed store). -/
def cgAppFnP (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.app f _) => if _hc : f < h then cgAppFnP st f else h
  | _ => h
termination_by h
decreasing_by exact _hc

/-- `memberIdxAt? names lvls e`, read off the store. -/
def cgMemberIdxP (st : Store) (names : List Handle) (lvls : Handle) (e : Handle) : Option Nat :=
  match st.viewE? e with
  | some (.const n us) => if us == lvls then names.findIdx? (· == n) else none
  | _ => none

/-- `ctorMember? names lvls nP c`, read off the store. -/
def cgMemberP (st : Store) (names : List Handle) (lvls : Handle) (nP : Nat) (c : CValH × Nat) : Option Nat :=
  match cgStripP st (nP + c.2) c.1.type with
  | none => none
  | some b => cgMemberIdxP st names lvls (cgAppFnP st b)

/-- The member code pass 1 records for a constructor: `0` at one member, else its member, `k` for none. -/
def cgCode (st : Store) (names : List Handle) (lvls : Handle) (nP k : Nat) (c : CValH × Nat) : Nat :=
  if k = 1 then 0 else (cgMemberP st names lvls nP c).getD k

def cgSetHi32 (w : BitVec 64) (v : Nat) : BitVec 64 :=
  (w &&& 0xFFFFFFFF#64) ||| (BitVec.ofNat 64 v <<< 32)

/-! ## The ghosts -/

/-- The ghosts of a call of `ib_ctor_groups`: the model state, the arena image, the SHAPE (address, header words,
MS words), the names (address, u32 cells), the BLOCK area (base, words, top, the block's word offset, the block),
the W_IB room words, the stack area's lowest byte. -/
structure CGArgs (σ : Type) where
  s : σ
  img : StoreImg
  p : BitVec 64
  hdr : List (BitVec 64)
  ms : List (BitVec 64)
  nmA : BitVec 64
  nms : List (BitVec 32)
  bb : BitVec 64
  bw : List (BitVec 64)
  btop : Nat
  o : Nat
  block : List CInfoH
  base : BitVec 64
  top : BitVec 64
  lim : BitVec 64
  lo : BitVec 64

namespace CGArgs
variable {σ : Type} [IndCtx σ] (x : CGArgs σ)
/-- `SH_K`: the member count. -/
abbrev k : Nat := (lo32 x.hdr 0).toNat
/-- `SH_NP`: the parameter count. -/
abbrev nP : Nat := (hi32 x.hdr 1).toNat
/-- `SH_LVLS`: the block's level list handle. -/
abbrev lvls : Nat := (hi32 x.hdr 3).toNat
/-- `SH_BLOCK`, `SH_MEMBERS`, `SH_CTORS`. -/
abbrev blkA : BitVec 64 := x.hdr.getD 5 0
abbrev msA : BitVec 64 := x.hdr.getD 6 0
abbrev csA : BitVec 64 := x.hdr.getD 7 0
/-- The BLOCK header's constructor count (bits 16..31). -/
abbrev nC : Nat := (x.bw.getD x.o 0).toNat / 2 ^ 16 % 2 ^ 16
/-- The member names. -/
abbrev names : List Handle := x.nms.map BitVec.toNat
/-- The model's constructors. -/
abbrev ctors : List (CValH × Nat) := cgCtors x.block
/-- The member code of constructor `j`. -/
abbrev code (j : Nat) : Nat := cgCode (IndCtx.store x.s) x.names x.lvls x.nP x.k (x.ctors.getD j default)
/-- The constructors of group `m`, as record indices, in block order. -/
def idx (m : Nat) : List Nat := (List.range x.nC).filter fun j => x.code j == m
/-- Group `m`'s size. -/
abbrev cnt (m : Nat) : Nat := (x.idx m).length
/-- The index in the CS array of group `m`'s first entry. -/
def ctor0 (m : Nat) : Nat := ((List.range m).map x.cnt).sum
/-- The entries in groups: `ctor0 k`. -/
abbrev total : Nat := x.ctor0 x.k
/-- The word index in BLOCK of CTOR record `j` (after the header word and the `k` TYPE records). -/
abbrev recW (j : Nat) : Nat := x.o + 1 + 4 * x.k + 4 * j
end CGArgs

variable {σ : Type} [IndCtx σ]

/-- **The groups** the model answers: group `m` is the constructors whose member code is `m`, in block order. -/
def cgGroups (x : CGArgs σ) : List (List (CValH × Nat)) :=
  (List.range x.k).map fun m =>
    x.ctors.filter fun c => cgCode (IndCtx.store x.s) x.names x.lvls x.nP x.k c == m

def cgEntry (x : CGArgs σ) (j m : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 ((lo32 x.bw (x.recW j + 1)).toNat + 2 ^ 32 * (lo32 x.bw (x.recW j + 2)).toNat),
   BitVec.ofNat 64 ((hi32 x.bw (x.recW j + 3)).toNat + 2 ^ 32 * m),
   x.bb + BitVec.ofNat 64 (8 * (hi32 x.bw (x.recW j + 1)).toNat)]

/-- **The CS words written**: the entries of group 0, then group 1, ..., each group in block order. -/
def cgCsWords (x : CGArgs σ) : List (BitVec 64) :=
  (List.range x.k).flatMap fun m => (x.idx m).flatMap fun j => cgEntry x j m

/-- **The MS words after the call**: word 2 of entry `m` (MS_CTOR0 | MS_NCTORS) := `ctor0 m | cnt m`. -/
def cgMs (x : CGArgs σ) : List (BitVec 64) :=
  x.ms.mapIdx fun i w => if i % 5 = 2 then BitVec.ofNat 64 (x.ctor0 (i / 5) + 2 ^ 32 * x.cnt (i / 5)) else w

/-- **The SHAPE header after the call**: SH_NC (the high half of word 0) := the entries in groups. -/
def cgHdr (x : CGArgs σ) : List (BitVec 64) := x.hdr.set 0 (cgSetHi32 (x.hdr.getD 0 0) x.total)

/-- What the call asks of its ghosts. -/
structure CGOK (x : CGArgs σ) : Prop where
  arena : ArenaR (IndCtx.store x.s) x.img
  hdr_len : x.hdr.length = 9
  k_pos : 1 ≤ x.k
  nms_len : x.nms.length = x.k
  ms_len : x.ms.length = 5 * x.k
  /-- The block at word `o` of BLOCK. -/
  blk : ConLecheX86.Prove.F1.Decl.BlockAt x.bw x.btop x.o x.block
  blk_top : x.btop ≤ x.bw.length
  /-- The block's TYPE count (header bits 0..15) is `SH_K`. -/
  nT : (x.bw.getD x.o 0).toNat % 2 ^ 16 = x.k
  /-- `SH_BLOCK` is the address of the block's header word. -/
  blkA : x.hdr.getD 5 0 = x.bb + BitVec.ofNat 64 (8 * x.o)
  /-- Every constructor's type is an expression node of the store (the callee reads its tag). -/
  types : ∀ c ∈ cgCtors x.block, ((IndCtx.store x.s).viewE? c.1.type).isSome
  room : IbRoomOK x.base x.top x.lim

/-- The memory the call reads and hands back (with the SHAPE header `hdr` and MS words `ms`): the arena, the
SHAPE header, the MS array, the names, `S_BLOCK_BASE`, BLOCK. -/
def CGMem (x : CGArgs σ) (B S : BitVec 64) (hdr ms : List (BitVec 64)) : SepProp :=
  (B ↦₆₄* x.img.ws) ∗ (x.p ↦₆₄* hdr) ∗ (x.msA ↦₆₄* ms) ∗ IbList x.nmA x.nms ∗ ((S + 1112#64) ↦₆₄ᵣ x.bb) ∗
    (x.bb ↦₆₄ᵣ* x.bw)

/-- The CS array after the call: the words of the entries in groups, then the rest of the room (contents any). -/
def CSOut (x : CGArgs σ) : SepProp :=
  (x.csA ↦₆₄* cgCsWords x) ∗ memRegion (x.csA + BitVec.ofNat 64 (24 * x.total)) (24 * (x.nC - x.total))

variable [XHost]

def ctorGroupsC (σ : Type) [IndCtx σ] : Contract (CGArgs σ) where
  pre x t := CGMem x t.regs.r15.toBitVec t.regs.r14.toBitVec x.hdr x.ms ∗ memRegion x.csA (24 * x.nC) ∗
    IbRoom t.regs.r14.toBitVec x.base x.top x.lim ∗ StackMem x.lo t
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec = x.nmA ∧ CGOK x ∧
    x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := CGMem x t.regs.r15.toBitVec t.regs.r14.toBitVec (cgHdr x) (cgMs x) ∗ CSOut x ∗
    (IbRoom t.regs.r14.toBitVec x.base (x.top + BitVec.ofNat 64 (round8 (4 * x.nC))) x.lim ∗
      memRegion x.top (round8 (4 * x.nC))) ∗ StackMem x.lo t
  res x _ _ := blockGroups x.names x.lvls x.nP x.k x.ctors x.s = .ok (cgGroups x, x.s) ∧
    IbRoomOK x.base (x.top + BitVec.ofNat 64 (round8 (4 * x.nC))) x.lim ∧
    4 * x.nC ≤ x.lim.toNat - x.top.toNat
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ArenaAcc t.regs.r15.toBitVec x.img ∧ RdOK x.p 72 ∧ WrOK x.p 8 ∧
    RdOK x.msA (8 * x.ms.length) ∧ WrOK x.msA (8 * x.ms.length) ∧ WrOK x.csA (24 * x.nC) ∧
    RdOK x.nmA (4 * x.nms.length) ∧ RdOK (t.regs.r14.toBitVec + 1112#64) 8 ∧ RdOK x.bb (8 * x.bw.length) ∧
    IbRoomAcc t.regs.r14.toBitVec x.top x.lim ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.Prove.F11.Blk
