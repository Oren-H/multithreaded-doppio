-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F9.Words32RO
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.TargetAbs

open ConLecheX86.Prove.F11

/-! ## The memo-free walk -/

abbrev absKind : Nat := 13

/-- **The `const n us` arm**: at the block's levels, the first member named `n` becomes its
hole when there is one; every other constant is kept. -/
def constVal (names : List Handle) (lvls : Handle) (holes : List Handle) (h n us : Handle) : Handle :=
  if us == lvls then
    match names.findIdx? (· == n) with
    | some t =>
      match holes[t]? with
      | some x => x
      | none => h
    | none => h
  else h

/-! ## The records the walk reads -/

/-- **The SHAPE fields `ib_target_abs` reads**: `SH_K` (byte 0) = the member count, `SH_LVLS` (byte 28) = `lvls`, the member array at
`SH_MEMBERS` (word 6) names the members (`MsNames`: `MS_NAME` of member `t` is `p.memberNames[t]`). -/
def ShapeOK (p : Ind.BlockShape) (lvls : Handle) (hdr msw : List (BitVec 64)) : Prop :=
  hdr.length = shWords ∧ ShK p hdr ∧ ShLvls lvls hdr ∧ MsNames p msw

def ShapeCells (a : BitVec 64) (hdr msw : List (BitVec 64)) (hl : BitVec 64) (hv : List (BitVec 32)) : SepProp :=
  (a ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* msw) ∗ (hl ↦₃₂ᵣ* hv)

def ctxWords (ms : BitVec 64) (k : Nat) (lvls : Handle) (hl : BitVec 64) (nh : Nat) : List (BitVec 64) :=
  [ms, BitVec.ofNat 64 k, BitVec.ofNat 64 lvls, hl, BitVec.ofNat 64 nh]

variable [XHost]

/-! ## `ib_target_abs_go` (native) -/

/-- The ghost values of a call of `ib_target_abs_go`: the store, its image, the other tables' image, the walk's
parameters (`names`, `lvls`, the holes' cells `hv`), the context block's address `ctx` (`r13`), the MS array's
address and words, the holes' address, the walk words (limit, generation, the area's address and words), the stack
area's lowest byte. -/
structure GoArgs (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img
  p : Ind.BlockShape
  lvls : Handle
  ctx : BitVec 64
  ms : BitVec 64
  msw : List (BitVec 64)
  hl : BitVec 64
  hv : List (BitVec 32)
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  ws : List (BitVec 64)
  lo : BitVec 64

/-- The walk's parameters as the model takes them: the members' names, the holes as numbers. -/
abbrev GoArgs.names {V : Tables} (x : GoArgs V) : List Handle := x.p.memberNames
abbrev GoArgs.holes {V : Tables} (x : GoArgs V) : List Handle := IbList.hs x.hv

/-- The context block, the MS array and the holes, read-only. -/
def GoArgs.ctxCells {V : Tables} (x : GoArgs V) : SepProp :=
  (x.ctx ↦₆₄ᵣ* ctxWords x.ms x.p.k x.lvls x.hl x.hv.length) ∗ (x.ms ↦₆₄ᵣ* x.msw) ∗ (x.hl ↦₃₂ᵣ* x.hv)

/-! ## `ib_target_abs` (native) -/

/-! ## The knot form for callers (`rmC` at `fuelTop`) -/

/-- The arguments of `ib_target_abs` in the knot form: the term, the walk's parameters, the SHAPE's address and
words, the MS array's words, the holes' address and cells. -/
structure TaK where
  e : Handle
  p : Ind.BlockShape
  lvls : Handle
  a : BitVec 64
  hdr : List (BitVec 64)
  msw : List (BitVec 64)
  hl : BitVec 64
  hv : List (BitVec 32)

/-- The registers of a call: `rdi` = e (a live expression node), `rsi` = p, `rdx` = the holes, `rcx` = nholes; the
SHAPE fields; every hole a live expression node (the holes are the rule frame's free variables, interned before:
the walk interns nodes over them, so they must be nodes of the store). -/
def TaK.regs (σ : RState) (x : TaK) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.a ∧ t.regs.rdx.toBitVec = x.hl ∧
    t.regs.rcx.toBitVec.toNat = x.hv.length ∧ LiveE σ.store x.e ∧ ShapeOK x.p x.lvls x.hdr x.msw ∧
    x.hv.length < 2 ^ 60 ∧ ∀ c ∈ IbList.hs x.hv, LiveE σ.store c

/-- The access facts of the lent records. -/
def TaK.acc (x : TaK) : Prop :=
  RdOK x.a (8 * x.hdr.length) ∧ RdOK (shMembers x.hdr) (8 * x.msw.length) ∧ RdOK x.hl (4 * x.hv.length)

/-- The bytes `ib_target_abs` uses below `rsp` before its walk's stack guard: `r13`, the 48-byte frame, the return
cell of `ib_target_abs_go` (or of `walk_wrap`). -/
abbrev taNeed : Nat := 64

/-- The records lent to `ib_target_abs` in the knot form (read-only). -/
def TaK.cells (x : TaK) : SepProp := ShapeCells x.a x.hdr x.msw x.hl x.hv

/-- The signature of `ib_target_abs` in the knot form. -/
def taSig : KSig TaK Handle where
  regs := TaK.regs
  res := resH
  xcells := TaK.cells
  xacc := TaK.acc
  need := taNeed

end ConLecheX86.Prove.F11.TargetAbs
