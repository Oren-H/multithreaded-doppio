import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DabsSpec

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The memo-free walk -/

/-- **The memo-free member abstraction** on stores: `targetAbsGo` with no memo and no fuel. -/
def taw (names : List Handle) (lvls : Handle) (holes : List Handle) (h : Handle) (st : Store) :
    Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.const n us) => some (ConLecheX86.Prove.F11.TargetAbs.constVal names lvls holes h n us, st)
  | some (.app f a) =>
    if hc : f < h ∧ a < h then
      match taw names lvls holes f st with
      | none => none
      | some (f', st1) =>
        match taw names lvls holes a st1 with
        | none => none
        | some (a', st2) => st2.internE2 (.app f' a')
    else none
  | some (.lam ty b) =>
    if hc : ty < h ∧ b < h then
      match taw names lvls holes ty st with
      | none => none
      | some (ty', st1) =>
        match taw names lvls holes b st1 with
        | none => none
        | some (b', st2) => st2.internE2 (.lam ty' b')
    else none
  | some (.forallE ty b) =>
    if hc : ty < h ∧ b < h then
      match taw names lvls holes ty st with
      | none => none
      | some (ty', st1) =>
        match taw names lvls holes b st1 with
        | none => none
        | some (b', st2) => st2.internE2 (.forallE ty' b')
    else none
  | some (.letE ty v b) =>
    if hc : ty < h ∧ v < h ∧ b < h then
      match taw names lvls holes ty st with
      | none => none
      | some (ty', st1) =>
        match taw names lvls holes v st1 with
        | none => none
        | some (v', st2) =>
          match taw names lvls holes b st2 with
          | none => none
          | some (b', st3) => st3.internE2 (.letE ty' v' b')
    else none
  | some (.proj s i x) =>
    if hc : x < h then
      match taw names lvls holes x st with
      | none => none
      | some (x', st1) => st1.internE2 (.proj s i x')
    else none
  | some _ => some (h, st)
termination_by h
decreasing_by all_goals first | exact hc | exact hc.1 | exact hc.2 | exact hc.2.1 | exact hc.2.2

/-- **What a live slot of kind 13 holds** at the store `st`: its key is the visited handle (zero-extended) and the
memo-free walk from `st` returns the slot's result and leaves `st` as it is. -/
def AbsP (names : List Handle) (lvls : Handle) (holes : List Handle) (st : Store) (key : BitVec 64)
    (res : BitVec 32) : Prop :=
  ∀ e, e < 2 ^ 32 → key = BitVec.ofNat 64 e → taw names lvls holes e st = some (res.toNat, st)

/-! ## The records the walk reads -/

variable [XHost]

/-! ## `ib_target_abs_go` (native) -/

/-- The ghost values of a call of `ib_target_abs_go`: the store, its image, the other tables' image, the walk's
parameters (`names`, `lvls`, the holes' cells `hv`), the context block's address `ctx` (`r13`), the MS array's
address and words, the holes' address, the walk words (limit, generation, the area's address and words), the stack
area's lowest byte. -/
structure GoArgs (V : Tables2) where
  st : Store
  img : StoreImg2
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
abbrev GoArgs.names {V : Tables2} (x : GoArgs V) : List Handle := x.p.memberNames
abbrev GoArgs.holes {V : Tables2} (x : GoArgs V) : List Handle := IbList.hs x.hv

/-- The context block, the MS array and the holes, read-only. -/
def GoArgs.ctxCells {V : Tables2} (x : GoArgs V) : SepProp :=
  (x.ctx ↦₆₄ᵣ* ConLecheX86.Prove.F11.TargetAbs.ctxWords x.ms x.p.k x.lvls x.hl x.hv.length) ∗ (x.ms ↦₆₄ᵣ* x.msw) ∗ (x.hl ↦₃₂ᵣ* x.hv)

/-- **The contract of `ib_target_abs_go`** (`rdi` = e, a live expression node zero-extended; `r13` = the context
block), the makers' reservation `dm`. Guarded (`cmpq 56(%r14), %rsp; jb cl_exhausted`), reservation 0. -/
def goC (V : Tables2) (dm : Nat) : Contract (GoArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ x.ctxCells ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r13.toBitVec = x.ctx ∧ StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    MsNames x.p x.msw ∧ x.p.k < 2 ^ 32 ∧ x.lvls < 2 ^ 32 ∧ x.hv.length < 2 ^ 60 ∧
    (∀ c ∈ x.holes, (x.st.decodeE c).isSome) ∧ x.ws.length = aWords ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (AbsP x.names x.lvls x.holes x.st) ConLecheX86.Prove.F11.TargetAbs.absKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧
    x.lo.toNat + 48 + dm ≤ x.lim.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (AbsP x.names x.lvls x.holes st') ConLecheX86.Prove.F11.TargetAbs.absKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      ∀ k, k < 16 → k ≠ ConLecheX86.Prove.F11.TargetAbs.absKind → LiveFrom k x.gen x.ws x.gen ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws' ∗ x.ctxCells ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res _ _ s := s.regs.rax.toBitVec.toNat < 2 ^ 32
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK x.ctx 40 ∧ RdOK x.ms (8 * x.msw.length) ∧ RdOK x.hl (4 * x.hv.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-! ## `ib_target_abs` (native) -/

/-- The ghost values of a call of `ib_target_abs`: the store, its images, the walk's parameters, the SHAPE's
address and header words, the MS array's words, the holes' address and cells, the walk words, the stack area's
lowest byte. -/
structure TaArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  p : Ind.BlockShape
  lvls : Handle
  a : BitVec 64
  hdr : List (BitVec 64)
  msw : List (BitVec 64)
  hl : BitVec 64
  hv : List (BitVec 32)
  lim : BitVec 64
  gen : BitVec 32
  wbase : BitVec 64
  ws : List (BitVec 64)
  lo : BitVec 64

/-- **The contract of `ib_target_abs`** (System V: `rdi` = e, a live expression node zero-extended; `rsi` = p, a
SHAPE; `rdx` = the holes' address; `rcx` = nholes), the makers' reservation `dm`. It bumps the generation (or
wraps), so no slot of an earlier walk is live for its memo; every other kind keeps its live slots (`LiveFrom`). -/
def taC (V : Tables2) (dm : Nat) : Contract (TaArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ ConLecheX86.Prove.F11.TargetAbs.ShapeCells x.a x.hdr x.msw x.hl x.hv ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.rsi.toBitVec = x.a ∧ t.regs.rdx.toBitVec = x.hl ∧
    t.regs.rcx.toBitVec.toNat = x.hv.length ∧ StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    ConLecheX86.Prove.F11.TargetAbs.ShapeOK x.p x.lvls x.hdr x.msw ∧ x.hv.length < 2 ^ 60 ∧
    (∀ c ∈ IbList.hs x.hv, (x.st.decodeE c).isSome) ∧ x.ws.length = aWords ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    x.lo.toNat + 48 + dm ≤ x.lim.toNat ∧ x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64),
    ⌜taw x.p.memberNames x.lvls (IbList.hs x.hv) t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ ∀ k, k < 16 → k ≠ ConLecheX86.Prove.F11.TargetAbs.absKind → LiveFrom k x.gen x.ws gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ ConLecheX86.Prove.F11.TargetAbs.ShapeCells x.a x.hdr x.msw x.hl x.hv ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res _ _ s := s.regs.rax.toBitVec.toNat < 2 ^ 32
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK x.a (8 * x.hdr.length) ∧ RdOK (shMembers x.hdr) (8 * x.msw.length) ∧
    RdOK x.hl (4 * x.hv.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## The knot form for callers (`rmC` at `fuelTop`) -/

/-- **`ib_target_abs` in the knot form** (for its callers: `ib_target_params_defeq`, PART match): the model of
record `@targetAbs RState T.I names lvls holes e` on the state the bytes stand for, the handle in `rax`. -/
def targetAbsK (T : TierI) : Contract (KArgs T.V ConLecheX86.Prove.F11.TargetAbs.TaK) :=
  rmC T.V ConLecheX86.Prove.F11.TargetAbs.taSig (fun x _ _ => @targetAbsF2 RState T.I x.p.memberNames x.lvls (IbList.hs x.hv) x.e) fuelTop

end ConLecheX86.F2.Prove.F11.TargetAbs
