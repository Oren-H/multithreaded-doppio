import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F9.Words32RO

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

/-- **The memo-free member abstraction** on stores: `targetAbsGo` with no memo and no fuel. -/
def taw (names : List Handle) (lvls : Handle) (holes : List Handle) (h : Handle) (st : Store) :
    Option (Handle × Store) :=
  match st.viewE? h with
  | none => none
  | some (.const n us) => some (constVal names lvls holes h n us, st)
  | some (.app f a) =>
    if hc : f < h ∧ a < h then
      match taw names lvls holes f st with
      | none => none
      | some (f', st1) =>
        match taw names lvls holes a st1 with
        | none => none
        | some (a', st2) => st2.internE (.app f' a')
    else none
  | some (.lam ty b) =>
    if hc : ty < h ∧ b < h then
      match taw names lvls holes ty st with
      | none => none
      | some (ty', st1) =>
        match taw names lvls holes b st1 with
        | none => none
        | some (b', st2) => st2.internE (.lam ty' b')
    else none
  | some (.forallE ty b) =>
    if hc : ty < h ∧ b < h then
      match taw names lvls holes ty st with
      | none => none
      | some (ty', st1) =>
        match taw names lvls holes b st1 with
        | none => none
        | some (b', st2) => st2.internE (.forallE ty' b')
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
          | some (b', st3) => st3.internE (.letE ty' v' b')
    else none
  | some (.proj s i x) =>
    if hc : x < h then
      match taw names lvls holes x st with
      | none => none
      | some (x', st1) => st1.internE (.proj s i x')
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

/-- **The contract of `ib_target_abs_go`** (`rdi` = e, a live expression node zero-extended; `r13` = the context
block), the makers' reservation `dm`. Guarded (`cmpq 56(%r14), %rsp; jb cl_exhausted`), reservation 0. -/
def goC (V : Tables) (dm : Nat) : Contract (GoArgs V) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ x.ctxCells ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r13.toBitVec = x.ctx ∧ StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    MsNames x.p x.msw ∧ x.p.k < 2 ^ 32 ∧ x.lvls < 2 ^ 32 ∧ x.hv.length < 2 ^ 60 ∧
    (∀ c ∈ x.holes, (x.st.decodeE c).isSome) ∧ x.ws.length = aWords ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (AbsP x.names x.lvls x.holes x.st) absKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧
    x.lo.toNat + 48 + dm ≤ x.lim.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜taw x.names x.lvls x.holes t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow x.img img' ∧
      ws'.length = aWords ∧ MemoOK (AbsP x.names x.lvls x.holes st') absKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      ∀ k, k < 16 → k ≠ absKind → LiveFrom k x.gen x.ws x.gen ws'⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws' ∗ x.ctxCells ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res _ _ s := s.regs.rax.toBitVec.toNat < 2 ^ 32
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK x.ctx 40 ∧ RdOK x.ms (8 * x.msw.length) ∧ RdOK x.hl (4 * x.hv.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-! ## `ib_target_abs` (native) -/

/-- The ghost values of a call of `ib_target_abs`: the store, its images, the walk's parameters, the SHAPE's
address and header words, the MS array's words, the holes' address and cells, the walk words, the stack area's
lowest byte. -/
structure TaArgs (V : Tables) where
  st : Store
  img : StoreImg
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
def taC (V : Tables) (dm : Nat) : Contract (TaArgs V) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ ShapeCells x.a x.hdr x.msw x.hl x.hv ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.rsi.toBitVec = x.a ∧ t.regs.rdx.toBitVec = x.hl ∧
    t.regs.rcx.toBitVec.toNat = x.hv.length ∧ StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    ShapeOK x.p x.lvls x.hdr x.msw ∧ x.hv.length < 2 ^ 60 ∧
    (∀ c ∈ IbList.hs x.hv, (x.st.decodeE c).isSome) ∧ x.ws.length = aWords ∧
    x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧
    x.lo.toNat + 48 + dm ≤ x.lim.toNat ∧ x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64),
    ⌜taw x.p.memberNames x.lvls (IbList.hs x.hv) t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ ∀ k, k < 16 → k ≠ absKind → LiveFrom k x.gen x.ws gen' ws'⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ ShapeCells x.a x.hdr x.msw x.hl x.hv ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  res _ _ s := s.regs.rax.toBitVec.toNat < 2 ^ 32
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK x.a (8 * x.hdr.length) ∧ RdOK (shMembers x.hdr) (8 * x.msw.length) ∧
    RdOK x.hl (4 * x.hv.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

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

/-- **`ib_target_abs` in the knot form** (for its callers: `ib_target_params_defeq`, PART match): the model of
record `@targetAbs RState T.I names lvls holes e` on the state the bytes stand for, the handle in `rax`. -/
def targetAbsK (T : TierI) : Contract (KArgs T.V TaK) :=
  rmC T.V taSig (fun x _ _ => @targetAbs RState T.I x.p.memberNames x.lvls (IbList.hs x.hv) x.e) fuelTop

end ConLecheX86.Prove.F11.TargetAbs
