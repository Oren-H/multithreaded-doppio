import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16
open_if_ns ConLecheX86.Prove.Cap16 ConLecheX86.Prove

variable [XHost]

structure FieldArgs (V : Tables2) extends CallArgs V where
  a : BitVec 64
  off : Nat
  h : BitVec 32

def fieldC (V : Tables2) : Contract (FieldArgs V) where
  pre x t := x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi t.regs.rsp.toBitVec ∗
    ((x.a + BitVec.ofNat 64 x.off) ↦₃₂ x.h)
  args x t := t.regs.rbx.toBitVec = x.a ∧ t.regs.rdi.toBitVec.toNat = x.off ∧
    StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src x.sb x.sus) ∧ LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    (x.sb ≤ x.h.toNat → x.h.toNat < x.src.top ∧ (x.src.node? x.h.toNat).isSome) ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec needField ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ h' : BitVec 32,
    ⌜PromotedW x.src x.st st' x.sb x.h.toNat h'.toNat ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LitResOK st' x.lr ∧
      ScratchOK x.src img'.us x.sus.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → x.st.node? hh = none →
        ConLecheX86.F2.Prove.Env.nw img'.us hh = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    (x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec ∗
      ((x.a + BitVec.ofNat 64 x.off) ↦₃₂ h'))
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK (x.a + BitVec.ofNat 64 x.off) 4 ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old

/-- The ghost values of a walk over a counted run of `u32` handle words: the first word's address and the
words themselves. The count word, where there is one, is a separate cell of the caller's. -/
structure RunArgs (V : Tables2) extends CallArgs V where
  a : BitVec 64
  hs : List (BitVec 32)

/-- The handles of a run, as the model reads them. -/
abbrev RunArgs.ns {V : Tables2} (x : RunArgs V) : List Handle := x.hs.map (·.toNat)

/-- **The contract of a counted run of handle words at `a`**, the shape `cap_promote_list`'s loop
(279-291), `cap_promote_fire`'s two loops (369-381, 392-404) and `cap_promote_proj`'s body loop (432-444) all
have: each word in turn, left to right, through `cap_promote_kid`. The three differ only in how they FIND `a`
and the count, which is each one's own entry block, so they share this post. -/
def runC (V : Tables2) (need : Nat) : Contract (RunArgs V) where
  pre x t := x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi t.regs.rsp.toBitVec ∗
    (ConLecheX86.Prove.Store.pointsToWords32 x.a x.hs)
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src x.sb x.sus) ∧ LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    (∀ h ∈ x.hs, x.sb ≤ h.toNat → h.toNat < x.src.top ∧ (x.src.node? h.toNat).isSome) ∧
    x.hs.length < 2 ^ 32 ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec need ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ hs' : List (BitVec 32),
    ⌜PromotedList x.sb x.src x.st st' x.ns (hs'.map (·.toNat)) ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LitResOK st' x.lr ∧
      ScratchOK x.src img'.us x.sus.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → x.st.node? hh = none →
        ConLecheX86.F2.Prove.Env.nw img'.us hh = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    (x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec ∗
      (ConLecheX86.Prove.Store.pointsToWords32 x.a hs'))
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.a (4 * x.hs.length) ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old

/-- The ghost values of a call of `cap_promote_list`: the ENV area's base,
the word offset in `edi`, the count word and the handles. -/
structure ListArgs (V : Tables2) extends RunArgs V where
  eb : BitVec 64
  off : Nat

/-- **The contract of `cap_promote_list`** (`edi` = a word offset into the ENV area, 0 = none): the count is
the low `u32` of the word at `S_ENV_BASE + 8 * edi` and the handles follow from byte 4. Offset 0 returns at
once and is NOT this contract's case: `args` asks `x.off ≠ 0`; a caller whose word may be 0 takes
the zero path by `zeroC`. -/
def listC (V : Tables2) : Contract (ListArgs V) where
  pre x t := x.toRunArgs.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi
      t.regs.rsp.toBitVec ∗
    ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
    ((x.eb + BitVec.ofNat 64 (8 * x.off)) ↦₃₂ BitVec.ofNat 32 x.hs.length) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) x.hs)
  args x t := t.regs.rdi.toBitVec.toNat = x.off ∧ x.off ≠ 0 ∧ x.off < 2 ^ 32 ∧
    StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src x.sb x.sus) ∧ LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    (∀ h ∈ x.hs, x.sb ≤ h.toNat → h.toNat < x.src.top ∧ (x.src.node? h.toNat).isSome) ∧
    x.hs.length < 2 ^ 32 ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec needList ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ hs' : List (BitVec 32),
    ⌜PromotedList x.sb x.src x.st st' x.ns (hs'.map (·.toNat)) ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LitResOK st' x.lr ∧
      ScratchOK x.src img'.us x.sus.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → x.st.node? hh = none →
        ConLecheX86.F2.Prove.Env.nw img'.us hh = 0) ∧ hs'.length = x.hs.length ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    (x.toRunArgs.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
      ((x.eb + BitVec.ofNat 64 (8 * x.off)) ↦₃₂ BitVec.ofNat 32 x.hs.length) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (x.eb + BitVec.ofNat 64 (8 * x.off + 4)) hs'))
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK (x.eb + BitVec.ofNat 64 (8 * x.off)) (4 + 4 * x.hs.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old

/-- The ghost values of a call of `cap_promote_rules`: the ENV base, the word offset, the rules and the fire
record that follows them by position. -/
structure RulesArgs (V : Tables2) extends CallArgs V where
  eb : BitVec 64
  off : Nat
  rs : List Rule
  fire : Fire
  endA : BitVec 64

/-- The address the rules walk ends at, which is where a fire record would begin. -/
def RulesArgs.fireAt {V : Tables2} (x : RulesArgs V) : BitVec 64 :=
  x.eb + BitVec.ofNat 64 (8 * x.off + 16 * x.rs.length)

def RulesArgs.hasFire {V : Tables2} (x : RulesArgs V) : Prop := (x.fireAt.ult x.endA) = true

instance {V : Tables2} (x : RulesArgs V) : Decidable x.hasFire := by
  unfold RulesArgs.hasFire; exact inferInstance

/-- **The contract of `cap_promote_rules`** (`edi` = the word offset of the rules area, `esi` = the number of
rules): every rule's constructor name and right-hand side, then the fire record that follows the
`2 * nRules` rule words, promoted in that order. Offset 0 returns at once (312). -/
def rulesC (V : Tables2) : Contract (RulesArgs V) where
  pre x t := x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi t.regs.rsp.toBitVec ∗
    ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
    RuleCells (x.eb + BitVec.ofNat 64 (8 * x.off)) x.rs ∗
    (if x.hasFire then FireCells x.fireAt x.fire else SepProp.emp)
  args x t := t.regs.rdi.toBitVec.toNat = x.off ∧ x.off ≠ 0 ∧ x.off < 2 ^ 32 ∧
    t.regs.rsi.toBitVec.toNat = x.rs.length ∧ t.regs.rdx.toBitVec = x.endA ∧
    StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src x.sb x.sus) ∧ LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    (∀ h ∈ ruleHs x.rs ++ (if x.hasFire then x.fire.hs else []),
      x.sb ≤ h → h < x.src.top ∧ (x.src.node? h).isSome) ∧
    x.rs.length < 2 ^ 32 ∧ x.fire.lev.length < 2 ^ 32 ∧ x.fire.pins.length < 2 ^ 32 ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec needRules ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ rs' : List Rule, ∃∗ fire' : Fire,
    ⌜PromotedList x.sb x.src x.st st'
        (ruleHs x.rs ++ (if x.hasFire then x.fire.hs else []))
        (ruleHs rs' ++ (if x.hasFire then fire'.hs else [])) ∧
      rs'.map Rule.nfields = x.rs.map Rule.nfields ∧ rs'.map Rule.fire = x.rs.map Rule.fire ∧
      (if x.hasFire then fire'.kind = x.fire.kind ∧ fire'.lev.length = x.fire.lev.length ∧
        fire'.pins.length = x.fire.pins.length else fire' = x.fire) ∧ rs'.length = x.rs.length ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LitResOK st' x.lr ∧
      ScratchOK x.src img'.us x.sus.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → x.st.node? hh = none →
        ConLecheX86.F2.Prove.Env.nw img'.us hh = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    (x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
      RuleCells (x.eb + BitVec.ofNat 64 (8 * x.off)) rs' ∗
      (if x.hasFire then FireCells x.fireAt fire' else SepProp.emp))
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK (x.eb + BitVec.ofNat 64 (8 * x.off))
      (16 * x.rs.length + (if x.hasFire then x.fire.span else 0)) ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old

structure FireArgs (V : Tables2) extends CallArgs V where
  a : BitVec 64
  fire : Fire

def fireC (V : Tables2) : Contract (FireArgs V) where
  pre x t := x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi t.regs.rsp.toBitVec ∗
    FireCells x.a x.fire
  args x t := t.regs.rdi.toBitVec = x.a ∧
    StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src x.sb x.sus) ∧ LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    (∀ h ∈ x.fire.hs, x.sb ≤ h → h < x.src.top ∧ (x.src.node? h).isSome) ∧
    x.fire.lev.length < 2 ^ 32 ∧ x.fire.pins.length < 2 ^ 32 ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec needFire ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ fire' : Fire,
    ⌜PromotedList x.sb x.src x.st st' x.fire.hs fire'.hs ∧ fire'.kind = x.fire.kind ∧
      fire'.lev.length = x.fire.lev.length ∧ fire'.pins.length = x.fire.pins.length ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LitResOK st' x.lr ∧
      ScratchOK x.src img'.us x.sus.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → x.st.node? hh = none →
        ConLecheX86.F2.Prove.Env.nw img'.us hh = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    (x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec ∗
      FireCells x.a fire')
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.a x.fire.span ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old

/-- The ghost values of a call of `cap_promote_proj`: the ENV base, the word offset, the table. -/
structure ProjArgs (V : Tables2) extends CallArgs V where
  eb : BitVec 64
  off : Nat
  tab : ProjTab

/-- **The contract of `cap_promote_proj`** (`edi` = the word offset of the table, 0 = none). -/
def projC (V : Tables2) : Contract (ProjArgs V) where
  pre x t := x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi t.regs.rsp.toBitVec ∗
    ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
    ProjCells (x.eb + BitVec.ofNat 64 (8 * x.off)) x.tab
  args x t := t.regs.rdi.toBitVec.toNat = x.off ∧ x.off ≠ 0 ∧ x.off < 2 ^ 32 ∧
    StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src x.sb x.sus) ∧ LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    (∀ h ∈ x.tab.hs, x.sb ≤ h → h < x.src.top ∧ (x.src.node? h).isSome) ∧
    x.tab.bodies.length < 2 ^ 32 ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec needProj ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ tab' : ProjTab,
    ⌜PromotedList x.sb x.src x.st st' x.tab.hs tab'.hs ∧ tab'.nparams = x.tab.nparams ∧ tab'.w3 = x.tab.w3 ∧
      tab'.bodies.length = x.tab.bodies.length ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ LitResOK st' x.lr ∧
      ScratchOK x.src img'.us x.sus.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → x.st.node? hh = none →
        ConLecheX86.F2.Prove.Env.nw img'.us hh = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    (x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
      ProjCells (x.eb + BitVec.ofNat 64 (8 * x.off)) tab')
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK (x.eb + BitVec.ofNat 64 (8 * x.off)) (16 + 4 * x.tab.bodies.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old

/-- **The seven contracts of the text, bundled** for a caller of `cap_promote`: what the row's remaining work
has to deliver, one `Meets` each. `cap_promote` itself is not in
here -- it is what these are for. -/
structure Callees (V : Tables2) : Prop where
  go : (goCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_go")
  kid : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid")
  field : (fieldC V).Meets 0 (Kraken.Labels.label! "cap_promote_field")
  list : (listC V).Meets 0 (Kraken.Labels.label! "cap_promote_list")
  rules : (rulesC V).Meets 0 (Kraken.Labels.label! "cap_promote_rules")
  fire : (fireC V).Meets 0 (Kraken.Labels.label! "cap_promote_fire")
  proj : (projC V).Meets 0 (Kraken.Labels.label! "cap_promote_proj")

end ConLecheX86.F2.Prove.Cap16
