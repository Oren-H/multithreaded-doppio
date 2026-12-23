import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Env.Base
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.M4a.NatPins

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.F9.PinsC

/-! ## The cells -/

/-- The stack limit word `S_STACK_LIMIT` (`S + 56`, R0). -/
abbrev LimitCell (S lim : BitVec 64) : SepProp := ConLecheX86.Prove.F9.PinsB.LimitCell S lim

/-- The H area: 4096 u32 slots at `S + 8192` (R0 `S_BIH`). -/
abbrev HCells (S : BitVec 64) (hs : List (BitVec 32)) : SepProp := ConLecheX86.Prove.F9.PinsB.HCells S hs

/-- R0 `C_STACK_SLACK`. -/
abbrev cSlack : Nat := ConLecheX86.Prove.F9.PinsB.cSlack

/-- The walk memo T14: the generation (u32 at `S + 532`, R0 `S_WALK_GEN`), the base word (`S + 928`,
`S_WALK_BASE`), the area's `2^21` words. -/
def WalkArea (S : BitVec 64) (gen : BitVec 32) (wb : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ wb) ∗ (wb ↦₆₄* ws)

/-- The ghost of the helpers' cells over the other-tables view `T`. -/
structure QX (T : Tables) where
  S : BitVec 64
  B : BitVec 64
  st : Store
  img : StoreImg
  tv : T.Img
  V : EnvV
  env : Env
  e : EnvImg
  hs : List (BitVec 32)
  f : Nat
  lim : BitVec 64
  gen : BitVec 32
  wb : BitVec 64
  ws : List (BitVec 64)
  lo : BitVec 64

/-- **The helpers' cells.** -/
def QCells {T : Tables} (x : QX T) : SepProp :=
  StoreCells x.B x.S x.img ∗ T.cells x.S x.tv ∗ EnvCells x.S x.e ∗ FuelCell x.S x.f ∗ LimitCell x.S x.lim ∗
    HCells x.S x.hs ∗ WalkArea x.S x.gen x.wb x.ws

/-- **What the images stand for.** -/
structure QRep {T : Tables} (x : QX T) : Prop where
  img : StoreImgOK x.st x.img
  tab : T.ok x.st x.img x.tv
  env : EnvRep x.st x.V x.img x.e
  okv : EnvOKV x.st x.V x.env
  pins : PinsOK x.st x.hs
  fuel : x.f < 2 ^ 64
  slack : x.lo.toNat + cSlack ≤ x.lim.toNat
  wlen : x.ws.length = ConLecheX86.Prove.Walk.aWords
  wfit : x.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64
  stamps : ConLecheX86.Prove.Walk.StampsLe x.gen x.ws

/-- **The access facts of the cells**. -/
def QAcc [XHost] {T : Tables} (x : QX T) : Prop :=
  StoreAcc x.B x.S x.img ∧ T.acc x.S x.tv ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    WrOK x.wb (8 * ConLecheX86.Prove.Walk.aWords)

/-- **A check's step**: the store, its images, the environment, the H area, the limit and the walk base unchanged;
the fuel did not rise; the generation and the memo's words may change (the stamps at most the generation, the length
kept: `QRep` of the result). -/
def CheckStep {T : Tables} (x x' : QX T) : Prop :=
  x'.S = x.S ∧ x'.B = x.B ∧ x'.st = x.st ∧ x'.img = x.img ∧ x'.tv = x.tv ∧ x'.V = x.V ∧ x'.env = x.env ∧
    x'.e = x.e ∧ x'.hs = x.hs ∧ x'.f ≤ x.f ∧ x'.lim = x.lim ∧ x'.wb = x.wb ∧ x'.lo = x.lo

def cacheWordsQ : Node → List Nat
  | .e (.const ..) => [2, 3]
  | .e _ => [2]
  | .l _ => [2]
  | .n _ => [2]
  | _ => []

/-- The expression nodes whose set R bit reads every kid (all but a sort, a constant, a string literal): the nodes
the pins make, so that the R clause of their `intern` needs no `KidsOK` (`QRepStep.storeStepR_internE`). -/
def rKids : NodeE → Bool
  | .sort _ | .const .. | .strLit _ => false
  | _ => true

def StoreStepQ (st st' : Store) (img img' : StoreImg) : Prop :=
  st.Ext st' ∧ Grow img img' ∧ (∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none →
    ∀ w ∈ cacheWordsQ ent.node, img'.ws.getD (h + w) 0#64 = 0#64) ∧ st'.decl = st.decl ∧
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes ∧ ConLecheX86.Prove.View.StoreStepR st st'

/-- **A store function's step**: as `CheckStep` but the store and the images of the store and the other tables
grow (`StoreStepQ`); the other tables' access facts are kept. -/
def MakeStep {T : Tables} (x x' : QX T) : Prop :=
  x'.S = x.S ∧ x'.B = x.B ∧ StoreStepQ x.st x'.st x.img x'.img ∧ x'.V = x.V ∧ x'.env = x.env ∧
    x'.e = x.e ∧ x'.hs = x.hs ∧ x'.f ≤ x.f ∧ x'.lim = x.lim ∧ x'.wb = x.wb ∧ x'.lo = x.lo ∧
    (T.acc x.S x.tv → T.acc x'.S x'.tv)

/-! ## The two forms -/

/-- A helper's signature: its argument registers and what they mean in the state, its extra cells (handed over and
back unchanged) and their access facts, the stack bytes it uses below `rsp` without a guard. -/
structure QSig (T : Tables) (α : Type) where
  regs : QX T → α → MachineData → Prop
  xcells : α → SepProp := fun _ => emp
  xacc : α → Prop := fun _ => True
  need : Nat := 0

/-- The ghost of a call. -/
structure QArgs (T : Tables) (α : Type) where
  x : QX T
  a : α

/-- `rax` is the Bool `b`: 1 or 0 (the 64-bit register: every check ends with `movl $1, %eax` / `xorl %eax, %eax`
or a callee's such answer). -/
def resB (b : Bool) (s : MachineData) : Prop := s.regs.rax.toBitVec = if b then 1#64 else 0#64

variable [XHost]

/-- **THE FORM OF A CHECK** (`m`: the model's answer on the cells' state; `none` = the model gives up). -/
def qC {T : Tables} {α : Type} (sig : QSig T α) (m : QX T → α → Option Bool) : Contract (QArgs T α) where
  pre c t := QCells c.x ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)
  args c t := t.regs.r14.toBitVec = c.x.S ∧ t.regs.r15.toBitVec = c.x.B ∧ sig.regs c.x c.a t ∧ QRep c.x ∧
    c.x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post c t _ := ∃∗ x' : QX T, ⌜CheckStep c.x x' ∧ QRep x'⌝ ∗
    (QCells x' ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))
  res c _ s := ∃ b, m c.x c.a = some b ∧ resB b s
  ends _ t a s := GiveUpAt t a s
  acc c t := QAcc c.x ∧ sig.xacc c.a ∧ StackArea c.x.lo t.regs.rsp.toBitVec

def sC {T : Tables} {α : Type} (sig : QSig T α) (m : QX T → α → Option (Handle × Store)) :
    Contract (QArgs T α) where
  pre c t := QCells c.x ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat)
  args c t := t.regs.r14.toBitVec = c.x.S ∧ t.regs.r15.toBitVec = c.x.B ∧ sig.regs c.x c.a t ∧ QRep c.x ∧
    c.x.lo.toNat + sig.need ≤ t.regs.rsp.toBitVec.toNat
  post c t s := ∃∗ x' : QX T, ⌜MakeStep c.x x' ∧ QRep x' ∧
      m c.x c.a = some (s.regs.rax.toBitVec.toNat, x'.st)⌝ ∗
    (QCells x' ∗ sig.xcells c.a ∗ memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat))
  res _ _ _ := True
  ends _ t a s := GiveUpAt t a s
  acc c t := QAcc c.x ∧ sig.xacc c.a ∧ StackArea c.x.lo t.regs.rsp.toBitVec

/-! ## The models the checks are stated against (on the cells' state) -/

/-- The literal flags of the view (con-leche's `natLitSupported`-free lookups the walk uses: M4a's `natLitH`,
`litFlagsH`: of a string and of a byte array). -/
def litN {T : Tables} (x : QX T) : Bool := natLitH x.st x.V x.V.wk
def litS {T : Tables} (x : QX T) : Bool × Bool := ConLecheX86.Model.litFlagsH x.st x.V x.V.wk

/-- **`consts_resolve`'s model**. -/
def crM {T : Tables} (x : QX T) (h : Handle) : Option Bool :=
  constsResolveH x.st x.V (litN x) (litS x) h

/-- **`pin_term_guard`'s model** (NatPins' `termGuardH` on the cells' state, the walk at the call's view): a give-up
at a saturated range, else the range 0, no free variable, no level parameter, and `consts_resolve`. -/
def termGuardM {T : Tables} (x : QX T) (e : Handle) : Option Bool :=
  if x.st.lbr e = satLbr then none
  else if x.st.lbr e = 0 ∧ x.st.hasFV e = false ∧ x.st.hasLP e = false then crM x e
  else some false

/-- The u32 slot `i` of the H area, as a number. -/
def hslot (hs : List (BitVec 32)) (i : Nat) : Nat := (hs.getD i 0#32).toNat

/-- The `n` u32 slots of the H area from slot `i`, as numbers. -/
def hslots (hs : List (BitVec 32)) (i n : Nat) : List Nat := (List.range n).map (fun j => hslot hs (i + j))

/-- **`pin_matches`'s model**: the pin record at H slot `p` (`rcx = S + 8192 + 4p`: slot `p + 1` its name, `p + 2`
its type, `p + 3` the count of its level-parameter names, the names from `p + 4`) against the common data `(n, lps, t)`
by handle. -/
def pinMatchesM (hs : List (BitVec 32)) (p n t : Nat) (lps : List Nat) : Bool :=
  decide (n = hslot hs (p + 1) ∧ t = hslot hs (p + 2) ∧ lps = hslots hs (p + 4) (hslot hs (p + 3)))

/-- **`nat_shape`'s model**: one lookup at the view, then the kind (`kd = 0`: any), the type by handle,
the level parameters empty (`lp = 0`: not asked). -/
def natShapeM {T : Tables} (x : QX T) (n kd t lp : Nat) : Bool :=
  match x.V.findV x.st n with
  | some ci => decide ((kd = 0 ∨ ckOf ci = kd) ∧ ci.cv.type = t ∧ (lp = 0 ∨ ci.cv.lps = []))
  | none => false

/-! ## The helpers' contracts (and the stated contract of `consts_resolve`, a callee) -/

/-- An expression handle in `rdi` (zero-extended). The stack: 32 bytes below `rsp` before `cr_go`'s guard. -/
def sigE (T : Tables) : QSig T Handle where
  regs x e t := t.regs.rdi.toBitVec.toNat = e ∧ ∃ v, x.st.node? e = some (.e v)
  need := 32

def crC (T : Tables) : Contract (QArgs T Handle) := qC (sigE T) (fun x e => crM x e)

/-- **`pin_term_guard`**. -/
def termGuardC (T : Tables) : Contract (QArgs T Handle) := qC (sigE T) (fun x e => termGuardM x e)

/-- `nat_shape`'s arguments. -/
structure NSArgs where
  n : Nat
  kd : Nat
  t : Nat
  lp : Nat

/-- `nat_shape(rdi = n, rsi = kd, rdx = t, rcx = lp)`: a name node, a kind code, an expression handle, 0 or 1. -/
def sigNS (T : Tables) : QSig T NSArgs where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.n ∧ (∃ v, x.st.node? a.n = some (.n v)) ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 a.kd ∧ a.kd < 2 ^ 32 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 a.t ∧
    a.t < 2 ^ 32 ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 a.lp ∧ a.lp ≤ 1
  need := 32

/-- **`nat_shape`**: gives up only through `env_find`. -/
def natShapeC (T : Tables) : Contract (QArgs T NSArgs) :=
  qC (sigNS T) (fun x a => some (natShapeM x a.n a.kd a.t a.lp))

/-- `subst_const0`'s arguments. -/
structure SC0Args where
  n : Nat
  r : Nat
  e : Nat

/-- `subst_const0(rdi = n, rsi = r, rdx = e)`: handles, zero-extended; `e` a node of the store, `r` an expression
node. -/
def sigSC0 (T : Tables) : QSig T SC0Args where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.n ∧ t.regs.rsi.toBitVec.toNat = a.r ∧
    t.regs.rdx.toBitVec.toNat = a.e ∧ a.n < 2 ^ 32 ∧ a.r < 2 ^ 32 ∧ (∃ ent, x.st.nodes[a.e]? = some ent) ∧
    ∃ v, x.st.node? a.r = some (.e v)

/-- **`subst_const0`**. -/
def substConst0C (T : Tables) : Contract (QArgs T SC0Args) :=
  sC (sigSC0 T) (fun x a => ConLecheX86.Model.NatPins.substConst0H a.n a.r x.st a.e)

/-! ## `pin_matches` (a leaf over its own cells, in `lps_eq`'s form) -/

structure PMArgs where
  n : BitVec 32
  t : BitVec 32
  L : BitVec 64
  P : BitVec 64
  as : List (BitVec 32)
  nm : BitVec 32
  ty : BitVec 32
  ps : List (BitVec 32)

def PMCells (x : PMArgs) : SepProp :=
  (x.L ↦₃₂ᵣ BitVec.ofNat 32 x.as.length) ∗ ((x.L + 4#64) ↦₃₂ᵣ* x.as) ∗ ((x.P + 4#64) ↦₃₂ᵣ x.nm) ∗
    ((x.P + 8#64) ↦₃₂ᵣ x.ty) ∗ ((x.P + 12#64) ↦₃₂ᵣ BitVec.ofNat 32 x.ps.length) ∗ ((x.P + 16#64) ↦₃₂ᵣ* x.ps)

def pinMatchesC : Contract PMArgs where
  pre x _ := PMCells x
  args x t := t.regs.rdi.toBitVec.setWidth 32 = x.n ∧ t.regs.rsi.toBitVec = x.L ∧
    t.regs.rdx.toBitVec.setWidth 32 = x.t ∧ t.regs.rcx.toBitVec = x.P ∧ x.as.length < 2 ^ 32 ∧
    x.ps.length < 2 ^ 32
  post x _ _ := PMCells x
  res x _ s := s.regs.rax.toBitVec = if x.n = x.nm ∧ x.t = x.ty ∧ x.as = x.ps then 1#64 else 0#64
  acc x _ := RdOK x.L (4 + 4 * x.as.length) ∧ RdOK (x.P + 4#64) 12 ∧ RdOK (x.P + 16#64) (4 * x.ps.length)

end ConLecheX86.Prove.F9.PinsC
